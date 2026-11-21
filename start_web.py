#!/usr/bin/env python3
"""Запуск браузерной трансляции espdisp: раздаёт страницу на localhost и открывает страницу в браузере по умолчанию (--chromium — в Chrome/Edge).

  python start_web.py                # macOS/Linux: python3 start_web.py; в Windows — двойной щелчок по файлу
  python start_web.py --port 8800 --no-open

Файл самодостаточный: страница (web/index.html, espd.js, scenes.js, encoder.js) вшита внутрь. Нужен только Python 3.8+
(стандартная библиотека), venv, пакеты и папка web/ не нужны. Если рядом лежит web/ (разработка в проекте) —
берётся она; вшитую копию обновляет tools/embed_web.py.
Страница одним файлом (tools/build_web_single.py -> espdisp_web.html) — для правки и отладки вне проекта:
положить рядом с этим скриптом (берётся первой) или указать --page путь/espdisp_web.html; правки видны по F5.
Web Serial есть только в Chromium-браузерах (Chrome, Edge) и только на https/localhost; ES-модули страницы
не грузятся с file://, поэтому нужен локальный сервер. Перед запуском останавливаются прежние копии этого сервера
(процессы Python с этим же файлом — забытое окно, другая папка, старая версия): иначе они держат порт и отдают старую
страницу. --keep-others — не трогать их: если порт занят, просто открыть страницу.

Wi-Fi: браузер не умеет UDP, поэтому сервер работает мостом — страница шлёт пакеты ESPD по WebSocket (/ws),
сервер пересылает их плате по UDP и возвращает ответы. /api/discover ищет платы в сети (широковещательный HELLO).
Мост принимает подключения только от этой страницы (Origin) и шлёт только на адреса локальной сети.

Сцены «Сейчас играет» и «Уведомления»: /api/events (Server-Sent Events) отдаёт странице данные ПК, /api/cover?id= — обложку
текущего трека. Windows: PyWinRT (необязательный пакет, без него источники просто недоступны), macOS: AppleScript и база
Notification Center (нужен Full Disk Access). Только для страницы: проверяются Host, Origin и Sec-Fetch-Site.
"""

import argparse
import base64
import collections
import hashlib
import http.server
import importlib
import inspect
import ipaddress
import json
import os
import pathlib
import plistlib
import queue
import re
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import webbrowser
import zlib

WEB_DIR = pathlib.Path(__file__).resolve().parent / "web"  # если есть — приоритетнее вшитой копии
PAGE = pathlib.Path(__file__).resolve().parent / "espdisp_web.html"  # страница одним файлом — приоритетнее всего; --page
UDP_PORT = 5005  # = ESPD_UDP_PORT в reference/proto.h (include/proto.h прошивки)
HOSTNAME = "espdisp.local"

# ---------- протокол ESPD: ровно столько, сколько нужно для поиска (пара к reference/proto.h) ----------

HDR = struct.Struct("<2sBBHBBHHHHBBHI")  # ESPD v2, 24 байта
CAPS_FMT = struct.Struct("<HHBBBBI24s16s")
HELLO_T, CAPS_T, FRAME_T = 1, 2, 3


def build_hello():
    body = HDR.pack(b"ED", 2, HELLO_T, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)
    return body + struct.pack("<I", zlib.crc32(body) & 0xFFFFFFFF)


def parse_caps(data):
    if len(data) < HDR.size + CAPS_FMT.size + 4:
        return None
    body, crc = data[:-4], struct.unpack("<I", data[-4:])[0]
    if zlib.crc32(body) & 0xFFFFFFFF != crc or body[:2] != b"ED" or body[3] != CAPS_T:
        return None
    w, h, rot, _m, _b, pace, _mp, prof, fw = CAPS_FMT.unpack(body[HDR.size: HDR.size + CAPS_FMT.size])
    cs = lambda b: b.split(b"\0")[0].decode("utf-8", "replace")  # noqa: E731
    return {"width": w, "height": h, "rotation": rot, "profile": cs(prof), "firmware": cs(fw), "udp_pace": pace}


def pause(s):
    """Пауза с точностью ~0.1 мс: sleep на основную часть, остаток — ожиданием (sleep на Windows ~1 мс)."""
    end = time.perf_counter() + s
    if s > 0.0015:
        time.sleep(s - 0.0015)
    while time.perf_counter() < end:
        pass


def is_lan(ip):
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return False
    return a.version == 4 and (a.is_private or a.is_link_local) and not a.is_loopback


def local_ipv4():
    ips = set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ips.add(info[4][0])
    except OSError:
        pass
    try:  # адрес интерфейса маршрута по умолчанию (пакеты не уходят — UDP connect только выбирает маршрут)
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("192.0.2.1", 9))
        ips.add(s.getsockname()[0])
        s.close()
    except OSError:
        pass
    return sorted(ip for ip in ips if is_lan(ip))


def resolve(name, timeout=1.5):
    """gethostbyname с ограничением времени (mDNS-имя может долго не разрешаться)."""
    out = {}

    def work():
        try:
            out.setdefault("ip", socket.gethostbyname(name))
        except OSError:  # имя не разрешается: плата не в сети или её радио выключено (режим USB)
            pass

    t = threading.Thread(target=work, daemon=True)
    t.start()
    t.join(timeout)
    return out.get("ip")


def discover(timeout=1.2):
    """Платы в локальной сети: HELLO на широковещательные адреса каждого интерфейса + espdisp.local.
    Возвращает [{ip, firmware, profile, width, height, rotation, name?}]."""
    hello, socks = build_hello(), []
    targets = ["255.255.255.255"]
    mdns_ip = resolve(HOSTNAME)
    for ip in local_ipv4() or ["0.0.0.0"]:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind((ip, 0))  # через этот интерфейс (Windows шлёт 255.255.255.255 только в один)
            dsts = targets + ([ip.rsplit(".", 1)[0] + ".255"] if ip != "0.0.0.0" else [])
            if mdns_ip and is_lan(mdns_ip):
                dsts.append(mdns_ip)
            for d in dsts:
                try:
                    s.sendto(hello, (d, UDP_PORT))
                except OSError:
                    pass
            socks.append(s)
        except OSError:
            continue
    found, end = {}, time.time() + timeout
    while socks and time.time() < end:
        r, _, _ = select.select(socks, [], [], max(0.0, end - time.time()))
        for s in r:
            try:
                data, (ip, _p) = s.recvfrom(2048)
            except OSError:
                continue
            caps = parse_caps(data)
            if caps and is_lan(ip):
                found[ip] = {"ip": ip, **caps, **({"name": HOSTNAME} if ip == mdns_ip else {})}
    for s in socks:
        s.close()
    return sorted(found.values(), key=lambda d: d["ip"])


# ---------- WebSocket (RFC 6455, только то, что нужно мосту) ----------

WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


class WsClosed(Exception):
    pass


def ws_read(rfile):
    """Одно сообщение: (opcode, payload). Склеивает продолжения, снимает маску клиента."""
    msg, op0 = b"", None
    while True:
        hdr = rfile.read(2)
        if len(hdr) < 2:
            raise WsClosed
        fin, op = hdr[0] & 0x80, hdr[0] & 0x0F
        n = hdr[1] & 0x7F
        if n == 126:
            n = struct.unpack(">H", rfile.read(2))[0]
        elif n == 127:
            n = struct.unpack(">Q", rfile.read(8))[0]
        mask = rfile.read(4) if hdr[1] & 0x80 else b""
        data = rfile.read(n)
        if len(data) < n:
            raise WsClosed
        if mask:  # XOR целым числом — в разы быстрее побайтового цикла
            k = (mask * (n // 4 + 1))[:n]
            data = (int.from_bytes(data, "little") ^ int.from_bytes(k, "little")).to_bytes(n, "little")
        if op >= 0x8:  # управляющие кадры не фрагментируются и могут идти между частями сообщения
            return op, data
        if op0 is None:
            op0 = op
        msg += data
        if fin:
            return op0, msg


def ws_frame(op, payload=b""):
    n = len(payload)
    if n < 126:
        hdr = struct.pack("!BB", 0x80 | op, n)
    elif n < 65536:
        hdr = struct.pack("!BBH", 0x80 | op, 126, n)
    else:
        hdr = struct.pack("!BBQ", 0x80 | op, 127, n)
    return hdr + payload


# ---------- вшитая страница (генерируется tools/embed_web.py, руками не править) ----------

# <<EMBED
ASSETS = {
    "index.html": (
        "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"
    ),
    "espd.js": (
        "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"
        "//vwYh+bSwP3TOoRo2D8X9iXp8M="
    ),
    "scenes.js": (
        "eNrsvel2G9eZKPrfT1FGOzkoCYQwECQFRtbyGOm0Zbklp7VyGXaMiQQsTAFAgbTCszTEQ67ddpxkHedk8nG6b/qumx8t06JFiRK9"
        "lvMC5Cv4Se437bGqQFBDhnOOuyOiqnbtvevbe3/zcOJEsP/ZwTv72/sPDt4vBwfXD24cXNu/tf9gfwfu3oIbcHEff1yDO9cPbu5v"
        "H9wI9u/t3zq4dnBjfwca3ju4GaQP3oU71w/eD/Z3gv3bB9eyIf46eG9/9+BjfOEBdLH/1f4utLoB7eHVPXj0AXS0Bw3378AY2zjo"
        "/ha8swODXD/4KIA2n9Mr13Go7FMnYLK/oos9GA9b34PB4DkOATPdk2cf0bPtDN67h3MMoPMvYCT7I7LB/h/gNn7bN9d+SWMd/BRf"
        "C+DDt7AFTnkLutg+eFv3BM22MvgltwhM97EdQOJ900C6+wqHu37wNg2xHfQrg0pnWKZPwEfQcHv/bhy86cYeXMIn/QQ+5tr+fQAY"
        "dqyfbe/fg9n/m76+S9+9RaAUKMM34zTqvdrwxLDW6DaG2U6dIfhbeOM2wADAHwB8t/fvBC+eP1f2VngLO9qGe9sIYRge9gdMuPDi"
        "DK4ZXN3AaeDACGb6hi36KAI9TuTCd58vzZUYGjD7/dsBAhvaXsdlJuDtwMa5QYt9A0CILceN6olRYzjSs8aLbOfNYciT/++0Rd7H"
        "Ecy0toM0Amn/DvyGnQkTuokrCC32YJBdntTBR7Alv6KPfJsg8JFsGm8RcC3flS+/E1zEWWRXGo36Im8RbPc5LMsNHEnt0L39L3H1"
        "acv/BGYIoMUuY+cBQMQPhTF2+Ltxx/0EWuJJegeew0Z/qtbrDkfBxedevRicCv7LcGM4anRm1lqZIHWxsdprBN87m8oEM5V+v92Y"
        "4aeZYFjpDmeGjUFr5b8sSgfnzr96HjtYa810et3esF+pNTLBC/Cs164MobcXKsNapd6qBOfgcQpv9NYGrcYgeLUxhkv9EvRI4P/D"
        "wcfwJbwVcHfKNsOTx2dj/xZspJvB66/O4BmhDbELUDn7ytmTswtzCJA7dE628ecXAKj3GYZ3aKfD0tEJgt74BMJzOHzw9BZ2AzcR"
        "8cCNLbi4zUjlDu4paY5Lkv76T/sfQ+ew12CAW1/v8gxvQ1+AUXYPPoTRdmj34oLc5X1Vb3X0scW3AAlt68118K/UlDAUbVTCcTRh"
        "WfhMUKsM6qaH29aeSGtkiUgL76y0W/1MQMdoF3bU+0G3td5qhJmgXumuAuypGzwgXxJMcXffofP/LlzdywSCefBj4Vt/zg1xpl/v"
        "wtc01vu9wSjgDfD6mZfOvYR76OpTAQyz2hyVg6tBt9JplIPU/u9wSgcfwEJXV+H6H3L0H1yu0OUK/YfbYG3UqOOdynylUV2AOwAv"
        "vM43CoUCXuPn0425/Ml8A25UanBwRtxLlTvlWwW8N1urFahn/mJuVqwWqzh2D9+jrb+ZgVlXOlVsYWb9n4R8EKQTZi5jmpkvzK3Q"
        "HZl5oZqv0bWeeSVfsKbJvdQL8xV35isrcxXux565jO3NfNQYdOyJ/4Gwyn2mEvu7SZMv1mGQhj35/MrJxqw1+dxcYS63Yk0+N5uf"
        "z1WcyVcXVlZqNXfyxWKtFgH7bG7WTJ4QBk0e9s9oUBk6++XXjPhx/yHqmn7f4LUN/SL9Z31AIYf/50Ff3rE+IJeTnu0PyMVDv1/p"
        "u/vGQgp65iuFxkpjTs88T//ZM5+rzs3PWTOvn6zP1uatmTdm67BNnJnXcsWThao78/xKaaWy4My8nssV8tEdv8modkb/J4SZsauQ"
        "V/NU0YrXCnDK090wOPVscHE0aHVX4SLbr9QvjiqDUboAuD2XChVhaAKax/ZnMkGzMEsvpeFHcDo4E5ThdnA8yOfD4FtBvoA/9Xs4"
        "VXyvlgn665lg1MwAxUa0AjdLuRx8S6UDP0fNLLakfq8Gtay89sYzV7n1ZvDM1XMVaNWprKfnMgH9HvTWuvV0fz0MN/vr0AC62nxj"
        "MdhUY9cro8aFNRy9Th3Xs6PeK71apd14EZ7IN6cGazMXvgdAvQoTa1yuVzYA1O1ed5VAjxfdtQ7QyBpTt1FTPQ424SOfWlnr1kat"
        "XjcYrFbTzcZ6iNOn0bswMDBxw8bZ7gifZIftVq2RzgPazs+Fi8GgMVobdIOlbvDss3AnA2uBvxbC4NtBoVTKQAf0Yxm+SD4Ixqjg"
        "50BvsFfom97Ae+lnrqrhs2/2Wt10KpMKNzPPXK1shm8sPnXi2LFg/49M8QKiSl8iPxdUkC5VgzRCOkdEpAJzox/VsMx84Z6wqdtI"
        "sm8QFXzAnMsW8bLEPzObtAfs1DUiOg+EsSb+Zv8LIj+3sRNCxLAtgUBtKXYPUQTTx1sHH+IEvyIyhz28H2aDYycMjDut9TRMsQr7"
        "KCQCxWBZh/nj91cAtBvyuwqLEygYv/EPz1xdh63TT6evZIIWAc7aQVdgx6Y3llrLwUxwJQyOQe+wU2R/wFpFDoWCMgAZwLv5FEP4"
        "/4VDd004eqa/RLEVlG6hmLADjBsx/8wM3yQB4j6IPXRkf0LQuV+2WxJzgFT9LgpHMoLwvsDYItN5H/kUYJyQuH+FLyHGwsX+eteF"
        "X63RbqdruEXbjVEwxmVfhBM6gONJgKw1g94KfGG+UJwtzc0vnEyF1EqfvDGgsWynURmuDRqvN9ZH6VozzI5b9VHTbOix2a/dymDQ"
        "G9PxbxLQYYBTp04FqXIq+PGP9VXWuQpSi87rl+h9ft0ZG3qRwWHJ8tlZ+zTWW6ut0fASPkTUM4L29o6p4aQEGnDQ8EoGgxu4cQx8"
        "4CICIe5uHBxXr9H3ncaOytC3tfPGZnv80VpS3ObIIW4R8wjn5x6dnI+C9ZxIe5/DCt4hDI4rT7wsIvKdYAOWoNfuDdLA2+OoJBq8"
        "ow632na3QNz7OZ5I2iK3YJvRhrC30E13b9QHlfGLBDUFsAzMJqPHOzL48FSuE/xqWezuuXZrFXFiCklcY5DCJ0vZLD1bBoQ/eKlS"
        "a6YBkuqE4nhqRDNEFNQ4wEqr3b442mg3cGIWeOznsmEd4rEOR38cnAgKiDqk9TquK/W8aSORdcAO+D1qPT/WK3SL5AReoYOPMiI0"
        "Er9OTPw1Pr2xp1/UDOb8s0SPOgnBhYEoW1BrcDOobbjLVq0MGy/D58Ka1TbsNUKq6p0XIuf6eywo1DYQA3ayldpordJ+Hu8B6nu+"
        "t/4cytQj+PCYZy826GFI0DNg+TV9Esiz8XC4T1sLpHgDDVI70M4LGY3JJt0OAOVcIhKCd1GIJjn5PX7y2roLiZXW6LV1s3fx3Qy3"
        "i2M7eEC4Wqm0hw0GHDId2EEeG5hXCGhmG8qbp+NxTNkDOt1lLOXD3mZlOkBOZK50vdLuwaLCRAC1ERROmHfyMLEQ/iOYG/4DV+ZC"
        "o0ZfsE7nFrA1fIQ6udlqY7XVfQ16SfMXZc0r9okInQOy4V6O3ctmiP3z4rscqFb2lLXigjUtqA1grCcCLundtOqIWAetDGNt1T2U"
        "Xm0OFhULv7SUOXFamgck8N0EVgcl6gd0WIUdhuNKPW8Tfd5K1P6URfpX2qNdJr3WbLdoxPetqWZQ+L9PRPsOKWboUPxedA/2JylV"
        "mtsZcUemGe1+GBc2Pc7pbcVpfU7aCFYtPrBmR/oTOh42C4L8lm7Aqhi9PnLk+HzeJ5KBmkSlYpVFgUViXkyUBYalaDcq3fSQThoc"
        "jtlcDtkLxdsCehc2Cg7M6QAYpuyg0W9XgA8+8YPh8ROrGaT3wG0NWp10uCwsco56M0wWMhQMx9/BB+3YiACm3k1CNLUmcN9LuWwW"
        "ZJzjwajSasehl7TDit21UHFQCyMY5gXY9nTCqHOFZajvU/h5dNSQ+rV7yD3AAWwhHsbG2Xaju8pYYNxsAaVKQ5vvQIPQoXSdVh0Z"
        "Hnh2HF9GWYoEBKZNrRXgRDwODPs2gGvVDeDksxWX9J1TNN+QJwctF4MGID+eI447w8NsGkTV7hnM/gezZSye1OxoYlQiAF40+xdX"
        "C5H913/65tofhTf19xMwFa3+sPVWw8XkNmVDrM3bjpArzjgKlmHko+WLhgabE+igM9ymw2ULPXswTVz3FHyHLQ3QPn4J8CJCnh7G"
        "Qi8GuRm+zIDRJ3iXMvH3X2l1G0MbZ6RZF4+i2y6hNTYdWKCHjb3/GSMQ4j5kvaxJ7QR08r8kcwWZVogt1fzl/v3Y5RsPKn3elhE6"
        "zNM8FZw8aS/mClNhWK8og++voVm53hoS8qVlxWu2oW86gJpdJwa+N6gju25tluyw324BKwRIRx073DtPY9OQVFit7lpj0TqPOBB1"
        "fxq1EfgLdRHYfvMNoPb4wxxN/Jr0KCQJi6c0WjS90sHihvgUW8GHZPtrwybfWLQ+RBoLqniaeqZZqnnH7WJssJwh1YPNLiRs4FAY"
        "3sBMw9v5XbO3dVuC6innjFjNVCsLqtVBo3KZ7/M3yUcq0G0+ZcPEgwg8s/aO/VHqtkYA+Cbj2OBZ89R06KAWvIt7AWav+wf0pz4E"
        "9ocNI8EL8JLN/++qk6KJKVD1pau871HbxfyjCFDU3+ZyMPOse84YHZjzvx2M4XR+CgRJGXvEYsSN6b2v8CmZCT7k4+kSqnZlA6aq"
        "z2GTWMFhv1Eb8uZRqBDvoGgE4lhaTuAwy+eElCVDSw5TzPEwq/R4w6zFH+tOrwaITTO0yMOygxC4b54MriKAuN0s2/wkdk7CfCFE"
        "NR5LYEqbUG33apfPILKotjPBaqVPs6u2gaWor8E6ppukGmLhsQkYuJqlSahNcQxv4P10Cw4zvA/HNwdzyKEeb8KSZizGgtfDqL62"
        "BSVvHbxP6LhyBejtmTK+IWJQQEpkFOAQYd9S+DTDei7iA6mHr4yqCFlYwrnIte1phRjZsB5ElGJwuJ9HyAytteZpyJoLrBRnUm07"
        "SPIyADS/CH+eBX4lW8JfM/grV1KIpoq8TfKWsrdKWq1+f71sHdYCbxtYgcuwrqHCJXhoeVHNigKq58lbeMPiR3DyFjNoK7oBZh/Y"
        "R0VsfNcO3kZr+BYxsXdY97KxCNI8KdBICUMcMatg4Ee6QoqKdmNlBJvDCN/AYZDiAv0UyERJZ/FW5PUBnYkE/QvPIqp5cVcQocEi"
        "HMAEVlNpTnBOKSXO2ToVaoGggtOgNSlVV5GC0IbrDdRuQLeLzqmu6lNddU+1q1qpZgmVqXe1WqyNZFaOW8gKfKVwabv6Fk+65FPa"
        "RB0C/aRNkssWC7BHeKr4mImho43Z0PugWM7NqyXJl3OFcq4Yy5qsdEavtzqNtOBAh5zkHLH7+BD1kbnQEvybqjW3GMKEi3M5xB4d"
        "/8m36Ak0mMPHKBThvbmcNfkmMxPNzfIzV18rpDuh/FgPiaeARx3rjv7Sr//keMEcvIuXX+9m4EEpYDNhIJLurf3b/KAIzSI3YVOy"
        "w8Itvp5F+fFB1mknDB/RG5K0bpOfzX0eaJeY+ussOcFrtxM5wspq78JaujP0dVMWzOxl6AjsCX7wn6buHZCV8pqLT8VAImU3BeBr"
        "7T+CMwqfNxJXt8OLp7oD/jNAk5fprrnpQtXqqu52RTt71t64ddJy52EHpMwypHjV65uRhXgjTrlynZwLGP5fKDcD5XtgFGtRm9/F"
        "l76LnGKqUq3VG2gWTVXRrgXX9cYq/6jVV/n+Ct+o1fWPxopqo5qaO9hqedFVdQNtq7NfEEznI1QukAsHrxs5Y6GrgtFVIbrlZf2p"
        "mFG8L7yF7HRvZcVTekdcMA7eDtLdtXZbuRJtBz6h8GjosLFKum9EhXVXfQb8Sq+bwVHtHbyKrD2hKiRu6znUdaO0jcsN13m5HgNP"
        "Kfc2sM2GabPRkeumXOf1tX7nMo0CP62t2iMz7HoF3oA5rlcJwy8t8Q3g/eEXdHIZr6Cjy3Snir/cO7q1eXZcnpn38c6yGftKg8dG"
        "8OBwemy6Qe+uy7sV3Zu6U9VjY+uqPJvxn8mdij82rNBQvFKCoFJGOKQB7MeDVQQtgXwmWIUdtOo961jP6t6zvHnGFK2M35gms4d+"
        "X96tyrN8zLOG9V5H9S3PatZ73jOkaZ59aQl9D4B9Gg2XkaSer77ZqI2ywHcMWo1hGoEQuuoikGYBLHCul+rL2Va31l6rQ0PsxWKy"
        "nsZW3/528DTtYk/KdQg8NjwNGx7wEbRVLTzNcYDzM3zGErIOfdxNzG4Qe10jZuD1XpofimK8d8W6FWoWo9buDRt2/zwpvtqMIkBS"
        "QLCe9jb79ZDnJnLJD5BhY60pEaZbqA0BZvpjFLreJT+uW0anYelklUclKqNZMUuOnDf2d8IYRPric98HaC3MzZIjSya48NyLCvG/"
        "dhZObH4hpz0nmp0O+SCQ5wSe6MFag233ROLRsyJdz642Rmfg1zAdsoeF4gnoyTlYrxGsa0jsgGJ/WWC4xq6ht8Vxjsj22YvnYXK5"
        "fNl6hlpv1qxb9xQevqWV2mzOIgTLss8X2FQ/Ze3xuwQZYq/3vwgIp99Gm2MM/W8Ne5cajcvogmHQJ+7ZbmMcoB9GGv/Jfu/1F/hT"
        "Xwa8/f1GZYBw4G9Hpwt9RW/I1gEJvjGCF+neCJ+qC9S/zcIhs+5uwE3gLObDiA2s1mi10+k0mrn0VNR79mxgmfMhMia4+KSXPQHd"
        "GXnklyzlaXCUgcqTZ/EW7VEGaj4WSPXKxvkVGqduqc8tRvmhgGR/UOQ1+2sQXHljtofZDM92sSHu2w0+1Hq5gOoALiucDM1IxNIU"
        "TsKxL87NwUkvzpXCRaczmp/xxNGdTfwanBWK52agRW1kJCUkHuHbxDCArJzLZmFJ0B+ZmIh7GfdcpCds/pDMUuRCTj7V5LXCi2g4"
        "4F28uBeQjUR5dt6E+catZ78xaPXqwxd73Ya78QEaBAXruAMXQQLD8cA96nB/Tt+92ID364gAYMUI7Vi7mOkBdM1UDN2YygHsaNkL"
        "GwTJOXTOmsdf0JC2LrcWn6a0tXFQEWbaWQsI38IvbcBq4Tv2to15iR+5S6zInpZpTiIvPasEGBFIzGX8eVkbJAsVtkDHp6cz1OIE"
        "YtdEbt8Xz3BmLKGRBBcqKUILaera+pxSKTtfygTF+excAaSoGRC/2xVgItu97uYiRTqQV/gHyqdb+Y0rd1/0ywDcvi3Ylf15sS0y"
        "tPGbDZ3MXoBPgf3hQAQ1A9r8BrgPLRSdygho9omZ0z+oH0+fLv8gC3/D0ydWtbTzdBebdpXSDEQfLfngDAxHBl8F/R/vLuWW6ev4"
        "Ir/so9dKdZiGtqTaOZlDNsTc7nXpNlBLAPnVQAEq2AQA82gKuf6cHMLIwptRGrHbCuHusMM3YoQb5Nl/PSS5w2MTxPZp3rOOMhxu"
        "2CVoe1Vu19tmOmnlw0ZK2fcXWS7ZYuJLrnASSAL4QVy6dw8+hFlkn4JTjIEXkWiHLfM9xKPgVO+hI/yr5597TgQh40kn20VFkci2"
        "Q0yHqmLGgDHfJ3qqB+y1TV1c7ffaeHZTcEJTAewJ8vEGIa7bgw0au7+Ga11UnAzhGGU0TJyTRyZLjdM7rJKHu0ifGcuhlJTj/7e0"
        "KtpOIce0RbiCtDSGzhZmZ3OlhflsCTBMYbaULwFyOE7LQjoYgNWbKBl04bG+uRgE6CNwmz0LUeX3Xwtw+rM5PfQ5RMPFEnRbOIl4"
        "K5c9uVACFFFYgBV7cxiyGsdM9QVUk2ZP5mfxOc152Oqmz8EFsH4hdZAr2I/ownmcyxXtBkWrgRnnFZzXOXjhBaR+C0gA8rlC9mRx"
        "vhCZ05t4AOHjufdSMXZmM/Rw7qQ/t1ciQ9cbNbUeFepCNVdNnS6K2dniyXl5YvVS6w3JY0+3nMllF4pFMx39ABFItGOYBRE57gB6"
        "i2mHd6mdGXbUO0d2xDd95870m7SHeN/MmN2EnSHrwzsf2XLoIf2mZU/GD/lOMGOUTlcD+/DIi5tO+2eDuOb2GeMXjDsRwxu/CDvA"
        "L0dZ4oRaad3XoDUEMVMmCR8ylplnQDQemQfH4YFFXvf/nRVJwf5vUBxC58MHjD805gO8Vxb3X4nI2RPZiTxzctmSCVPZpRb6KTJV"
        "EvDFcUoUqfWAkNoO0TZ2Hr5rsVdJqG1Pwlv2LBYu3uWkA1/9WrMybHgMQB/Xn2l9AuYo5bKFOXJYO5ktFeHZwkKpSE7rFqj7sOhI"
        "jvp49IAO9RGYTowMTuAVkrvTbINK59W+xnXUaAAkwWNBn3ZzYTHaxasgpFt90LhZwBFAfvuwkQAjzZOWMLIoqC3k1rPUQoVXkA8L"
        "MMXynOw5ReoiZu2wUQou0LtpiwyJ/K7msX8j8rPy3iaTI/rVDMqBiuiDe0wB98Ta8tODj8kJCVlzifDEFU77U2Tu57oyoQALHrWJ"
        "nAMYGWe2QSbou66o2eFo0LvccNw+F0XxQF55nsF4QPq63IJ4v9lKDbisDGppPZJiH2kFC/ScB0sbfTRvAlw9WjfNJpnjfVlNIG5X"
        "wDjij8hLWeJZRRxZF+N995zpzhjFQyETOBdPD4wLY5Yt4A150TDL2ZyAR3Nml5FRdgFB3bkj8RecRuMhHJky/MVNF5ovScf6BiKr"
        "cs8LnAWm7hYrZ0lYfj/jxAH4zn+/g33pRwxqD3iMAdzfQhwC/LdrJ7CGQ6OgZdbFiN23KcQBZMrPld89WQzu0SDASWI0Bgg9GCFb"
        "bw377crGzI/WKu3WaCPbqVPABJnw0ex78+A9OQnCvtO0rVNDJ0kYNM1ycoSrdVq/8CatrMWkmmK3YifUEW7oWNB/PvvPZ18kbb+J"
        "brMC6fBuqVKq0E8dQcbxavUS/azmF2q6bSM/W6efuVyjBHeXtX6rMmyeXzE+PLbTX7hsG+clCIApe6uz1sabxTyyRzU8JPXGa71W"
        "d/TcKA1yWvDss8/i9pvXmoQrrSutuj0SfeESj58mlo3uiOiirRG/Es3eDgIKV1YiO639hsoaS8OFLheA/e7hBTbHzfS21YDDu3fZ"
        "sxK23M8Y5yErvi2eHVs6kJSef/r1LmAR5fEpnSu6ahRryr8qXpPWbY1albYn5KEXjfGIAw59IWd7ObF1fkzwGhvny39Z+pcf9K++"
        "sgn/vLq5fPzEWgalw1A5gzzf62F3RiikUQSwoe3eaYYNl0ESJDHzdMqOgKA3tUdRwZkR+Szhe9lR73v9fmPwApL10HYnUozMJxLQ"
        "qr1gdiRkVsVIy7LGR1CXg0q/f7aO4ribigCFr7Odymrj+daog8b2WqV7pTJE+/2vKSz+tuQK8MLu0ycq/daJFqyBw6TwmuBY+Euk"
        "onPwwZqs/szsugS/YxBlxPbq5Qy4CQJO7zKQbRw2xbvHivONAQv5kNzRkGPsAZ9Dr+5452Lc7AHST6ltJgPcIy/qL0iQtfIcEG0i"
        "hbLTjaAw6CrGx6FSX20oF4faOgYsEI0BFhbaay8p/EZ7g7c6aGzDuxwfxB9/WgMZRcZ0N0vrG2q9gexbeBkVqjj8c1cqo8ogZnwz"
        "uA5iYocD425qyRNIxwfko4ScBMmZSEoMkBEpdCq18xcjUXHiqy4KS9b/IJlCUZ3B/JV4ySqo799iRqdypaEIfws360XgPkZNQLEv"
        "dSvVdqMuVoXFyPN/YvqEziNNINYp7gPBQZs+DfBxNGU1NMANJSDGjRAx9+G0D1UIQWM46g0aaTsAhKc+/WZBYxVC4mPRYNyPbp3E"
        "tWNzmcMVTsFBCf/kfLf/ve71IIxlCo2Vytg1NJrWRjjlZGMiVDKyhYqKKz1Z4k+bJ58S9SvKEurQ6cUJUVWW983IW100ZDoRQ9bC"
        "far4LVix8Z8/aXpsvr+eGWY9FLNCoRssXa4oZTwhEMuYxhwLEEQnF4IfpdhbGyEL/zwvuG2LX3GWesk8WkY+x7okGmM+3Fqh9tiT"
        "CuxoFjHoi15hGvmiPbabUiwNGrzbYzHqW7/RF6CNs6O/4UR2H29zZ4ZTlwAcxaVjxFA+42i8V0JSb1tL+hkeMcVZCCFRWkLOD/M+"
        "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"
        "3LGuW/NLR18KuzH3MCTP/wWKDe5Z"
    ),
    "encoder.js": (
        "eNqFVFFv0lAUfudXnO2pJF1BExNTgsk2ddHEaJYZH4wPHdxCtbTQ3g7IVjNAtwfMFo3/whdcwDFgW7JfcO9f8Jd4zm11MGdMCL09"
        "/e73fed8vc3l4OmLRxsrYiIuxFCM5T5eT8RAnIuxGIE4gVd+8I4FJmBlAOJCdnBBEPqfgbjEUheXE0SXfG+HBXzLX3P9bRA/xFB+"
        "ll24+iYuiVd2CCmPr6ZASywpGXkg+3omlwPklz2QH5AtkbgQZ+gAqaeIHOJ1DBoJ4mqglMVUfhKniWPkHtE9cosZmUL+Marj84H8"
        "mCBkX/U2EjPZk0dZmPdFWmPA1UCcIcFI7ss+/Nz/CsrnKY0CmUdiIntobyh7hvL8BblxcibsOmUdmjpUdWjoUHdazA1NWA0Cq70W"
        "2TYLYHNjbTUuIJHsL2x6W2eVBaQOtTBW9Op56DJWxwBmshMnjuZM0igP0Na5CSqJEyx2aV8M8pAA+Ow0oVAMBlpOM73ZLLY1wgSS"
        "LTiuIxxYRx7rQPMWk/+GQ4a1f01LV/FeO3p/D+3gO3aOgl3CTsgDOhrL4xtjv8bJXtYkkgH66uOmBQ2EIxAIi4BD9faqaAcq9Ck9"
        "+y77RibjMg4ly9uxQiiCF7muDiXeSteFTCZkrm34Xo2FoVVhWLfCtlcCbRfKFrcwNbgl6zQniCHOQvEB7GYAHBu0pLpULELklZnt"
        "eKycRYaQ8S2nxvyIa5rCK9G6H/JniaxGKsiV8mYLEDAeBV4BYmTGoxZy4Hk0V2eB7Qc1yysxw/ObWraQKi+lPe7tpd0aTafMq8pL"
        "c65aZU6lylW5mlW+YW48rAnPbTssBYx566qqUedKBdK5pUQVxtd9j7MW15bvlpd1bLPpuO4ms8qPA9aImMfdtgk8iBg2RgSqFd4y"
        "6hF/UsOmH+J8NZJcvHvpePz+umvV6qyszomWzDybpICXPP4UYzKYbfoAYW5Ny/kdtbHwdcLp8nadmbDskFKOziAabkSW63D02IAc"
        "3MnnU5sJKWH+kJKCYV2f2WTst4aYnHA61ObfYcEKpRjr8JpAb5AlLmR+Aeflm5w="
    ),
}
# EMBED>>

CONTENT_TYPES = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8"}


def load_asset(name):
    """Байты файла страницы: страница одним файлом, web/ рядом или вшитая копия. None — нет такого файла."""
    if PAGE.is_file():
        return PAGE.read_bytes() if name == "index.html" else None
    if (WEB_DIR / "index.html").is_file():
        f = (WEB_DIR / name).resolve()
        return f.read_bytes() if f.is_file() and WEB_DIR.resolve() in f.parents else None
    blob = ASSETS.get(name)
    return zlib.decompress(base64.b64decode(blob)) if blob else None


# ---------- события: коллекторы данных ПК и шина для SSE ----------
# Страница открывает /api/events (Server-Sent Events). События: status (доступность источника), media («Сейчас играет»),
# notify (одно уведомление), notify-snapshot (последние при подключении, все с initial: true — старые, не новые).
# Коллекторы — потоки-демоны, стартуют при первом запросе и работают дальше. Текст уведомлений и треков в консоль не пишем.

SOURCES = ("media", "notify")
NOTES_KEEP, SNAPSHOT_N = 50, 20
ICON_PX, ICONS_KEEP = 128, 64  # значки приложений для уведомлений: сторона, сколько держать в памяти
MAC_EPOCH = 978307200  # 2001-01-01 (начало отсчёта времени в macOS) в секундах Unix

# Пакеты PyWinRT на источник: ровно то, что импортирует коллектор (необязательная зависимость)
PYWINRT = {
    "media": ["winrt-runtime", "winrt-Windows.Foundation", "winrt-Windows.Foundation.Collections",
              "winrt-Windows.Media.Control", "winrt-Windows.Storage.Streams"],
    # ApplicationModel нужен ради app_info: без него имя приложения у уведомления не читается
    "notify": ["winrt-runtime", "winrt-Windows.Foundation", "winrt-Windows.Foundation.Collections", "winrt-Windows.ApplicationModel",
               "winrt-Windows.UI.Notifications", "winrt-Windows.UI.Notifications.Management"],
}
FDA_REASON = "нужен Full Disk Access для Python/терминала"
FDA_HINT = ("Системные настройки → Конфиденциальность и безопасность → Полный доступ к диску: "
            "добавьте терминал (или Python), затем перезапустите start_web.py")
# Окно «Полный доступ к диску». Запросить его программно macOS не даёт (диалога, как у камеры, нет) — только открыть.
FDA_SETTINGS_URL = "x-apple.systempreferences:com.apple.preference.security?Privacy_AllFiles"


class Unavailable(Exception):
    """Источник сейчас недоступен: reason — коротко, hint — что сделать, fix — что страница может сделать сама
    (кнопка; "fda" — открыть настройки Full Disk Access)."""

    def __init__(self, reason, hint="", fix=""):
        super().__init__(reason)
        self.reason, self.hint, self.fix = reason, hint, fix


def now_ms():
    return int(time.time() * 1000)


def cover_id(data):
    """Короткий идентификатор обложки — по содержимому; страница перезапрашивает обложку, только когда он сменился."""
    return hashlib.sha1(data).hexdigest()[:12] if data else None


def sniff_image(data):
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if data[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    if data[:4] == b"GIF8":
        return "image/gif"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    if data[:2] == b"BM":
        return "image/bmp"
    return "application/octet-stream"


def blank_media(available=True):
    """available и пустое название — «ничего не играет»; available False — источник недоступен."""
    return {"available": available, "app": "", "title": "", "artist": "", "album": "", "playing": False,
            "position": 0.0, "duration": 0.0, "at": now_ms(), "coverId": None}


def media_changed(prev, cur, jump=2.0):
    """Публиковать ли состояние cur: сменился трек/состояние/обложка, либо позиция ушла от досчитанной на jump с и более
    (перемотка). Просто идущее время событий не плодит: страница досчитывает позицию сама от поля at."""
    if prev is None:
        return True
    if any(prev.get(k) != cur.get(k) for k in ("available", "app", "title", "artist", "album", "playing", "duration", "coverId")):
        return True
    expect = prev["position"] + ((cur["at"] - prev["at"]) / 1000 if prev["playing"] else 0)
    if prev["duration"]:
        expect = min(expect, prev["duration"])
    return abs(cur["position"] - expect) > jump


class Hub:
    """Шина событий. Коллекторы публикуют, у каждого SSE-клиента своя очередь; тут же — последнее состояние
    (оно уходит новому клиенту при подключении) и текущая обложка."""

    def __init__(self):
        self.lock = threading.Lock()
        self.clients = set()
        # starting: коллектор ещё не ответил — страница ждёт, а не пугает «недоступно»
        self.status = {s: {"source": s, "available": False, "reason": "запуск…", "hint": "", "starting": True} for s in SOURCES}
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу

    def _put(self, name, data):  # замок взят
        for q in list(self.clients):
            try:
                q.put_nowait((name, data))
            except queue.Full:  # клиент не читает: отключаем, EventSource переподключится и получит свежий снимок
                self.clients.discard(q)
                while not q.empty():
                    try:
                        q.get_nowait()
                    except queue.Empty:
                        break
                q.put_nowait(None)

    def subscribe(self):
        """(очередь, события для начала): снимок и подписка — под одним замком, ничего не потеряется и не задвоится."""
        q = queue.Queue(maxsize=256)
        with self.lock:
            init = [("status", dict(s)) for s in self.status.values()]
            init.append(("media", dict(self.media)))
            init.append(("notify-snapshot", [dict(n, initial=True) for n in list(self.notes)[-SNAPSHOT_N:]]))
            self.clients.add(q)
        return q, init

    def unsubscribe(self, q):
        with self.lock:
            self.clients.discard(q)

    def set_status(self, source, available, reason="", hint="", fix=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
        if fix:
            st["fix"] = fix
        with self.lock:
            if self.status[source] == st:
                return
            self.status[source] = st
            self._put("status", dict(st))
            if source == "media" and not available and self.media["available"]:
                self.media = blank_media(False)
                self._put("media", dict(self.media))

    def set_cover(self, data):
        """Обложка текущего трека (None — нет). Вызывать до push_media: к моменту события /api/cover уже отдаёт."""
        with self.lock:
            self.cover, self.cover_id = data or b"", cover_id(data)
            return self.cover_id

    def get_cover(self, cid):
        with self.lock:
            return self.cover if cid and cid == self.cover_id else None

    def push_media(self, state):
        with self.lock:
            state["coverId"] = self.cover_id
            if media_changed(self.media, state):
                self.media = state
                self._put("media", dict(state))

    def add_note(self, note):
        with self.lock:
            self.notes.append(note)
            self._put("notify", dict(note))

    def has_icon(self, app_id):
        with self.lock:
            return app_id in self.icons

    def set_icon(self, app_id, data):
        with self.lock:
            if len(self.icons) >= ICONS_KEEP and app_id not in self.icons:
                self.icons.pop(next(iter(self.icons)))
            self.icons[app_id] = data or b""

    def get_icon(self, app_id):
        """PNG значка приложения app_id; на macOS при первом запросе достаётся из системы. None — значка нет."""
        with self.lock:
            data = self.icons.get(app_id)
        if data is None and sys.platform == "darwin" and valid_app_id(app_id):
            data = mac_app_icon(app_id)
            self.set_icon(app_id, data)
        return data or None


HUB = Hub()


def sse_bytes(name, data):
    return f"event: {name}\ndata: {json.dumps(data, ensure_ascii=False, separators=(',', ':'))}\n\n".encode()


# --- Windows (PyWinRT) ---


WIN_BROWSERS = (("msedge", "Edge"), ("chrome", "Chrome"), ("firefox", "Firefox"), ("brave", "Brave"), ("opera", "Opera"))


def win_app_label(aumid):
    """Имя приложения из AppUserModelID: «SpotifyAB.SpotifyMusic_zpdnekdrzrea0!Spotify» -> «Spotify», «chrome.exe» -> «chrome»."""
    s = (aumid or "").split("!")[-1]
    if s.lower().endswith(".exe"):
        s = s[:-4]
    for prefix, name in WIN_BROWSERS:  # у браузеров AUMID вида «MSEdge.127.0.0.1_index.html.профиль.Default»
        if s.lower().startswith(prefix):
            return name
    return s.split(".")[-1] or s


def win_note(n, toast_generic):
    """Уведомление WinRT -> наше; None, если текста нет. app_info у некоторых уведомлений бросает исключение — тогда пусто."""
    try:
        binding = n.notification.visual.get_binding(toast_generic)
        texts = [t.text for t in binding.get_text_elements()] if binding else []
    except Exception:
        texts = []
    texts = [t for t in texts if t]
    if not texts:
        return None
    app_id = app = ""
    try:
        app_id = n.app_info.app_user_model_id or ""
        app = n.app_info.display_info.display_name or ""
    except Exception:
        pass
    try:
        t = int(n.creation_time.timestamp() * 1000)
    except Exception:
        t = now_ms()
    return {"id": f"w{n.id}", "appId": app_id, "app": app or win_app_label(app_id), "title": texts[0],
            "body": "\n".join(texts[1:]), "time": t}


async def win_app_icon(n, Size, DataReader):
    """Значок приложения уведомления (app_info.display_info.get_logo) или b"". Бывает и не PNG — страница разберёт сама."""
    try:
        data = await win_read_bytes(n.app_info.display_info.get_logo(Size(ICON_PX, ICON_PX)), DataReader, 1 << 20)
    except Exception:
        return b""
    return data if data and sniff_image(data) != "application/octet-stream" else b""


async def win_read_bytes(ref, DataReader, limit=8 << 20):
    """Байты потока WinRT (IRandomAccessStreamReference.open_read_async); None — пусто или больше limit."""
    stream = await ref.open_read_async()
    size = int(stream.size)
    if not 0 < size <= limit:
        return None
    reader = DataReader(stream.get_input_stream_at(0))
    await reader.load_async(size)
    buf = bytearray(size)
    reader.read_bytes(buf)
    return bytes(buf)


def win_pick_session(mgr, playing):
    """Сессия для экрана: играющая, а если такой нет — текущая по мнению Windows. Текущей Windows считает ту, с которой
    пользователь работал последней: она может стоять на паузе, пока музыка идёт в другом плеере."""
    def plays(s):
        try:
            return s.get_playback_info().playback_status == playing
        except Exception:
            return False
    cur = mgr.get_current_session()
    if cur is not None and plays(cur):
        return cur
    sessions = list(mgr.get_sessions())
    return next((s for s in sessions if plays(s)), cur if cur is not None else next(iter(sessions), None))


async def win_media_loop(state):
    import asyncio
    from winrt.windows.media.control import (
        GlobalSystemMediaTransportControlsSessionManager as Manager,
        GlobalSystemMediaTransportControlsSessionPlaybackStatus as PStatus)
    from winrt.windows.storage.streams import DataReader
    mgr = await Manager.request_async()
    HUB.set_status("media", True)
    key, tries = None, 0
    while True:
        ses = win_pick_session(mgr, PStatus.PLAYING)
        if ses is None:
            key = None
            HUB.set_cover(None)
            HUB.push_media(blank_media())
            await asyncio.sleep(1)
            continue
        try:
            props = await ses.try_get_media_properties_async()
        except Exception:
            props = None
        app = win_app_label(ses.source_app_user_model_id)
        title, artist, album = ((props.title or ""), (props.artist or ""), (props.album_title or "")) if props else ("", "", "")
        k = (app, title, artist, album)
        if k != key:
            key, tries = k, 0
            HUB.set_cover(None)
        # обложка приходит не всегда сразу вместе с названием (браузеры, Spotify): повторить несколько опросов
        if props and props.thumbnail and HUB.cover_id is None and tries < 6:
            tries += 1
            try:
                HUB.set_cover(await win_read_bytes(props.thumbnail, DataReader))
            except Exception:
                pass
        s = {"available": True, "app": app, "title": title, "artist": artist, "album": album, "playing": False,
             "position": 0.0, "duration": 0.0, "at": now_ms()}
        try:
            s["playing"] = ses.get_playback_info().playback_status == PStatus.PLAYING
            tl = ses.get_timeline_properties()
            start = tl.start_time.total_seconds()
            pos = tl.position.total_seconds() - start
            s["duration"] = round(max(0.0, tl.end_time.total_seconds() - start), 1)
            if s["playing"]:  # позиция снята в last_updated_time; у приложений без таймлайна там 0001 год — не досчитываем
                age = time.time() - tl.last_updated_time.timestamp()
                if 0 <= age < 3600:
                    pos += age
            s["position"] = round(min(max(0.0, pos), s["duration"]) if s["duration"] else max(0.0, pos), 1)
        except Exception:
            pass
        HUB.push_media(s)
        await asyncio.sleep(1)


async def win_notify_loop(state):
    import asyncio
    from winrt.windows.ui.notifications import KnownNotificationBindings, NotificationKinds
    from winrt.windows.ui.notifications.management import UserNotificationListener, UserNotificationListenerAccessStatus
    lst = UserNotificationListener.current
    if not state.get("asked"):
        state["asked"] = True
        try:
            await lst.request_access_async()
        except Exception:
            pass
    try:  # значки приложений — необязательно: без Storage.Streams уведомления идут без них
        from winrt.windows.foundation import Size
        from winrt.windows.storage.streams import DataReader
    except ImportError:
        Size = DataReader = None
    toast = KnownNotificationBindings.toast_generic
    seen = state.get("seen")  # None — первый опрос: то, что уже лежит в центре уведомлений, не «новое»
    while True:
        if lst.get_access_status() != UserNotificationListenerAccessStatus.ALLOWED:
            HUB.set_status("notify", False, "нет доступа к уведомлениям",
                           "Параметры → Конфиденциальность → Уведомления: разрешить доступ к уведомлениям")
            await asyncio.sleep(5)
            continue
        HUB.set_status("notify", True)
        cur = {n.id: n for n in await lst.get_notifications_async(NotificationKinds.TOAST)}
        first = seen is None
        fresh = sorted((n for i, n in cur.items() if i not in (seen or ())), key=lambda n: (n.creation_time, n.id))
        for n in fresh:
            note = win_note(n, toast)
            if note:
                if DataReader and note["appId"] and not HUB.has_icon(note["appId"]):  # до события: страница сразу спросит значок
                    HUB.set_icon(note["appId"], await win_app_icon(n, Size, DataReader))
                if first:
                    note["initial"] = True
                HUB.add_note(note)
        seen = state["seen"] = set(cur)
        await asyncio.sleep(1.5)


# --- macOS ---


def mac_abs_ms(t):
    """Время macOS (секунды с 2001-01-01) -> миллисекунды Unix."""
    return int((float(t) + MAC_EPOCH) * 1000)


MAC_NAMES = {"com.apple.mobilesms": "Сообщения", "com.apple.mail": "Почта", "com.apple.ical": "Календарь",
             "com.apple.reminders": "Напоминания", "com.apple.facetime": "FaceTime", "com.tinyspeck.slackmacgap": "Slack",
             "ru.keepcoder.telegram": "Telegram", "com.tdesktop.telegram": "Telegram", "com.hnc.discord": "Discord",
             "net.whatsapp.whatsapp": "WhatsApp", "com.anthropic.claudefordesktop": "Claude", "org.openvpn.client.app": "OpenVPN"}
# Последняя часть идентификатора, которая ничего не говорит: «org.openvpn.client.app» — тогда берётся предыдущая
MAC_GENERIC = {"app", "client", "desktop", "mac", "macos", "osx", "application"}


def mac_app_name(ident):
    """Идентификатор пакета -> имя: известные по таблице, остальные — последняя содержательная часть
    («com.foo.Bar» -> «Bar», «org.foo.client.app» -> «foo»)."""
    ident = ident or ""
    if ident.lower() in MAC_NAMES:
        return MAC_NAMES[ident.lower()]
    parts = [p for p in ident.split(".") if p]
    while len(parts) > 1 and parts[-1].lower() in MAC_GENERIC:
        parts.pop()
    return parts[-1] if parts else ident


def valid_app_id(app_id):
    """Идентификатор приложения из запроса страницы: bundle id или AUMID — без пробелов и управляющих знаков."""
    return bool(re.fullmatch(r"[\w.!\-]{1,200}", app_id or ""))


# Значок приложения по bundle id: NSWorkspace через JavaScript for Automation (только стандартные средства macOS),
# перерисовка в квадрат ICON_PX и PNG в base64 на stdout. Нет такого приложения — пустая строка.
MAC_ICON_JS = """ObjC.import('AppKit');
function run(argv) {
  const ws = $.NSWorkspace.sharedWorkspace, url = ws.URLForApplicationWithBundleIdentifier(argv[0]), n = Number(argv[1]);
  if (!url || url.isNil()) return "";
  const img = ws.iconForFile(url.path);
  const rep = $.NSBitmapImageRep.alloc.initWithBitmapDataPlanesPixelsWidePixelsHighBitsPerSampleSamplesPerPixelHasAlphaIsPlanarColorSpaceNameBytesPerRowBitsPerPixel(null, n, n, 8, 4, true, false, $.NSDeviceRGBColorSpace, 0, 0);
  $.NSGraphicsContext.saveGraphicsState;
  $.NSGraphicsContext.setCurrentContext($.NSGraphicsContext.graphicsContextWithBitmapImageRep(rep));
  img.drawInRectFromRectOperationFraction($.NSMakeRect(0, 0, n, n), $.NSZeroRect, $.NSCompositingOperationCopy, 1);
  $.NSGraphicsContext.restoreGraphicsState;
  return rep.representationUsingTypeProperties($.NSBitmapImageFileTypePNG, $()).base64EncodedStringWithOptions(0).js;
}"""


def mac_app_icon(bundle_id, run=subprocess.run):
    """PNG значка приложения bundle_id или b"" (нет приложения, ошибка osascript)."""
    try:
        r = run(["osascript", "-l", "JavaScript", "-e", MAC_ICON_JS, bundle_id, str(ICON_PX)],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10)
        data = base64.b64decode(r.stdout.strip() or b"", validate=True)
    except (OSError, subprocess.SubprocessError, ValueError):
        return b""
    return data if sniff_image(data) == "image/png" else b""


def mac_record(rec_id, ident, data, delivered, now=None):
    """Строка таблицы record базы Notification Center -> уведомление; None, если текста нет или plist не разобрался."""
    try:
        req = plistlib.loads(bytes(data)).get("req") or {}
    except Exception:
        return None
    title, sub, body = (str(req.get(k) or "") for k in ("titl", "subt", "body"))
    if not (title or sub or body):
        return None
    ident = ident or ""
    t = mac_abs_ms(delivered) if delivered else (now or now_ms())
    return {"id": mac_note_id(rec_id, delivered), "appId": ident, "app": mac_app_name(ident), "title": title or sub,
            "body": "\n".join(x for x in ((sub if title else ""), body) if x), "time": t}


def mac_db_candidates():
    paths = [pathlib.Path.home() / "Library/Group Containers/group.com.apple.usernoted/db2/db"]  # macOS 15+
    try:
        r = subprocess.run(["getconf", "DARWIN_USER_DIR"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=5)
        d = r.stdout.decode().strip()
        if d:
            paths.append(pathlib.Path(d) / "com.apple.notificationcenter/db2/db")
    except (OSError, subprocess.SubprocessError):
        pass
    return paths


def mac_pick_db(paths, stat=os.stat):
    """(путь, отказано): первая существующая база; отказано — к какой-то из баз нет доступа (Full Disk Access)."""
    denied = False
    for p in paths:
        try:
            stat(p)
            return p, denied
        except PermissionError:
            denied = True
        except OSError:
            pass
    return None, denied


def mac_note_id(rec_id, delivered):
    """Идентификатор уведомления: rec_id и время доставки. Одного rec_id мало: записи, убранные из Центра уведомлений
    (Telegram убирает прочитанные, пользователь смахивает), освобождают номера, и SQLite отдаёт их новым записям."""
    return f"m{rec_id}" + (f".{round(float(delivered) * 1000)}" if delivered else "")


MAC_KEYS_SQL = "SELECT rec_id, delivered_date FROM record"
MAC_NOTE_SQL = ("SELECT r.rec_id, a.identifier, r.data, r.delivered_date FROM record r "
                "LEFT JOIN app a ON a.app_id = r.app_id WHERE r.rec_id IN ({})")


def mac_poll(db, seen):
    """Один опрос базы: (новые уведомления от старых к новым, ключи всех записей). seen — ключи прошлого опроса
    (None — первый опрос: из того, что уже лежит в центре уведомлений, последние SNAPSHOT_N с initial).
    Новое ищется сравнением наборов, а не «rec_id больше последнего»: номера удалённых записей SQLite выдаёт снова."""
    keys = {mac_note_id(i, d): (i, d or 0) for i, d in db.execute(MAC_KEYS_SQL)}
    first = seen is None
    fresh = sorted((v for k, v in keys.items() if first or k not in seen), key=lambda v: (v[1], v[0]))
    if first:
        fresh = fresh[-SNAPSHOT_N:]
    notes = []
    if fresh:
        ids = [i for i, _ in fresh]
        rows = {r[0]: r for r in db.execute(MAC_NOTE_SQL.format(",".join("?" * len(ids))), ids)}
        for i, _ in fresh:
            note = i in rows and mac_record(*rows[i])
            if note:
                if first:
                    note["initial"] = True
                notes.append(note)
    return notes, set(keys)


def mac_notify_loop(state):
    import sqlite3
    path, denied = mac_pick_db(mac_db_candidates())
    if not path:
        raise Unavailable(FDA_REASON, FDA_HINT, "fda") if denied else Unavailable("база уведомлений не найдена")
    try:
        db = sqlite3.connect("file:" + urllib.parse.quote(str(path)) + "?mode=ro", uri=True, timeout=2)
        db.execute("SELECT 1 FROM record LIMIT 1")
    except (sqlite3.OperationalError, PermissionError) as e:
        if isinstance(e, PermissionError) or "unable to open" in str(e) or "not authorized" in str(e):
            raise Unavailable(FDA_REASON, FDA_HINT, "fda")
        raise
    HUB.set_status("notify", True)
    try:
        while True:
            notes, state["seen"] = mac_poll(db, state.get("seen"))
            for note in notes:
                HUB.add_note(note)
            time.sleep(2)
    finally:
        db.close()


# Только Spotify, Music и Chrome и только когда уже запущены (pgrep): сам скрипт приложение запускать не должен
# Chrome: вкладки опрашиваются через AppleScript (navigator.mediaSession), для этого в меню Chrome
# «Вид → Разработчикам → Разрешить JavaScript из событий Apple» должно быть включено (иначе ошибка 12).
# Позиция: у большинства сайтов — currentTime/duration первого audio/video; Яндекс Музыка играет не через них, у неё
# время только в ползунке плеера (input[type=range], max — длительность в секундах), поэтому запасной вариант — он.
CHROME_JS = ("(function(){var s=navigator.mediaSession;if(!s||!s.metadata)return '';var m=s.metadata,"
             "l=[].slice.call(document.querySelectorAll('audio,video')),e=l.filter(function(x){return !x.paused})[0]||l[0],"
             "g=String.fromCharCode(31),a=m.artwork&&m.artwork.length?new URL(m.artwork[m.artwork.length-1].src,location.href).href:'',"
             "p=s.playbackState!=='none'?s.playbackState:(e&&!e.paused?'playing':'paused'),"
             "t=e&&isFinite(e.duration)&&e.duration>0?e.currentTime:-1,d=t<0?0:e.duration;"
             "if(t<0){var r=[].slice.call(document.querySelectorAll('input[type=range]')).filter(function(x){"
             "return +x.max>1&&!/volume/i.test(x.className)}).sort(function(x,y){"
             "return /timecode|progress|seek/i.test(y.className)-/timecode|progress|seek/i.test(x.className)})[0];"
             "t=r?+r.value:0;d=r?+r.max:0}"
             "return [p,m.title,m.artist,m.album,t,d,a].join(g)})()")
MAC_PLAYERS = {
    "Spotify": ['tell application "Spotify"', 'if player state is stopped then return ""', "set t to current track",
                "set us to character id 31",
                "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
                " & (player position as text) & us & ((duration of t) as text) & us & (artwork url of t)", "end tell"],
    "Music": ['tell application "Music"', 'if player state is stopped then return ""', "set t to current track",
              "set us to character id 31",
              "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
              ' & (player position as text) & us & ((duration of t) as text) & us & ""', "end tell"],
    "Google Chrome": ['tell application "Google Chrome"', 'set best to ""', "repeat with w in windows", "repeat with t in tabs of w",
                      'if (URL of t) starts with "http" then', "try", f'set r to execute t javascript "{CHROME_JS}"',
                      'if r is not missing value and r is not "" then', 'if r starts with "playing" then return r',
                      'if best is "" then set best to r', "end if", "on error number n", "if n is 12 then error number 12",
                      "end try", "end if", "end repeat", "end repeat", "return best", "end tell"],
}


def parse_mac_media(app, out, now=None):
    """Строка osascript («состояние US название US исполнитель US альбом US позиция US длительность US обложка») ->
    состояние media + поле artwork (ссылка); None — не играет/не разобралось. Spotify отдаёт длительность в мс, Music — в с."""
    f = out.strip("\r\n").split("\x1f")
    if len(f) < 6 or not f[1]:
        return None
    try:
        pos, dur = (float(x.replace(",", ".")) for x in f[4:6])  # в русской локали запятая
    except ValueError:
        return None
    if app == "Spotify":
        dur /= 1000
    art = f[6].strip() if len(f) > 6 else ""
    return {"available": True, "app": app, "title": f[1], "artist": f[2], "album": f[3], "playing": f[0].strip().lower() == "playing",
            "position": round(pos, 1), "duration": round(dur, 1), "at": now or now_ms(), "artwork": art if art.startswith("https://") else ""}


def mac_running(name):
    return subprocess.run(["pgrep", "-x", name], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def mac_media_loop(state):
    import urllib.request
    while True:
        best = None
        chrome_js_off = False
        for app, lines in MAC_PLAYERS.items():
            if not mac_running(app):
                continue
            r = subprocess.run(["osascript"] + [a for ln in lines for a in ("-e", ln)], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=20 if app == "Google Chrome" else 8)
            if r.returncode != 0:
                if app == "Google Chrome" and b"(12)" in r.stderr:
                    chrome_js_off = True  # скажем об этом, только если трек не нашёлся в другом плеере
                    continue
                if b"-1743" in r.stderr:  # пользователь отказал в «Автоматизации» (или ещё не отвечал)
                    raise Unavailable("нет разрешения «Автоматизация» для Spotify/Music",
                                      "Системные настройки → Конфиденциальность и безопасность → Автоматизация: "
                                      "разрешить терминалу управлять Spotify/Music")
                continue
            info = parse_mac_media(app, r.stdout.decode("utf-8", "replace"))
            if info and (best is None or (info["playing"] and not best["playing"])):
                best = info
        if best is None and chrome_js_off:
            raise Unavailable("Chrome не отдаёт данные о треке",
                              "в Chrome: меню Вид → Разработчикам → Разрешить JavaScript из событий Apple")
        if best is None:
            state.pop("art", None)
            HUB.set_cover(None)
            HUB.push_media(blank_media())
        else:
            art = best.pop("artwork")
            if art != state.get("art"):
                state["art"] = art
                data = None
                if art:
                    try:
                        with urllib.request.urlopen(art, timeout=5) as resp:
                            data = resp.read(8 << 20)
                    except Exception:
                        pass
                HUB.set_cover(data)
            HUB.push_media(best)
        HUB.set_status("media", True)  # дошли до конца без отказа в «Автоматизации»; повтор того же — пустая операция
        time.sleep(2)


# --- запуск коллекторов ---

_collectors_lock = threading.Lock()
_collectors_started = False


def collector(source, loop, pyw=False):
    """Тело потока коллектора: loop(state) крутится вечно; недоступность и сбои — в status, повтор через несколько секунд.
    state переживает перезапуск цикла (что уже видели). Корутина запускается в собственном цикле asyncio."""
    state = {}
    while True:
        try:
            if inspect.iscoroutinefunction(loop):
                import asyncio
                asyncio.run(loop(state))
            else:
                loop(state)
        except Unavailable as e:
            HUB.set_status(source, False, e.reason, e.hint, e.fix)
            time.sleep(5)
        except ImportError as e:
            if pyw and isinstance(e, ModuleNotFoundError):
                HUB.set_status(source, False, "нет пакета PyWinRT", "pip install " + " ".join(PYWINRT[source]))
            else:
                HUB.set_status(source, False, "не загрузился " + (e.name or "модуль"))
            time.sleep(15)  # поставили пакет — подхватится без перезапуска сервера
            importlib.invalidate_caches()
        except Exception as e:  # текст исключения может содержать данные — в статус только тип
            HUB.set_status(source, False, "сбой: " + type(e).__name__)
            time.sleep(5)


def start_collectors():
    """Запустить коллекторы один раз — при первом запросе /api/events."""
    global _collectors_started
    with _collectors_lock:
        if _collectors_started:
            return
        _collectors_started = True
    if sys.platform == "win32":
        loops = {"media": (win_media_loop, True), "notify": (win_notify_loop, True)}
    elif sys.platform == "darwin":
        loops = {"media": (mac_media_loop, False), "notify": (mac_notify_loop, False)}
    else:
        for s in SOURCES:
            HUB.set_status(s, False, "пока только Windows и macOS")
        return
    for source, (loop, pyw) in loops.items():
        threading.Thread(target=collector, args=(source, loop, pyw), daemon=True, name=f"collect-{source}").start()
    print(f"[web] события: коллекторы {', '.join(loops)} запущены")


# ---------- HTTP ----------


class Server(http.server.ThreadingHTTPServer):
    # HTTPServer включает SO_REUSEADDR, а в Windows это даёт второму процессу слушать тот же порт —
    # повторный запуск не замечал работающий сервер. Без него занятый порт даёт OSError.
    allow_reuse_address = sys.platform != "win32"
    daemon_threads = True


class Handler(http.server.BaseHTTPRequestHandler):

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")  # правки страницы видны без жёсткой перезагрузки
        super().end_headers()

    def log_message(self, fmt, *args):
        pass

    def _origin_ok(self):
        # WebSocket не ограничен CORS: без проверки любой открытый сайт мог бы слать UDP через этот мост
        port = self.server.server_address[1]
        return self.headers.get("Origin") in (f"http://localhost:{port}", f"http://127.0.0.1:{port}")

    def _local_only(self):
        """Для /api/events и /api/cover: данные ПК (треки, уведомления) не должны уходить чужому сайту. SSE не ограничен CORS,
        как и WebSocket: чужой Origin и межсайтовый запрос отклоняем; Host — против DNS rebinding (чужое имя на 127.0.0.1)."""
        port = self.server.server_address[1]
        if self.headers.get("Host") not in (f"localhost:{port}", f"127.0.0.1:{port}"):
            return False
        if self.headers.get("Origin") is not None and not self._origin_ok():
            return False
        return self.headers.get("Sec-Fetch-Site", "same-origin") in ("same-origin", "none")

    def _json(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path == "/api/discover":
            return self._json(200, {"devices": discover(), "local": local_ipv4()})
        if url.path == "/ws":
            return self._bridge(urllib.parse.parse_qs(url.query))
        if url.path in ("/api/events", "/api/cover", "/api/icon"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            if url.path == "/api/events":
                return self._events()
            q = urllib.parse.parse_qs(url.query)
            data = HUB.get_icon((q.get("app") or [""])[0]) if url.path == "/api/icon" else HUB.get_cover((q.get("id") or [""])[0])
            if not data:
                return self.send_error(404)
            self.send_response(200)
            self.send_header("Content-Type", sniff_image(data))
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            return self.wfile.write(data)
        name = urllib.parse.unquote(url.path).lstrip("/") or "index.html"
        data = load_asset(name)
        if data is None:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", CONTENT_TYPES.get(pathlib.PurePosixPath(name).suffix, "application/octet-stream"))
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_POST(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path != "/api/open-fda-settings":
            return self.send_error(404)
        # открыть окно настроек — тоже только по нажатию на странице espdisp, не с чужого сайта
        if not self._local_only() or not self._origin_ok():
            return self.send_error(403, "Forbidden", "только для страницы espdisp")
        if sys.platform != "darwin":
            return self._json(400, {"ok": False, "error": "только macOS"})
        try:
            subprocess.run(["open", FDA_SETTINGS_URL], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=10, check=True)
        except (OSError, subprocess.SubprocessError):
            return self._json(500, {"ok": False, "error": "не удалось открыть Системные настройки"})
        return self._json(200, {"ok": True})

    def _events(self):
        """Server-Sent Events: при подключении — status обоих источников, media, notify-snapshot; дальше — что публикуют
        коллекторы. Раз в 15 с комментарий-пинг: так видно оборвавшегося клиента, и прокси не закрывают молчащий поток."""
        q, init = HUB.subscribe()
        start_collectors()
        self.close_connection = True
        try:
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("X-Accel-Buffering", "no")
            self.end_headers()
            self.wfile.write(b"retry: 3000\n\n")
            for name, data in init:
                self.wfile.write(sse_bytes(name, data))
            while True:
                try:
                    item = q.get(timeout=15)
                except queue.Empty:
                    self.wfile.write(b": ping\n\n")
                    continue
                if item is None:
                    break
                self.wfile.write(sse_bytes(*item))
        except OSError:
            pass
        finally:
            HUB.unsubscribe(q)

    def _bridge(self, q):
        if not self._origin_ok() or self.headers.get("Upgrade", "").lower() != "websocket":
            # статус — только ASCII (строка статуса HTTP в latin-1), пояснение — в теле
            return self.send_error(403, "Forbidden", "мост принимает подключения только от страницы espdisp")
        host = (q.get("host") or [""])[0].strip()
        ip = host if is_lan(host) else (resolve(host) if host.endswith(".local") else None)
        if not ip or not is_lan(ip):
            return self.send_error(400, "Bad Request", f"не адрес локальной сети: {host!r}")

        key = self.headers.get("Sec-WebSocket-Key", "")
        accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
        self.send_response(101)
        self.send_header("Upgrade", "websocket")
        self.send_header("Connection", "Upgrade")
        self.send_header("Sec-WebSocket-Accept", accept)
        self.end_headers()
        self.wfile.flush()
        self.close_connection = True

        udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        udp.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)
        udp.connect((ip, UDP_PORT))
        udp.settimeout(0.5)
        lock, stop = threading.Lock(), threading.Event()
        # Темп фрагментов FRAME (CAPS.udp_pace) выдерживает мост, а не страница: таймеры фоновой вкладки
        # Chrome урезает до раза в секунду и реже — кадр уходил секундами, поток падал до 0 fps
        udp_pace = [0]

        def send_ws(op, payload=b""):
            with lock:
                self.connection.sendall(ws_frame(op, payload))

        def udp_to_ws():
            while not stop.is_set():
                try:
                    data = udp.recv(2048)
                except socket.timeout:
                    continue
                except OSError:  # ICMP «порт недоступен» и т. п. — плата перезагружается; не рвём мост
                    time.sleep(0.05)
                    continue
                caps = parse_caps(data)
                if caps:
                    udp_pace[0] = caps["udp_pace"]
                try:
                    send_ws(0x2, data)
                except OSError:
                    break
            stop.set()

        print(f"[web] Wi-Fi мост: страница <-> {ip}:{UDP_PORT}" + (f" ({host})" if host != ip else ""))
        send_ws(0x1, json.dumps({"ip": ip}).encode())  # первым сообщением — куда подключились
        th = threading.Thread(target=udp_to_ws, daemon=True)
        th.start()
        try:
            while not stop.is_set():
                op, data = ws_read(self.rfile)
                if op == 0x2:  # один бинарный кадр = одна датаграмма ESPD (страница сама режет кадры на фрагменты)
                    group, frag = udp_pace[0] & 0x0F, data[6] if len(data) >= HDR.size else 0
                    if group and frag and frag % group == 0 and data[3] == FRAME_T:
                        pause((udp_pace[0] >> 4) / 1000)
                    try:
                        udp.send(data)
                    except OSError:
                        pass
                elif op == 0x9:
                    send_ws(0xA, data)
                elif op == 0x8:
                    try:
                        send_ws(0x8, data[:2])
                    except OSError:
                        pass
                    break
        except (WsClosed, OSError, struct.error):
            pass
        finally:
            stop.set()
            th.join(1)
            udp.close()
            print(f"[web] Wi-Fi мост к {ip} закрыт")


# ---------- запуск ----------


def chromium_candidates():
    """Пути/команды Chrome и Edge для текущей ОС (в порядке предпочтения)."""
    if sys.platform == "win32":
        roots = [os.environ.get(k) for k in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA")]
        rel = [r"Google\Chrome\Application\chrome.exe", r"Microsoft\Edge\Application\msedge.exe"]
        return [os.path.join(r, p) for p in rel for r in roots if r]
    if sys.platform == "darwin":
        return ["/Applications/Google Chrome.app", "/Applications/Microsoft Edge.app", "/Applications/Chromium.app"]
    return [shutil.which(n) for n in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser",
                                      "microsoft-edge") if shutil.which(n)]


def open_page(url, chromium=False):
    """По умолчанию — браузер, выбранный в системе; chromium=True — принудительно Chrome/Edge."""
    if not chromium:
        print("[web] открываю в браузере по умолчанию")
        webbrowser.open(url)
        return
    for c in chromium_candidates():
        if not os.path.exists(c):
            continue
        try:
            if sys.platform == "darwin":
                subprocess.Popen(["open", "-a", c, url])
            else:
                subprocess.Popen([c, url])
            print(f"[web] открываю в {pathlib.Path(c).stem}")
            return
        except OSError:
            continue
    print("[web] Chrome/Edge не найдены — открываю браузер по умолчанию (Web Serial нужен Chromium)")
    webbrowser.open(url)


# ---------- прежние копии сервера ----------
# Сервер, запущенный раньше (в забытом окне, из другой папки, старой версии), держит порт и раздаёт старую страницу —
# новый запуск его останавливает. Копия — процесс Python, в командной строке которого этот же файл (по имени).


def is_duplicate(cmd, name):
    """Командная строка cmd — запуск скрипта name интерпретатором Python (путь и кавычки любые)."""
    cmd = cmd or ""
    if "python" not in cmd.lower():
        return False
    return re.search(r'(^|[\\/\s"\'])' + re.escape(name) + r'(?=["\'\s]|$)', cmd, re.I) is not None


def parse_process_list(text):
    """Строки «PID<таб или пробел>командная строка» -> [(pid, cmd)]; лишнее пропускается."""
    out = []
    for line in text.splitlines():
        m = re.match(r"\s*(\d+)\s+(.*\S)", line)
        if m:
            out.append((int(m.group(1)), m.group(2)))
    return out


def list_processes():
    """[(pid, командная строка)] процессов Python; пусто, если список получить не удалось (тогда копии не ищем)."""
    try:
        if sys.platform == "win32":
            # psutil не в стандартной библиотеке, wmic в новых Windows убран — Get-CimInstance через PowerShell
            ps = ("[Console]::OutputEncoding = [Text.Encoding]::UTF8; Get-CimInstance Win32_Process -Filter "
                  "\"Name like 'python%'\" | ForEach-Object { \"$($_.ProcessId)`t$($_.CommandLine)\" }")
            r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps], stdout=subprocess.PIPE,
                               stderr=subprocess.DEVNULL, timeout=15, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        else:
            r = subprocess.run(["ps", "-axo", "pid=,command="], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return []
    return parse_process_list(r.stdout.decode("utf-8", "replace"))


def stop_duplicates():
    """Остановить другие запущенные копии этого сервера. Возвращает [(pid, cmd)] остановленных."""
    me = {os.getpid(), os.getppid()}  # родитель — например, лаунчер py.exe с той же командной строкой
    name = pathlib.Path(__file__).name
    stopped = []
    for pid, cmd in list_processes():
        if pid in me or not is_duplicate(cmd, name):
            continue
        try:
            os.kill(pid, signal.SIGTERM)  # в Windows — TerminateProcess
            stopped.append((pid, cmd))
        except OSError:
            pass  # уже завершился или чужой пользователь
    return stopped


def bind_server(port, wait=5.0):
    """Сервер на 127.0.0.1:port; порт только что освободила остановленная копия — дать ОС до wait с. None — занят."""
    end = time.monotonic() + wait
    while True:
        try:
            return Server(("127.0.0.1", port), Handler)
        except OSError:
            if time.monotonic() >= end:
                return None
            time.sleep(0.2)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-open", action="store_true", help="не открывать браузер")
    ap.add_argument("--chromium", action="store_true",
                    help="открыть в Chrome/Edge, а не в браузере по умолчанию (USB через Web Serial есть только там)")
    ap.add_argument("--discover", action="store_true", help="только найти платы в сети и выйти")
    ap.add_argument("--keep-others", action="store_true",
                    help="не останавливать уже запущенные копии этого сервера (порт занят — просто открыть страницу)")
    ap.add_argument("--page", type=pathlib.Path, metavar="FILE",
                    help="раздавать страницу одним файлом (tools/build_web_single.py) вместо web/ и вшитой")
    args = ap.parse_args()
    global PAGE
    if args.page:
        if not args.page.is_file():
            sys.exit(f"[web] нет файла {args.page}")
        PAGE = args.page.resolve()
    if args.discover:
        devs = discover()
        print(f"[web] интерфейсы: {', '.join(local_ipv4()) or 'нет'}")
        for d in devs:
            print(f"  {d['ip']:<15} {d['firmware']}, {d['profile']} {d['width']}x{d['height']}" + (f"  ({d['name']})" if "name" in d else ""))
        if not devs:
            print("  плат не найдено (плата в той же сети? Wi-Fi задан? — блок «Wi-Fi платы» на странице, плата по USB)")
        return
    if not ASSETS and not (WEB_DIR / "index.html").is_file():
        sys.exit("[web] в файле нет вшитой страницы — запустите tools/embed_web.py")

    url = f"http://localhost:{args.port}/"
    stopped = [] if args.keep_others else stop_duplicates()
    for pid, cmd in stopped:
        print(f"[web] остановлен прежний сервер: PID {pid} ({cmd})")
    srv = bind_server(args.port, 5.0 if stopped else 0)
    if srv is None:
        # копий не нашли (или --keep-others) — порт держит другое приложение или сервер, запущенный иначе
        print(f"[web] порт {args.port} занят — сервер, видимо, уже работает; открываю {url}")
        if not args.no_open:
            open_page(url, args.chromium)
        return

    source = ("файл " + str(PAGE) if PAGE.is_file() else
              "папка " + str(WEB_DIR) if (WEB_DIR / "index.html").is_file() else "вшитая страница")
    print(f"[web] {url}  ({source})")
    print("[web] Не закрывайте это окно, пока идёт трансляция. Ctrl+C — выход.")
    if not args.no_open:
        open_page(url, args.chromium)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n[web] остановлено")
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
