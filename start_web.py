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
    ),
    "scenes.js": (
        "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"
        "2v5jdnLJMSXboxITS3EMbeMDY7gP3WVEeMFxrYZJdw0NbbinI3hgPJmEsLp0tIJBc9htiaW1v2cDIyfOYZ3kBhJ2h8d5nbhSVIBt"
        "NcjBPYYddYVAe0SXVwFDrXb6bfEkMDkJlA+wd9VRSH+B4dy6HSVij1n3SA2a/ADIACejIXLavLsW1Qr9jSB3stpvnYxuEzMdhpXU"
        "YbOJb0HwDi6gksRELLzkO/tdv/LDa+cvxBfBRYEF5XP01/8s3l84z7/Vgqp5/q0r5/9GjlfFYyZyqKdPN80dbklPy5TWaTnTEzDu"
        "xz3HtR05nj15XYaKYVoFeZlnsPqXyHkAw6hLeoCnm7P5/A57d95HhIjfsjo5AstIfc7MMPFxVpTDeAbOdWo7gThiW3r8GoxtzPDX"
        "oqpeEjcj+IP4vgJ50uOO5ZjzV966cu3daxdonU/+P3+1WJx+tTq9vLQ5v/XyydaCDejlhBgXhzSJiiLeDe8LNXosOUKeYN+cPPjA"
        "oBwHTfw58yTrTqy+Y49Mug7e6s/V0Svg2MacTy5oLAQip6D3OFuW79B1u9puNa7CZoJMX7djH5aGk8aJjRdWC9UQvrfjd1G1i7C0"
        "t0mdsN0sZLQjHhC2obdXO7VoUGgNv9/qEpPP3Q7dVN0NGPscs18DpZ48ejvkZC4Tu1R7j+2zUVDLjvo0LvaWeHv1uDqP4NBpiHnE"
        "NqmAYJU95wNnyMoVBwkwuCJuvTT0o/TEeQ/HAN60Tc3EmjYMe8lG9WunTEKLjnEYFs9SDfpC6CTuhvcril/32JH8GYeyxwe/CPh0"
        "yfoM4RqD5IVmMrkz1m32kXq/GHY3xMV0llc0F7ZuMtzUeuvcj95988L32b0F3n6ShQNfkFiK5G6m0uVLbyOpvVNw7l9p9nbdj790"
        "w+2zkGHmyFH1Elw5b1kLO/M+FK/me5LA4c88KXbuT/L9bZIWWOR+rtF3Erue4+b8klO+s+IgFx5Fq3DiqXMwWBKcV6IRpjvasnl7"
        "7ApxjkT4uFdXImJY0bDfKAzBdQGsIXMnSzY3k+Os2OltqRVva8H1VH6iN238lkzVIOks6jnVc05o5v+xe+hgtU4jzfG0jAlu1GzR"
        "ZuSJnpEJi9po8u5tbmkcNyTZ45K/vn7l7QJnnpKW2Mo2Fc98io1tU5tbyAd1Fg3ECd+2nD55SpfgOqL8OtvP2dTELj62XmBugN1r"
        "yy1vd0MBIS4zmqZaAD4+1v1rSsQ7sPYe6JM0x8W0TMGiaXupouWBgQKPnAouNVzgONZOBOWmXnRKoTrrDepm4G4LiyhvNRBpGr94"
        "AAqEWwyEWxYImI6pzrN3C2jQ9vvF4hIVOaNlZGEwv3PxwuUL1xe1aIknzT8Bwq7jPMLfIZmAs/woYkmUy+QalurwJtqwlfOS2xGS"
        "bDC0siiHRGdR2GJaL4VpvSNgWgF6r1yPPArGaW0mY6QKu5TNW95odEVqIutznJJIX/d7/R92R622pK5gOLCf91O1SDBBciI7c+aS"
        "5xz0OZu0m6xj2xLiSwKNHkbAvfFcdpaKmAsNavyFFG8Q4BtsgXjisRoSTFh49zgLdA9mEiYyu6uWO3zDmY7j3Wg19h1O0EITY2oV"
        "BA60wVy0jy2eT57RHCZN2B7NaVScxoDG6QlBobfOBbymOnG4rqTEg67CxEdDCdBi5SCHkznSkMPwPJlIWnQihB1LjCjMQKI4nBjN"
        "NnQoMh9nZOF7XraGyCCkGuTcXkwkR4MHf3BsJT5mpW4iicElE+EqHprqrTVB9nFoDbuMB9acoyg+z+DaE24OIkVJwNz3/zOSuOO1"
        "rAH10lr9hKuIqt++0AhPEtcqnpBIGMRZ+ardM8bbe5xvaJJU9YXmxX7GSQY1hJ+Fm6I8Lf5qn0Oin+GjLpyrITHi5lisAXlLME3g"
        "vWqefm5hfI+2Xz/jo1qYSS7SRA3fnsjYE+JL6qOWpyoembplwi6GTR8HIhnQsXJ4AjZg7R5sjjmw4SNFaus1f54LMokVCDmSVsHp"
        "wIgjflpd5cReV+qvw80wS88lx2k4vffZknw2jD/DVa7NSV8gk1PD7y3dlxhDRIyQwSfECKcDZ+gsA7itqaDgig9LCrF3JeGFHWwW"
        "mUqTp02FcsUHn5WM3Ynb82xPetkKdcDv3oo2ciIGSxIVf0HiSdx06ObLm1R3C3/oQwLG1s0FD4v3jM7vZBnRrGEfc6RNZmN8i40j"
        "cCcTl+X8a54J4wCawxVCjcMJXVXvIT9WLQX6CGaTaZmMw44blgnZj2EQOEs6Dh5WxhpU11JSlpQ5cpazqhC2+NEHeRgLWykxSxMG"
        "rY6yZeMGewJgCcRNJLSpGJDVxreF0MjOFhYbuBW6RB2Bqt3mnR3nHUdHWgOfG985XX96meCDSR0wTuKl2ezuqK8m4hgkFe0HRBTZ"
        "ouZhChhm3l66lZMNm0cwa5WFyPHsv9oKxpHC5bXFAVkU7BrzjvdMnlNnHG0RvPN3LAUDNaDRIR7u0MAYaS4I9uaAsR/DPm2eYfMK"
        "cy2qpfpGhdbIyYFkbi3ZVSIyojluWslpM1wm0mWbgMkoXHwzwuhd5iGTiHvsM6mbylcLCZ1IHt+Ns/8oPb8OuizEnOXUFFnO1O7o"
        "gwT5V3I/qVPae9rpO0y/416VfLOmuJlUAm2zXjtmj/xOj1QP0+hEp7nHIv5TGEizb96C6hkDDtfYNUE/+D7Zw8DAJnlEolfNEnLX"
        "k/RWNXKDr1eaaeNhURRs/FyweCZkhrNoEdmJlYs4MYxdDN0mCaxzk8PlZc9A1EjYc7npGC3FdOgQsDTiWX4aU147kjCDr5Ie69AD"
        "qrGILUk7jTmm2Vl8zf6qUJ0M3p3dlyHxDnJs22PbJ3y65oh51oBOCFCJD6NexFHG+ZjWiQGRcWZrglW4hDa+/v9IQrIYw9g2H7eC"
        "FN9VJBDb15XaezmznvbyK4SB1hDnk0ZEwb3hFqyZCDg8XjrxhJNM2SRvnR69lVAqqYJqJYjXytghtoKExs7ZRxhAj01gkBcpmCeO"
        "KxYyjjIl1gj7lN0xcUD4KqcxEhI6dgyoeq7i0TtbUEiJFG0MeqPmgIRo+OZdGAx6g9zUwd/KQTxfW9fBuOigrRjvtSOT8V6Wtc8n"
        "7OnR3MzQ+17eNE1tmev1ehXfWr7djCQ3/YEKZ46NcpnSdE92ijs6PKeHZ2mgDotqxYN6wcDj2Cw3wyPwoAzboQi1C1l2O4cf9JQP"
        "h0mWoC+cvt/1MqxLAJVvLtL1tM6hcl0/Q6obS7KyKWPfNcL07JaLzcBxmWsIDtMmQGtW8ffq74T+KCPSK7wG/+8FN/7p1xezs7yp"
        "NbCQmW4177prJENiPIeW/VQv9kIheKqnl84exw5XS0kj6vTGnOI7R/+ZnD3lg+We8IcSYImRN9sCXAjMDedvahXQqeTYZBJyHlsM"
        "2Ml6u2fDrySMS2nauS2eYl/F7KTU0nhMi69v0jaRD9KSvOxCsyHzshheXiK7sdih9xhXQDRzbsrV1a2Bw7GNhM4hTVJnyItIrZ7V"
        "vX4s4B+B/lqbkr0odSRS6FImdVewLTigEOOTVSBscawP5dMjwDTkLj80EpqOXm52MoNIST5ttTIh7J761+GdUD3POCqXIurn7B/D"
        "7lHYzqLoaQpFB2FfcqIrZ03CI5wJvcxjM9CT7cIDwuw4AZ3LPoi/iR7wxGJyLN6aQyGTcMEj3RkR9F5KB5UrepfAxbH1jeowwj1P"
        "+LZW2/1mtRaNWnXvjK26UhXcAPmfGN3SNOzk13Q2QDQwjciNhbMFE/X/7FlrdBRk70pUEHwyLWbO7+GBHfvnZK0PfqbL5zhwqROL"
        "hPW57x1XgBZphDTrGqfx++z+0V7j7OIcp8I3nE6r4bQ0Z3DuoTi4yWiEWD2NT7vZBVIM8PfygUmswJGsNN2ndUJjrHPFWQG846zB"
        "BXkeJ3AFf202J99FznqPcQRFG/hCIyreJc6VCtH3m5jBEK1HpOEdQ3rd3Oc8zEeYUkWa25U03gFBJ/qnX+NfmiciMO0E9dUBKHR/"
        "EN0Octd+8MY5ouycz1yDRt4ITYbyZxywzInPJdZ/sbXIcTxv5c+EUfJWZcPcc06IXl0Hjg8nJD9mb7jNOJvtVkGGdUacafUcLBng"
        "Vg8FdmPnvT9zID42CFXU3wBohLh6d0TI05B8PMhdzuPH3Ox94wgoqf0QQPLn3NZu3i7/YeNXoHwkGhUw+YV1jdBEm25fEuTsWZD7"
        "y8//k0Qi02yyXvd2FmFmBLNGazDaYOjmaDnzDDWz5zd50eH5MZ+PF+FMgCfu7gzCXc/pMZ+TYRaNWIebxc1AsmJLUuy1ClpvIgC3"
        "pBHww9H9sNUdzZTPDQYktNGACrXV5WVkf+ffG6MI2cvhx4EQ25yYKuM7dG8/lIfUl3HPevclvtaCWMyYeJhx5eWieefEb2qhI1TL"
        "jdY5z1wyeNV6EWQbt2ll+6yXErd2qMIJ0+WG95JWQe4AlkL9PHSEd5OMiWrIywV6fI2aoL8nToRxpRZf1z1Ocz9BneWDyH2m2i36"
        "ij5u4SOsYHWxtcTifI1+xK5TA3NPSwtYDmIShX80yKwJnurJtEJyDj4w5FDoyp567Lp+5NsIS5dxPWBHnW1ZvrNegHsmauVdEQJ5"
        "m8huD9Rh+55mreIlWlyS3IIKF77HXFzA39fkkhH9BBAce/sqmON0KQH20bp+ydG+gUP4HX/qGaGojqAZCQiKLgZXXPGIbU/o7zVc"
        "cpOOR+tujWO2yutngmI6l8Yq5JiBke4GjImDAvCP1hKf4esC8O8MD4sfN/RxI3ELlkR1apBfS/ZBQhQWlqiD/uqwmaONXaygWaB0"
        "JcCMNqhgtAEsrug39gYL440HTJu/wWTuFkowiEAMdPQ5Hu40z4KvY/F48bxRdDZhrbfO3+D6kV6TwNjsPsLn9A6NyGCt0In2+U0p"
        "lOE732zwNxvFUCbkfLPB32zQrpTpQWKxRhqNRmztBcYcpq5sFX9nyHYRQYf5Oh+Kw6lNtb5HNvwxaDoalvMP0fJ2JTDj49hY9xn7"
        "/m8r4c/r8fhTtpMwZ+fgsWqCC03OexMFIng9mD0NQ/sAIQAbq/UolxsSJWSwDnEJnNYnh6xntB6vc/Tv44LcHEYBQQGHgoTa3tlg"
        "MW6K1inEEYLsw7Um+IvXd8nde7WIZWuw8MT2a8nuA92yXyv9snXeg51c0PY9v9576X3a4RwQtLRDong03eHie0s0RxLBBsBGnnQH"
        "Ybhl+kOmi/HTe0veTj7GIycgyvev8UwK/BCaWW0GrXzwHl/45hcwQLYGFa+DE24Hxr1py4q1MeCIBlkGTZs67o5AKrz6uBSiDy8z"
        "gVktExLw3XygWqEwAHzUQpvO83smsqISAi7sJBO70VuO5jiwO7IixMjwwY0Kb2P7vFbxuCLvfGV6SgFs1WbF45FMFNyqtlUxoJto"
        "tL+PZV3acQNH2kVY8HNBLim/xvHCa62V6ajbaFXFq+rC9atvvnvh7fPvXjt3g15nylaDlRq9yiFtxg3eQXGETzlcNYLLaZFbBgXc"
        "3BwUcAuwbLMt9ox3kcfyaYrC7OkHoQl9pDx/M71RcobVEwhBQ2dFAGhxCbqcjSUAhESYzTpMzNE8IBW8EhTXl0+HwWuvIc7IT7Qc"
        "20zf1fndDL/TV+Wl4PXXgzgQGE58eydOsGUQb05nvuDWlhc8FuGeCn/9RcXFtEdylY+pIMva23xNbJfdk5/Ll3r3BafLf331wg+A"
        "DTd6g1vRIHO564Ne/9pKrXqUBT/frnb6USO97rNhaqmLZqHNElNbbD3trxeGq7Uqt5HLCSJshKm1znolS88V+Ar0cYMJbrBRD8p/"
        "ZEnsC1E/YofAvSTwca4BCxXBqkHzzkkcZYFnvBAkHt4INXyuH7AxVmLvC8dktsZqm8ltngX7Xp+1mFwDlgvq312Bo22cxlCgyiYa"
        "C9b01nGLfDCmKjPl+e/nxLci"
    ),
    "encoder.js": (
        "eNqFVNFuEkEUfW/Sf7jt05JsAU1MDASTtmqjidE0NT4YH7YwwOqyu+zOCqRdU0DbB0wbjX/hCzZgKdA26RfM/IJf4r0zWwu1xgTY"
        "4e6Zc869Z2czGXj64tHGihiLczEQI7mH12PRF2diJIYgjuGVF7xjQQ6w0gdxLtu4IAj9TkFcYKmDyzGii577ngV8y1tzvG0QP8VA"
        "fpEduPwuLohXtgkpjy4nQEssKRm5L3vm4kImAygguyA/Ip3WOBenaAG5Jwgd4HUEBiniqq+kxUR+FifaMpIP6T+Siym5QoERyuP9"
        "vvykEbKnmhuKqezKwxTMGiOtEeCqL06RYCj3ZA9+7X0DZfSEZoHMQzGWXbQ3kN20Nv0VyXF2OdixSyY0TKiaUDfBt5vMCXOwGgRW"
        "ay0ql1kAmxtrq3EemWRvbtNbn1XmkCbUwljzK0DoMOZjBlPZjrWnGZs0zX00dpYDFcYxFju0LwZ5QAC8d6IpFEMaPSex3mwXGxti"
        "BnoLDuwQR9aWRybQxMX4v/Eox8a/BmaqhK8tfbiHfvA5O0PFDmHHZAItjeTRjclf42Q3lSOSPhrr4aY5DYQjEAiLgAP1BKt0+yr3"
        "Cd37IXs42cUFh3EoWu57K4QCuJHjmFDkzWSdJ0TInHLac2ssDK0KwztW2HKLYOxAyeIWZge3JJ6EBTHEKSg8gJ3FBQC7DIYuLxUK"
        "ELklVrZdVkohRcj4ll1jXsQNQ21Qqr4X8mda1yAZJEuIU3kIGI8CNw8xUeOhCznwLNrzWVD2gprlFlna9RpGKn+lvZQ0urubtJxu"
        "2CVeVW4aM9UqsytVrsrVlLYOM0NiDXheLofFgDF3XVUN6l7rQDK+hKrC+LrnctbkxvLd0rKJrTZsx9lkVulxwOoRc7nTygEPIobN"
        "KQbdD2+m/Yg/qWHrD3HMBqnO/3tpu/z+umPVfFZSh8bQo0/pMPCSxY/m1OPZphcS5tew7KvQ03NvKxwyb/ksB8s2SWXoRKLnemQ5"
        "NkebdcjAnWz2yqlmJdAfVpJIW9dHOJn+rWnqE0+HPPd3aLBCacYmvCbQG6KJ8fsbtt6coA=="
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


class Unavailable(Exception):
    """Источник сейчас недоступен: reason — коротко, hint — что сделать."""

    def __init__(self, reason, hint=""):
        super().__init__(reason)
        self.reason, self.hint = reason, hint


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

    def set_status(self, source, available, reason="", hint=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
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
             "ru.keepcoder.telegram": "Telegram", "com.hnc.discord": "Discord", "net.whatsapp.whatsapp": "WhatsApp"}


def mac_app_name(ident):
    """Идентификатор пакета -> имя: известные по таблице, остальные — последняя часть («com.foo.Bar» -> «Bar»)."""
    ident = ident or ""
    return MAC_NAMES.get(ident.lower()) or ident.split(".")[-1] or ident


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
    return {"id": f"m{rec_id}", "appId": ident, "app": mac_app_name(ident), "title": title or sub,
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


MAC_NOTE_SQL = ("SELECT r.rec_id, a.identifier, r.data, r.delivered_date FROM record r "
                "LEFT JOIN app a ON a.app_id = r.app_id WHERE r.rec_id > ? ORDER BY r.rec_id")


def mac_notify_loop(state):
    import sqlite3
    path, denied = mac_pick_db(mac_db_candidates())
    if not path:
        raise Unavailable(FDA_REASON, FDA_HINT) if denied else Unavailable("база уведомлений не найдена")
    try:
        db = sqlite3.connect("file:" + urllib.parse.quote(str(path)) + "?mode=ro", uri=True, timeout=2)
        db.execute("SELECT 1 FROM record LIMIT 1")
    except (sqlite3.OperationalError, PermissionError) as e:
        if isinstance(e, PermissionError) or "unable to open" in str(e) or "not authorized" in str(e):
            raise Unavailable(FDA_REASON, FDA_HINT)
        raise
    HUB.set_status("notify", True)
    try:
        while True:
            first = "rec" not in state
            rows = db.execute(MAC_NOTE_SQL, (state.get("rec", 0),)).fetchall()
            state["rec"] = rows[-1][0] if rows else state.get("rec", 0)
            for row in rows[-SNAPSHOT_N:] if first else rows:
                note = mac_record(*row)
                if note:
                    if first:
                        note["initial"] = True
                    HUB.add_note(note)
            time.sleep(2)
    finally:
        db.close()


# Только Spotify и Music и только когда уже запущены (pgrep): сам скрипт приложение запускать не должен
MAC_PLAYERS = {
    "Spotify": ['tell application "Spotify"', 'if player state is stopped then return ""', "set t to current track",
                "set us to character id 31",
                "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
                " & (player position as text) & us & ((duration of t) as text) & us & (artwork url of t)", "end tell"],
    "Music": ['tell application "Music"', 'if player state is stopped then return ""', "set t to current track",
              "set us to character id 31",
              "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
              ' & (player position as text) & us & ((duration of t) as text) & us & ""', "end tell"],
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
        for app, lines in MAC_PLAYERS.items():
            if not mac_running(app):
                continue
            r = subprocess.run(["osascript"] + [a for ln in lines for a in ("-e", ln)], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=8)
            if r.returncode != 0:
                if b"-1743" in r.stderr:  # пользователь отказал в «Автоматизации» (или ещё не отвечал)
                    raise Unavailable("нет разрешения «Автоматизация» для Spotify/Music",
                                      "Системные настройки → Конфиденциальность и безопасность → Автоматизация: "
                                      "разрешить терминалу управлять Spotify/Music")
                continue
            info = parse_mac_media(app, r.stdout.decode("utf-8", "replace"))
            if info and (best is None or (info["playing"] and not best["playing"])):
                best = info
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
            HUB.set_status(source, False, e.reason, e.hint)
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
        if url.path in ("/api/events", "/api/cover"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            if url.path == "/api/events":
                return self._events()
            data = HUB.get_cover((urllib.parse.parse_qs(url.query).get("id") or [""])[0])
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
