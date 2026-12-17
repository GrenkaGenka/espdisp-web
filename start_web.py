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
По заказу страницы (/api/events?want=...) там же лента сенсоров ПК.

Скрипты и хуки с этого компьютера: POST /api/notify — своё уведомление («команда завершилась», CI);
только loopback и только Content-Type: application/json (примеры — в README.md).
"""

import argparse
import base64
import collections
import hashlib
import http.server
import importlib
import inspect
import itertools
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
        "8vlg9C78hbng+O/qaL377rH/F7sCEt4="
    ),
    "espd.js": (
        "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"
        "ZtJHfvHiv/fmpS6tzpruhcwtRsb4/wDs/M1u"
    ),
    "scenes.js": (
        "eNrcvXt3XNdxJ/q/PsURLGX6iI1mvwE0RHGJkixpLIq6ojyKgyDW6QeAFhvdze4GAZhBlkhafiwp1sjOGmclcRxn5ubetfLHQBQh"
        "QXyAaylfAPgK/iS3flW1X6dPg6T8mlwlBvvss89+79pVtX9VdfZsdPybkx8dHxw/OPmoEZ3cOLl58sHx/vGD40NK3acEeriPHx9Q"
        "yo2TW8cHJzej47vH+ycfnNw8PqSMd09uRbmTH1PKjZOPouPD6PjOyQeFGL9OfnJ87+RTfPCAijh+eHyPct2k/PTpEb36mAo6oozH"
        "X1IdB6j0+DZ9c0iV3Dj5JKI8n/EnN1BV4amz1Ni/54cjqg+571Jl9B5VUEuP9N0n/O4gj7S7aGNEhX9ONfmdKETH/0rJ6NtvP/g7"
        "ruvkp/gsoo7fRg40+TYVcXDyoS2Jst3Ooyf7PEz3kY9G4iOXQYt7iOpunHzIVRxEw2SUbI4b3AW8oowHx19ljTcnHNEjdemH1JkP"
        "ju/TgKFg++7g+C61/n/a56+437d5KHWUqc9oRnvQGp8dtzr9zriw2ZYR/Cf64g6NAQ1/RON7cPxl9PKli43UDN9GQQeUdoARpupp"
        "fVCDyy/PY87o6SaagYoxzNyH29wpHno05O1XL9TqNRkNav3xnQiDTXlvYJp58A5p4dzkyb5JQ4ic253m2UlnPLGtxkNh8/1xHm03"
        "g4zx5gWH6Uh/d6XbH8+3eoPWFftxLD3/H7y+PkLzXJ8OohxG+PhL+k3LmnpzC9NPOY6ohfekRyef0Hp+yCP0IQ/fJ7riUjMoDZNh"
        "+zK6jC4U1jqd9rKsL+T7jOb0Jmoyy/vo+Av0ivfLD6mFNC8oMrMdNAPoLdVxKIOG5fpDyolt+CN6T7vkqdagP55El19883J0Lvov"
        "493xpLM5v9XNR3OXO+uDTvTd1+fy0XwyHPY68/I2H40TGrRxZ9Rd+y/LWsDFS29eQgFb3fnNQX8wHiatTj56id4NesmYSnspGbeS"
        "djeJLtLrOSQMtkbdzih6s7NNj/YjKpGH/19PPqWeyDrC0tY1im0rG+t4vyGUghJkB947+Yg2H5GHfRoBrBoQHkq4TQ93hKh8yetA"
        "smNUc1//+/GnNCK01mjP7399Tyq5Q2URRbl38jMa9ENevRjTr2RptLubdtviKyJCB3Z9nPwtZ2UKxQuVaRxvTZ27fNRKRm1Xwh1v"
        "WnOWWIJoIWWt1x3mI95G92hRfBT1uzvdTpyP2kl/nYaPi8EG+YKHBQv0S97/P6anu/lIKQ86S339uWRES7++pwv956BaPh3jRaNk"
        "U/p0i1uPLWt3aq6zk7Qm9CtuCBU50v12EM7AIVMvDAEINy127AYh2IchpUdFppojNGDflPfF8UHhqc7OcDCaRLLc3nntlYuvYMVe"
        "fyqiEVnfmDSi61E/2ew0ornjX6HtJx/Tsmqu0/O3ivwfPa7x4xr/h0W3Nem0kZLUkk6zRik0tXgul8rF8tKczBQSSoulxXKJEpIW"
        "bdOJlJJ0uFBJKiOtmrQqXLJMjmSrtCooam2A73ij7eWp1clmEzlcq/8300nM/ikt1zq9ltfbnGJavlRq8bPX8qLXTCmlXVlohi1f"
        "W6svSTl+y7XuVMsnndGm3/B/ZRp2Xw6043uzGl9ZokqafuPLpaVOtewaX1wsV0t+44vF0mJxMWh8s7a21uqEja+UWs2pYa+WuGhp"
        "PJMnbjytn8koGQfr5R/kjMJWAaF8/HWDZ3/0K6VKtVLyOsALKb1u9BuvA8Wilux3oJg9+sNkGK4bj37ZlnfW6P8WbMtLRfyf3/J6"
        "s16rV1zL2/V2pVX3Wt5ZaPvjzEPfrizyrvBaXi7V2kktaHmrg2mbavmeEPZ5+5/yEELLlRNwb83J9FaZdnmuH0fnXoguT0bd/jo9"
        "FIZJ+/IkGU1yZTpJinOxOYY26FBB/tfy0Ua5yh/l6Ed0PnotalBydCYqleLo2ahUxk/7HZqK71r5aLiTjyYbeWISQFYosVYsUl+S"
        "Tfo52SggJ5d7PWoV9LP3nrkuufeiZ65fTCjXZrKTq+cj/j0abPXbueFOHO8NdygDFbX33nK0Z+puJ5PO21uovc0FtwuTwRuDVtLr"
        "vExvtM9zo635t79Lg3qdGta50k52aah7g/46Dz0e+lubdCK35CydbJjX0R518qm1rX5r0h30o9F6M7fR2YnRfK69TxUTvznuvN6f"
        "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"
        "1DT11KXnn/5rNDX1DVP9jDZQ79V6tTl+bNXN8yV+nFmuN1Pi1X6jO9to1lalM6tN0zN+7PXa3Xpdm51dbnSjZoNWX3jp0isXLkmz"
        "tW6tUZOX0nqtVWvKx+XarO3Mcm2lNsuPjV7aqHVtv+Z0Dtrtek07M9Otz6b1Sc1efOk7F59/RZptdt1g2r1GI5Vm59rNVjqx28++"
        "8NSz2uuZbtrVTq3MNme1+dXVuW69Xfj6Aib7wqW/pl4YH15/hh8vPf/id9yH159ZlOrrS+lMbUVmomVmqMWPS3Mz7UZXB9o0wlSm"
        "JdBsIrzdUTIF8r5Td9lTQSQJX3rPJs78sUNvl9AVIasKuCiRVgcedUL8781t9q/c6PcU1+S23HnPPHv5+e+8WL26Ijg7v2Ew/ZHk"
        "A1dYNaGoAGA9cvhnjC1D3zrqBR2QVXOmDhI1EdxiFOWhi+SycAb0wWKU1/wJCEkadxlkInIVH7DPz798uWORABxrLL6T92VqKtZf"
        "+Ra5ZoSP/bSi7oqgFhzPJ6z+PR8PVk1eebETdDRp/OntXzaFFt3X8NC7NtuZ0hzXnvh/HtmhOrh59ZGUzKZhMm9GYcQw/wiXD8KJ"
        "nbMSr8WQOyn0y+Qm6YTY/Vi7Dw1fIZiGZu2QXSnDKriErvDRVMCmO5ow4IdVC5N58fXnvvssfKcZ4SZwwV2k06nXVtpM4LKEb7Pd"
        "xrL5Bv7RCkofgiCbPsDN9ExC3+f7jlfgDf4IPIiCKg0lbK3M2ioNqVjyVcqU4abgv5Nr7MKtJKhyqcYTuaQNdNO6VgmL2wfYIYKL"
        "aWqUe8JMy8eWxzD1Ga557KrDIOdcdfV6dzbuoVghMV7iYmLL0SH3kX0bq/7P2Y3dOe2hqMKX90hTXQFCmTvFEgjvPkwwVJcJQpIJ"
        "B2niNRzqY9knCs2KjXhUcTQkkRsSou77aOKIe/VeDuxv82J3r789LnmcZLAsryZPJs9pYoMowpAJlwLm4FWayRpIJ7Scyef6HH9q"
        "zrTiAMDrybUNBHUwfZvP+9JJ2k1gdO52kpk6rNmjK518bTOzpjprCl7q96/Q/R6aWyojACI+B8mw2YAibAZpRPRJixoPJHZp4wnc"
        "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"
        "6KYW/V+dDxmxcYUw4Ybt9foMisflmZLX83KpxFNDEVSoVokt3fZYbK0wwSkvbWB56GwiPPgRl/6AuUCEjhGg/RrtZ3+2tLo0sxye"
        "gGNoKey/0JQr8xD3OFAVI7RpathiKzMge/nm5SYOCd7CTIgfbHtQUKqNwLgcTTRV61KvaVSCt2wxVDPQJs+oNsmX4hX+rfWKjRWV"
        "T7NjXhsrF/JSMy69dyT9GCw/dErFTwpCE1EKj0gOKNDj0NiEDBjOVCbBa78uORI+JWcjBMHZ09wt6ka1jxFwKflPyTcmpjJkiv2W"
        "pAmH338ZHiIP42Bc5kIVoXoO3W97sM68EE2RqOG1EsWxvUTRXNIAyiAZ/Fx9thIPhiTCyl4PZ0d4/gZ7hn/PTPrWcBDcrIyGyTsZ"
        "G0FCpnK5vDks5o7bOGJ5ZCwNTLb3JV/8n8ZZYdGRNO1HjoplITx9DH52cgoe01D9jXog1npdoXH/WsMdPwLjOn8BHkadHECuPxGm"
        "UaVtbw1G+/zxS8YLP2YgJvwkgYvCvDrHnTCZl/e3ygn8OOb/c/S/Des5qDWc56AxyXGwLg0c977/7MJ7kUtGsgEfJn/4679NyIYA"
        "JMKZkBF+etZWYNa9vzaeG7nbWVsfTXLJ/GMwbnzBvC2/Ppt1jdRmKy/uoPlbokh+ldeZ9lWV0/XlH0nyzpOTj6cm2J2YqjThohID"
        "QHiliclb2yOhJj80YgrQXRfcrY+AvZpM8T+ENV6Kz+nirdAFlMe8f8jwxU8Z5PiNSzX9XFb11fYu3X8uE5PlMUaubFlfDrGMX5wy"
        "YnqCyQCmrJfivgRGRtEhUtR6u7Wz/7xbSSUcvgmM7KOeUrtPfvAJUfw0IwZduZXXkf1ua7n9nMwTMcXEk5BHNJ2DYrfXE+klLOtH"
        "nFP3ZR1LHMGhDfh/JHg8aZl6923Tnv2SmKmPIOE8factxEzikCUarxyz0Cc17He5RNZIUafyWVJzSiyeS6Bqmatb24PeoGUrDHEb"
        "oPTpc5IUHbx5pbW7pTL9kDProSPTeExMvelVudPuDieKAvNhSwJVh5fvkZ1HZo/r29sd9J3d93NeAc2qStDjeKpudvb4XAhDs466"
        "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"
    ),
    "encoder.js": (
        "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"
        "LxO+TPgy4cuEL9dc22XiVIhTIU6FOBXiVIhTIU6FbVQIXyV8lfBVwlcJXyV8lfBVwlcJX6Pka8SqFV3bNWLWiFkjZo2YNWLWiNkg"
        "ZoOYDbbXIFaDWA1iNYjVIFaDWE21FWI1idUkVjPWd5OYTWI2idkkZouYLWK2iNkiZovttYjVIlaLWC1itdUGidUmVptYbWK1idWu"
        "urbbxGwTM6TdhsQPiR8SPyR+SPyQ+CFbDYkbErejNk/cDnE7xO0Qt0PcDnE7cdsd4ncaMvTTvsQ6sTm+JHCeQ/1SZdqXKAAMZZ4v"
        "Uc9xwqNYL1JMfEnai1j/ESQepZTyH+pLrP8oJB6loCM87/qpnkM9jHqOtF9JexH1B+pj1GeoR1Ffoj4m7UXU08T+I/E3sV2rTtVz"
        "qI5e6l2+2a/8PR7F+RLi/IM9ivMlxPmOHiX4jn7F+RLnW/6RfsX5Eudb/pF+xfkS51tm/cp38yj/D18S7nBqqi7lrXcvXbp+7cLF"
        "K2+8w+RIE7SMzZcyNn3JONezZydnOtuKp0b7SaKJHbgHki6fPm0XPJDVTiXOmLhp7rzs1w3m2Ctbkl71wr58O9KzmbLZyprTZ051"
        "NvutqDvom+Zmt9deFtyRpxmd5mdmz6dz1M6Bdmp2nS9rah+Uyj7bOznzRtWS4PdCwZZqcS038YWyzmBoPFT0pCS/JF9n5bssDwsL"
        "2moKpkss+TpL7lZ6ZtHkV6WAsLbXwvDKzdVVAW0tLCypBFi2sMDS3pLZI9mWOYu2wAUKhmG0OexbMtoT0euejRJvUZHt1pV6Wkqq"
        "WOl3u7U8WyGalYrGDMYFh9GYwVBb8NEm5hRYjdIVVrc7gz0znQfohpqutOpSE6YW7VZ0NeyI8i95m6I3HwLwNv0Xhy1vyz9TNC8O"
        "zV//8te/mI63kzG7KB+MPC/YWcj7m/9750y+HBftStGWFnFro+XlQC1/5uuP/hDI7OpPuhCV3oSR6YvO1rmYe+HCD0VhdgbzXkc4"
        "6/SibKtuSgb7SezLF5b5x7rIVnXLtDIJm95GLRexmHxglyDcdu7U2qCdhDkx2cUK4WJlc/XFIb63VrGoYVf1uGanAkztVYrEr7+z"
        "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"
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
# Ленты FEEDS (сенсоры) клиент заказывает сам: /api/events?want=sensors. Их потоки
# работают, только пока ленту кто-то слушает; status по ним и сами данные получают только заказавшие.

SOURCES = ("media", "notify")
# лента -> имя события SSE
FEEDS = {"sensors": "sensors"}
NOTIFY_SEQ = itertools.count(1)  # номер в id уведомлений POST /api/notify (вместе с временем — уникален и после перезапуска)
LOCAL_APP = "espdisp.notify"  # appId уведомлений из POST /api/notify (скрипты, CI): в белом списке страницы — одной строкой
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
        self.clients = {}  # очередь клиента -> ленты FEEDS, которые он заказал (?want=)
        # starting: коллектор ещё не ответил — страница ждёт, а не пугает «недоступно»
        starting = lambda s: {"source": s, "available": False, "reason": "запуск…", "hint": "", "starting": True}
        self.status = {s: starting(s) for s in SOURCES}
        self.feed_status = {f: starting(f) for f in FEEDS}
        self.feeds = dict.fromkeys(FEEDS)  # последнее значение ленты; None — ещё нет
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу
        # «что-то поменялось» для потоков лент: подключился/ушёл клиент
        self.gen, self.cond = 0, threading.Condition()

    def _put(self, name, data, feed=None):  # замок взят; feed — только тем, кто заказал эту ленту
        for q, wants in list(self.clients.items()):
            if feed and feed not in wants:
                continue
            try:
                q.put_nowait((name, data))
            except queue.Full:  # клиент не читает: отключаем, EventSource переподключится и получит свежий снимок
                self.clients.pop(q, None)
                while not q.empty():
                    try:
                        q.get_nowait()
                    except queue.Empty:
                        break
                q.put_nowait(None)

    def subscribe(self, wants=()):
        """(очередь, события для начала): снимок и подписка — под одним замком, ничего не потеряется и не задвоится.
        wants — ленты FEEDS: по каждой ещё status и последнее значение."""
        q = queue.Queue(maxsize=256)
        wants = frozenset(f for f in wants if f in FEEDS)
        with self.lock:
            init = [("status", dict(s)) for s in self.status.values()]
            init.append(("media", dict(self.media)))
            init.append(("notify-snapshot", [dict(n, initial=True) for n in list(self.notes)[-SNAPSHOT_N:]]))
            for f in FEEDS:
                if f in wants:
                    init.append(("status", dict(self.feed_status[f])))
                    if self.feeds[f] is not None:
                        init.append((FEEDS[f], self.feeds[f]))
            self.clients[q] = wants
        self.changed()
        return q, init

    def unsubscribe(self, q):
        with self.lock:
            self.clients.pop(q, None)
        self.changed()

    def wants(self, feed):
        """Слушает ли ленту feed хоть один клиент."""
        with self.lock:
            return any(feed in w for w in self.clients.values())

    def changed(self):
        with self.cond:
            self.gen += 1
            self.cond.notify_all()

    def wait_change(self, gen, timeout):
        """Ждать до timeout с (None — без срока), пока не случится changed() после поколения gen. Возвращает текущее."""
        with self.cond:
            self.cond.wait_for(lambda: self.gen != gen, timeout)
            return self.gen

    def set_status(self, source, available, reason="", hint="", fix=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
        if fix:
            st["fix"] = fix
        feed = source if source in self.feed_status else None
        table = self.feed_status if feed else self.status
        with self.lock:
            if table[source] == st:
                return
            table[source] = st
            self._put("status", dict(st), feed)
            if source == "media" and not available and self.media["available"]:
                self.media = blank_media(False)
                self._put("media", dict(self.media))

    def push_feed(self, feed, data):
        """Новое значение ленты: тем, кто её заказал; то же самое повторно не шлётся."""
        with self.lock:
            if self.feeds[feed] == data:
                return
            self.feeds[feed] = data
            self._put(FEEDS[feed], data, feed)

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
        if app_id == LOCAL_APP:  # уведомления скриптов: такого приложения в системе нет, спрашивать незачем
            return None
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


# --- ленты по заказу: сенсоры, погода, календарь, состояние ---


def feed_worker(feed, tick, wake=True):
    """Поток ленты feed. tick(state) — один шаг, возвращает паузу до следующего (с). Работает, только пока ленту кто-то
    слушает. wake — будить раньше срока, когда подключился клиент."""
    state = {}
    gen = HUB.gen
    while True:
        if not HUB.wants(feed):
            state.pop("prev", None)  # сенсоры: старые счётчики после простоя не годятся
            gen = HUB.wait_change(gen, None)
            continue
        try:
            delay = tick(state)
        except Unavailable as e:
            HUB.set_status(feed, False, e.reason, e.hint, e.fix)
            delay = 60
        except Exception as e:  # текст исключения может содержать данные — в статус только тип
            HUB.set_status(feed, False, "сбой: " + type(e).__name__)
            delay = 30
        if wake:
            gen = HUB.wait_change(gen, delay)
        else:
            time.sleep(delay)


# Сенсоры: снимок счётчиков раз в SENSORS_EVERY с; проценты и скорость сети — по разнице двух снимков.
# Снимок: {"t": time.monotonic(), "cpu": (простой, всего), "ram": %, "net": {интерфейс: (принято, отправлено)},
# необязательные "gpu", "cpuTemp", "gpuTemp"}. Что на этой ОС не достать — в снимке нет, и в ленте тоже.
SENSORS_EVERY = 1.5


def cpu_pct(prev, cur):
    """Загрузка процессора (%) между снимками (простой, всего); None — счётчики не сдвинулись."""
    total = cur[1] - prev[1]
    if total <= 0:
        return None
    return round(min(100.0, max(0.0, 100.0 * (1 - (cur[0] - prev[0]) / total))), 1)


def net_delta(prev, cur, wrap=None):
    """Байты (принято, отправлено) между снимками {интерфейс: (rx, tx)}. Счётчик уменьшился: wrap — разрядность
    переполнилась (macOS отдаёт 32 бита), без wrap — интерфейс пересоздан, его разницу не считаем."""
    rx = tx = 0
    for k, (r1, t1) in cur.items():
        if k not in prev:
            continue
        r0, t0 = prev[k]
        dr, dt = r1 - r0, t1 - t0
        rx += dr % wrap if wrap else max(0, dr)
        tx += dt % wrap if wrap else max(0, dt)
    return rx, tx


def sensors_reading(prev, cur, wrap=None, now=None):
    """Два снимка -> событие sensors: {cpu, ram, gpu?, cpuTemp?, gpuTemp?, netDown, netUp, time}; МБ/с — по 10^6 байт."""
    out = {}
    cpu = cpu_pct(prev["cpu"], cur["cpu"]) if "cpu" in cur and "cpu" in prev else None
    if cpu is not None:
        out["cpu"] = cpu
    for k in ("ram", "gpu", "cpuTemp", "gpuTemp"):
        if cur.get(k) is not None:
            out[k] = round(float(cur[k]), 1)
    dt = cur["t"] - prev["t"]
    if dt > 0 and "net" in cur and "net" in prev:
        rx, tx = net_delta(prev["net"], cur["net"], wrap)
        out["netDown"], out["netUp"] = round(rx / dt / 1e6, 3), round(tx / dt / 1e6, 3)
    out["time"] = now or now_ms()
    return out


# macOS: host_statistics (процессор, память), sysctl NET_RT_IFLIST2 (сеть), ioreg (загрузка GPU). Температуры без
# закрытых API (SMC/IOHID) не достать — их нет.
VM64 = struct.Struct("<4I9Q2I4Q4IQ")  # vm_statistics64 из <mach/vm_statistics.h>
IFM2_DATA = 32  # смещение if_data64 в if_msghdr2 (<net/if.h>)
RTM_IFINFO2, IFT_ETHER, IFT_CELLULAR, IFF_UP, IFF_LOOPBACK = 0x12, 0x06, 0xFF, 0x1, 0x8


def mac_ram_pct(raw, page, total):
    """«Использовано памяти» как в Мониторе системы: память приложений (internal − purgeable) + неснимаемая + сжатая."""
    v = VM64.unpack_from(raw)
    wire, purgeable, compressor, internal = v[3], v[13], v[19], v[22]
    return round(min(100.0, 100.0 * (internal - purgeable + wire + compressor) * page / total), 1) if total else None


def parse_iflist2(buf):
    """Ответ sysctl NET_RT_IFLIST2 -> {номер интерфейса: (принято, отправлено)}. Только поднятые Ethernet/Wi-Fi и сотовые:
    туннели VPN (utun) и мосты дублировали бы тот же трафик, петля — не сеть. macOS отдаёт байты обрезанными до 32 бит."""
    out, off = {}, 0
    while off + 4 <= len(buf):
        ln, _ver, typ = struct.unpack_from("<HBB", buf, off)
        if ln < 4:
            break
        if typ == RTM_IFINFO2 and off + IFM2_DATA + 112 <= len(buf):
            flags, = struct.unpack_from("<i", buf, off + 8)
            index, = struct.unpack_from("<H", buf, off + 12)
            ift = buf[off + IFM2_DATA]
            if flags & IFF_UP and not flags & IFF_LOOPBACK and ift in (IFT_ETHER, IFT_CELLULAR):
                out[index] = struct.unpack_from("<QQ", buf, off + IFM2_DATA + 64)  # ifi_ibytes, ifi_obytes
        off += ln
    return out


def parse_ioreg_gpu(text):
    """Вывод `ioreg -r -d 1 -c IOAccelerator` -> загрузка GPU (%) или None (наибольшая, если ускорителей несколько)."""
    vals = [int(x) for x in re.findall(r'"Device Utilization %"\s*=\s*(\d+)', text)]
    return min(100, max(vals)) if vals else None


class MacSensors:
    wrap = 1 << 32

    def __init__(self):
        import ctypes
        self.c = ctypes
        lib = self.lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        lib.mach_host_self.restype = ctypes.c_uint
        self.host = lib.mach_host_self()  # один раз: каждый вызов — новая ссылка на порт
        self.page, self.total = self.sysctl_u64("hw.pagesize"), self.sysctl_u64("hw.memsize")
        self.n, self.gpu = 0, None

    def sysctl_u64(self, name):
        c = self.c
        v, size = c.c_uint64(), c.c_size_t(8)
        if self.lib.sysctlbyname(name.encode(), c.byref(v), c.byref(size), None, 0) != 0:
            raise Unavailable("сенсоры: sysctl не ответил")
        return v.value

    def read(self):
        c, lib = self.c, self.lib
        s = {"t": time.monotonic()}
        ticks, n = (c.c_uint * 4)(), c.c_uint(4)
        if lib.host_statistics(self.host, 3, ticks, c.byref(n)) == 0:  # HOST_CPU_LOAD_INFO: user, system, idle, nice
            s["cpu"] = (ticks[2], sum(ticks))
        vm, n = c.create_string_buffer(VM64.size), c.c_uint(VM64.size // 4)
        if lib.host_statistics64(self.host, 4, vm, c.byref(n)) == 0:  # HOST_VM_INFO64
            s["ram"] = mac_ram_pct(vm.raw, self.page, self.total)
        mib, size = (c.c_int * 6)(4, 17, 0, 0, 6, 0), c.c_size_t()  # CTL_NET, PF_ROUTE, 0, 0, NET_RT_IFLIST2, 0
        if lib.sysctl(mib, 6, None, c.byref(size), None, 0) == 0:
            size.value += 4096  # интерфейс мог появиться между вызовами
            buf = c.create_string_buffer(size.value)
            if lib.sysctl(mib, 6, buf, c.byref(size), None, 0) == 0:
                s["net"] = parse_iflist2(buf.raw[:size.value])
        if self.n % 2 == 0:  # ioreg — отдельный процесс (~25 мс): через раз
            try:
                r = subprocess.run(["ioreg", "-r", "-d", "1", "-w", "0", "-c", "IOAccelerator"], stdout=subprocess.PIPE,
                                   stderr=subprocess.DEVNULL, timeout=5)
                self.gpu = parse_ioreg_gpu(r.stdout.decode("utf-8", "replace"))
            except (OSError, subprocess.SubprocessError):
                self.gpu = None
        self.n += 1
        s["gpu"] = self.gpu
        return s


# Windows: GetSystemTimes, GlobalMemoryStatusEx, GetIfTable2 (ctypes). Температуры (WMI — только от администратора)
# и загрузки GPU нет.
IF_ROW2 = 1352  # sizeof(MIB_IF_ROW2); таблица MIB_IF_TABLE2: ULONG NumEntries, выравнивание, строки с 8-го байта


def parse_if_table2(raw):
    """Байты MIB_IF_TABLE2 -> {LUID: (InOctets, OutOctets)}: только поднятые аппаратные интерфейсы, без фильтров
    (у Windows на одну карту бывает несколько «фильтров» с теми же счётчиками) и без петли."""
    n, = struct.unpack_from("<I", raw, 0)
    out = {}
    for i in range(n):
        o = 8 + i * IF_ROW2
        if o + IF_ROW2 > len(raw):
            break
        luid, = struct.unpack_from("<Q", raw, o)
        typ, = struct.unpack_from("<I", raw, o + 1128)
        flags, oper = raw[o + 1152], struct.unpack_from("<I", raw, o + 1156)[0]
        if flags & 1 and not flags & 2 and typ != 24 and oper == 1:  # HardwareInterface, не FilterInterface, не петля, Up
            out[luid] = (struct.unpack_from("<Q", raw, o + 1208)[0], struct.unpack_from("<Q", raw, o + 1280)[0])
    return out


class WinSensors:
    wrap = None

    def __init__(self):
        import ctypes
        self.c = ctypes
        self.k32, self.ip = ctypes.WinDLL("kernel32"), ctypes.WinDLL("iphlpapi")
        self.ip.GetIfTable2.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
        self.ip.FreeMibTable.argtypes = [ctypes.c_void_p]

        class MemStatus(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_uint32), ("dwMemoryLoad", ctypes.c_uint32)] + \
                       [(k, ctypes.c_uint64) for k in ("total", "avail", "pageTotal", "pageAvail", "virtTotal", "virtAvail", "extAvail")]
        self.MemStatus = MemStatus

    def read(self):
        c = self.c
        s = {"t": time.monotonic()}
        idle, kern, user = c.c_uint64(), c.c_uint64(), c.c_uint64()  # FILETIME: 100 нс; kernel включает простой
        if self.k32.GetSystemTimes(c.byref(idle), c.byref(kern), c.byref(user)):
            s["cpu"] = (idle.value, kern.value + user.value)
        m = self.MemStatus()
        m.dwLength = c.sizeof(m)
        if self.k32.GlobalMemoryStatusEx(c.byref(m)) and m.total:
            s["ram"] = round(100.0 * (m.total - m.avail) / m.total, 1)
        p = c.c_void_p()
        if self.ip.GetIfTable2(c.byref(p)) == 0 and p.value:
            try:
                n = c.c_uint32.from_address(p.value).value
                s["net"] = parse_if_table2(c.string_at(p.value, 8 + n * IF_ROW2))
            finally:
                self.ip.FreeMibTable(p)
        return s


# Linux: /proc и /sys.


def parse_proc_stat(text):
    """Первая строка /proc/stat -> (простой, всего): простой — idle + iowait; guest уже входит в user."""
    for line in text.splitlines():
        if line.startswith("cpu "):
            v = [int(x) for x in line.split()[1:9]]
            v += [0] * (8 - len(v))
            return v[3] + v[4], sum(v)
    return None


def parse_meminfo(text):
    """/proc/meminfo -> занято памяти (%): всё, кроме MemAvailable."""
    kv = {}
    for line in text.splitlines():
        k, _, v = line.partition(":")
        if v.split():
            kv[k] = int(v.split()[0])
    total, avail = kv.get("MemTotal"), kv.get("MemAvailable", kv.get("MemFree"))
    return round(100.0 * (total - avail) / total, 1) if total and avail is not None else None


LINUX_VIRTUAL = ("lo", "veth", "docker", "br-", "virbr", "tun", "tap", "wg")


def parse_net_dev(text):
    """/proc/net/dev -> {интерфейс: (принято, отправлено)} без петли и виртуальных (контейнеры, мосты, VPN)."""
    out = {}
    for line in text.splitlines()[2:]:
        name, _, rest = line.partition(":")
        name, f = name.strip(), rest.split()
        if len(f) >= 9 and not name.startswith(LINUX_VIRTUAL):
            out[name] = (int(f[0]), int(f[8]))
    return out


class LinuxSensors:
    wrap = None

    @staticmethod
    def _read(path):
        try:
            with open(path) as f:
                return f.read()
        except OSError:
            return None

    def _temp(self):
        """Температура процессора: зона пакета CPU, а если такой нет — первая зона."""
        zones = []
        for z in sorted(pathlib.Path("/sys/class/thermal").glob("thermal_zone*")):
            t, kind = self._read(z / "temp"), (self._read(z / "type") or "").strip().lower()
            if t and t.strip().lstrip("-").isdigit():
                zones.append((not any(k in kind for k in ("x86_pkg", "cpu", "soc", "k10temp")), int(t) / 1000))
        return min(zones)[1] if zones else None

    def read(self):
        s = {"t": time.monotonic()}
        st = self._read("/proc/stat")
        if st and parse_proc_stat(st):
            s["cpu"] = parse_proc_stat(st)
        mem = self._read("/proc/meminfo")
        if mem:
            s["ram"] = parse_meminfo(mem)
        net = self._read("/proc/net/dev")
        if net:
            s["net"] = parse_net_dev(net)
        s["cpuTemp"] = self._temp()
        for p in sorted(pathlib.Path("/sys/class/drm").glob("card*/device/gpu_busy_percent")):  # AMD
            v = (self._read(p) or "").strip()
            if v.isdigit():
                s["gpu"] = int(v)
                break
        return s


def sensors_tick(state):
    src = state.get("src")
    if src is None:
        cls = {"darwin": MacSensors, "win32": WinSensors}.get(sys.platform, LinuxSensors if sys.platform.startswith("linux") else None)
        if cls is None:
            raise Unavailable("сенсоры: эта ОС не поддерживается")
        try:
            src = state["src"] = cls()
        except (OSError, AttributeError) as e:
            raise Unavailable("сенсоры недоступны: " + type(e).__name__)
    cur = src.read()
    prev, state["prev"] = state.get("prev"), cur
    if prev:
        HUB.push_feed("sensors", sensors_reading(prev, cur, src.wrap))
        HUB.set_status("sensors", True)
    return SENSORS_EVERY


def parse_notify(obj, now=None, seq=0):
    """Тело POST /api/notify {title, body?, app?, important?} -> уведомление для шины. Ошибка — ValueError."""
    if not isinstance(obj, dict):
        raise ValueError("нужен объект JSON")
    extra = set(obj) - {"title", "body", "app", "important"}
    if extra:
        raise ValueError("неизвестные поля: " + ", ".join(sorted(extra)))
    for k in ("title", "body", "app"):
        if obj.get(k) is not None and not isinstance(obj[k], str):
            raise ValueError(f"{k}: строка")
    if obj.get("important") is not None and not isinstance(obj["important"], bool):
        raise ValueError("important: true или false")
    title, body = (obj.get("title") or "").strip(), (obj.get("body") or "").strip()
    if not (title or body):
        raise ValueError("нужен title или body")
    t = now or now_ms()
    note = {"id": f"l{t}.{seq}", "appId": LOCAL_APP, "app": (obj.get("app") or "").strip()[:80] or "Скрипт",
            "title": (title or body)[:300], "body": (body if title else "")[:600], "time": t, "local": True}
    if obj.get("important"):
        note["important"] = True
    return note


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
    # ленты по заказу — на всех ОС; спят, пока их никто не слушает
    ticks = {"sensors": (sensors_tick, False)}
    for feed, (tick, wake) in ticks.items():
        threading.Thread(target=feed_worker, args=(feed, tick, wake), daemon=True, name=f"feed-{feed}").start()
    if sys.platform == "win32":
        loops = {"media": (win_media_loop, True), "notify": (win_notify_loop, True)}
    elif sys.platform == "darwin":
        loops = {"media": (mac_media_loop, False), "notify": (mac_notify_loop, False)}
    else:
        for s in SOURCES:
            HUB.set_status(s, False, "пока только Windows и macOS")
        print(f"[web] события: ленты {', '.join(ticks)} по заказу")
        return
    for source, (loop, pyw) in loops.items():
        threading.Thread(target=collector, args=(source, loop, pyw), daemon=True, name=f"collect-{source}").start()
    print(f"[web] события: коллекторы {', '.join(loops)} запущены, ленты {', '.join(ticks)} — по заказу")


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
            q = urllib.parse.parse_qs(url.query)
            if url.path == "/api/events":
                return self._events([f for v in q.get("want", []) for f in v.split(",")])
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

    def _post_json(self):
        """Тело POST /api/... (объект JSON) или None — тогда ответ с ошибкой уже отправлен.
        Только с этого компьютера (loopback) и с Content-Type: application/json: простую форму или fetch no-cors чужой
        сайт так не пошлёт, а на JSON браузер сначала спросит OPTIONS, которого тут нет. Host и Origin — как у /api/events
        (Origin, если есть, — только страница espdisp; curl и скрипты его не шлют)."""
        if self.client_address[0] not in ("127.0.0.1", "::1", "::ffff:127.0.0.1") or not self._local_only():
            self.send_error(403, "Forbidden", "только с этого компьютера")
            return None
        if self.headers.get("Content-Type", "").split(";")[0].strip().lower() != "application/json":
            self._json(415, {"ok": False, "error": "нужен Content-Type: application/json"})
            return None
        try:
            n = int(self.headers.get("Content-Length") or -1)
        except ValueError:
            n = -1
        if not 0 <= n <= 64 << 10:
            self._json(413 if n > 0 else 411, {"ok": False, "error": "тело JSON до 64 КБ с Content-Length"})
            return None
        try:
            obj = json.loads(self.rfile.read(n).decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            obj = None
        if not isinstance(obj, dict):
            self._json(400, {"ok": False, "error": "нужен объект JSON"})
            return None
        return obj

    def do_POST(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path == "/api/notify":
            obj = self._post_json()
            if obj is None:
                return None
            try:
                note = parse_notify(obj, seq=next(NOTIFY_SEQ))
                HUB.add_note(note)
                return self._json(200, {"ok": True, "id": note["id"]})
            except ValueError as e:
                return self._json(400, {"ok": False, "error": str(e)})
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

    def _events(self, wants=()):
        """Server-Sent Events: при подключении — status обоих источников, media, notify-snapshot и по каждой заказанной
        ленте (wants) её status и последнее значение; дальше — что публикуют коллекторы. Раз в 15 с комментарий-пинг:
        так видно оборвавшегося клиента, и прокси не закрывают молчащий поток."""
        q, init = HUB.subscribe(wants)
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
