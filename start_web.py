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
        "eNq8vel2G1d6KPpfT1GG3b0KNggCnCwDGo4sy5Y8SRHdUXIVHasIFAmYIAquAkWyGWRpiNvuY1/ruJN7nNU3nR6S2+dHr6xFy6JF"
        "iRK1lvwC5Cv4Se437akGkGp3jpMWgcKuPX77m4cTL7Sj1nBjEHqd4Urv1LET+MfrBf2lk6V4tYQPwqANf1bCYeC1OkGchMOTpdXh"
        "4sTxknrcD1bCk6Ub3XBtEMXDkteK+sOwD83Wuu1h52Q7vNFthRP0peJ1+91hN+hNJK2gF56sYyfD7rAXngqTQbubDLwfbv6zd3D7"
        "4Ob+1v6Tg1v7uwd3D36xv3Nw19t/sr/l7d+Hz7f2n+7v7m/vPzwxye8eO5EMN/Cv5zXiKBp6m/DJ8yYmFpYa3ouLc4uvLr7WhK+D"
        "oB/28An9h0+G4foQHtRb9cWpGXywsjoM2/BkbmZu4dVZfNLr9kN40H6t3Q6nm9Jx0GrBEvFN6D1cwHbRMn4NXl2cfhW/rgVxHx4s"
        "TM++VqvhgzCO4XtrcWpqKsRuRvC//7YStruB5w/icDGMk4lW1Iti2JtOuAJjtoN4uSxrkXWpNdXr9en6q/aa6kG9PTVtrSmcC4/z"
        "zNSaXguCerBgrWmqNV2fDnhN6j9rbTOt423eJlrb9OLCa7M1a23hdDA9UzdrWzw+W5+BjR7J6l6G+S5E6xNJ9+fdPsx6IYrbYTwB"
        "j7jNQtTegCYrQbzUhf6g64WgtbwUR6t9mO6NIPZxteWmR9uinuDyytacFyOcbH1msD5Zr87MeslGMgxXJla7Fa80Hy5FofezC6WK"
        "lwT9ZCIJ4+4iD36104UD7V+DCSDc9YKNhteP+qH3QncF4TjoD2WWq8Nh1IdmPFC334FO4LdB0G7Tsl4drNPwTbXAOGh3V5OGN2ee"
        "wQShVRL1um1ZBh5B2dn67OLpbPPX77VW4wQfDqIuXLfYnmt1EHdhU3Fvs33y6Zb1ZJ2+9Y/y9EW6JqbnBmxVsNAL29B1NAha3SHs"
        "WnXWzKYdLgarPWfnqrDSZYIE3ojUMeOeW5tZS61WzwiXPdEOW1EcDLswEw/eDmPcxSadDEJZaB0PTqCxGLVWk4kb3aQLk8Y5rw4Z"
        "9KdSp6GHkRYT0eIioDpqyH1VYcJrCAW9cB1OUx7yMw1A+GOT/p1Yi4NBw8N/m94SfjyOPQW97lJ/ogsACvCBQ+LJqQsA8ILrHx2D"
        "nidf9g4+Axz4dP/R/lbDI3z4ALDfNmDEz739HcCR+3sV7+BT/Au48eDO/neAIeHjPcCP2/vfQtutCmPTW/t7B7ew3cFdaLKzv43v"
        "P/vT/u/h2dbBzYPbz3a9lydxOcNoAMsZREmX9zgZdlvLG7D50YCO5ucTXdh1WP9s4V3VlxzOfqUI7HnzcLRqt08oYJ0JBLwwNVPD"
        "ndJYwQtWh5EFIcfxutHVOmzbczdbnYX0QRNZiIN+W264wFH9VfyVHqyF3aUOgMKrtZqaeLCQZI+deiZ40XOdPhwDpJEGgUkhKrDw"
        "RXQjjBd70doEHAdvkb2LtdpP7MlejSMgt/Dx2pFv4txYtObszFwtfW2J5LjozfyX2rfiY6IzWOvATxMJYJsQ58hHm7eyq0HcDQDF"
        "98IWDH5yGK+G18ajwAyWq7aJyMom0lF0ZI3Hc3ZiFjc5278crF5mt08oZaEXtZabgkB4s9WY1Wg5d6bRMt4VboJEN7cR/mCaASnO"
        "bQXPy86+5e2WrJ+IdidoR2t4//D/6tVZAAdro+juxqv97DUoPs66dbEneuHiUAEu9ZgMg+Fqom6hA1rW77xTDqypTZIGsk9OE7NF"
        "0oh3yWmjNkiQ7y1iMe8Bz0k41MK/FfzxKT1RP+8/3t9D1EpI9mZDo+V7B5/vf8O8LH7dMfgaeVnkYrfg+7bnI5bff+RdikPkoycv"
        "xdFSHKxAB/D/gLFx3D0YZGf/EVCFbezx4JMyI+2V4LlRaH1K8J83NaORIBwhED/7PJfibrtJ/wLTsQLP4B7Clq2u9OFkV7p9GNKv"
        "Vbz6YlxWX6drMHLFm8EJlNWxT2UoH5xCPDTn2louIKLtbgzgSaSIB3a6hDHVkhWQrEQgX0RxMRGb0wtWvLe1ca/h7IHjtjajYPWw"
        "ZgKn/PGAQ2kBK8FYdqJOLbOklVuNDpkMUibfWunsHM+RUKs1/o85NfnqbO7IHaBKBMh7RX1QbPuEYg14HfrXYmb2zyCHDuDmnjsP"
        "25lKEXGiv8Q5DoHEJ4tRDCzJ6mAQxq0gAfzbC4eAnoi4UP/V2ky4ciRSZu5WjedYgLX0xKoMT+nJMB1Iz6OW6m8mQ2BFCrDHmE4t"
        "fuovt3i9XGQIYMUzh694urHYjZPhRKvT7bVzwAWbwlDJXxR0ZxyUlnOp6nV9xWXw8Recpok752LYGUaw9GsH5K80LVHbljkOexc0"
        "/9kLFujOpDDgR6uAuRY3JkSfAigDeaCJhXC4Fob9Q9jbHKnC85jaoxJmsDq8inqfk/3VlYUwvuY8Q5hxnwyCJFmDi6meNvrR0Kef"
        "rilUVCQd45HM5fFOR2GNj6wOOGR5hqebmhbSqM9yrnZjjd+33oMLsxRar9Wn9YFbrWgiVquZGZtjnJpzcFeNZYPnQ3+z+dIAbYNi"
        "VVzmQyS5JG455CYOAb67N0K3txdreG1TY84oHKsWUkeSYyHAozB8GeBVP4zU7G5022GUYlxIasEHauiZqRsdi5MWFtrtowqyurNW"
        "YG/hGg9hrerQnWPBL1p5AcsXDcpEeAOmmGjWnPf2AXJayOcd3PaQETv46uB2xWN2DnlAYBEPvjj40oNfboIM/i0cxbZ1BC8mdLPz"
        "5qZUJq04SoDZ7tp7Ux0AI3i0vVHfmMUr3Knqz6NopWAmBhvFgszxs5b1pywgRsbRkDvBbNScRBwNMdUpe2zArsMNgyNfPL7w2tRr"
        "LVtOJobUECwCqRyYkZ60Ss5Gp3V9Q19kUttdCZbCiThEPRGNMuiu4y0I2xowpqfS2IC3OXNHDPDnXZb0rqcZb4c1Hc9JGeaLRJVE"
        "6x3xh8l6dc5b7U5AVxERg4p3NurDMQZJxdMPUyIzgNIEC832OHSIWoXAWpOgv7EG6Du0UMuOKI4+JcXRo/0dkG3+bxBCSKQhgebW"
        "wS/gEjw5+JwFoT3U0MNPpKRHVf0eiDX6Phyd2sfhIAyGPu7fxGK316sogl+fIQkDiX45S+6M3skQaBpXg4wNXyiDpjVLtSLNUpEs"
        "MpUD/dOF3JE1GZbAW52wtWyrK8apZXMEc5hzqpEZJ1kJer0j8yZZjjPVUzXq58reOUt1XhsEq0lYJJITCxUGbbP0Q1SHclypky48"
        "/hdhIvNwk8IqHKCNhZxpFJ3WcrdvwY6tGzsykBSzaTNpRGrdfWtg3va/FFxQx62gfyNIbPZmKodFm87DbVn2gfuFQcIME2nxXXP5"
        "mNZ6uUprK9CrzhVqz7M9ZM8rl2zJbpPuAzgj2xKFG1jLudezSleC7ceoovj38ZoobjNGEaXGaUXt0N4VV52YwyLwIoTxxsWkCHge"
        "Oz7jcHhFBilLw194Px1yNXsEcpUeFpBFLIpJoEm93lg6pTbp+c4c0AK+dWYweLebDIXR0sf8Ws0mjkZJKTTxKRG5R/u7B18CXdwW"
        "kwrTuHZ4I3kug5A6reNGSuNOxhCsLLExr41F+bTwfjg8HyXDjEjkKP6P630CBr5/ob8YeQsA7xXvxbXuYpfxaRH4p95CiHfeG3ct"
        "Uu/CVXBeHXtbTLtiJTI2yRF1M88tgZd/Y3i0MKZmx10EJ/gkWgKUXMzaDdHQnPrVNrXwk5z7BbvRbrctKphifbnnZHVF7L8ZK3F2"
        "X/6L9GU503kRv70frIQ/Tg9W0PH86sqP69cxTNAFKGRYcLyr0QDdB3Lm4PgT2PNlRc/CGGRuNJvTVdrakQVOY471UA5vOl9jl2dc"
        "yzXaGWzIfhMCJuZx2Ot1B0k3yZ8yjNBP38qCTbdeT22xdJKzvS9C+7SkdBTS4+D9qak8vG92I3ePx4pagta1Ub866AKv71oLFkEo"
        "BTEIuDJ0N7Bt7PVaHrd1RK6TVbELQfzj3RNc+WgqrZF6sT5bP15vG2uqcjwyU1hQR38DRR74219dAZm81fCGwcJqL4jxQeK8oaif"
        "M9LU9NSrU2F2JJc3fnE6mKnNBNnu/iv8Yl4ctG7YXiG23qzWdKlFjsZnGK22OtA9Hx4DtHZSsdDHwNUya1euDG/jmu+ntESbe2Kj"
        "YycmxXPuxKR4+qFTlvj9AaS24MIkJ0tAZUroXXei3b2hnnX79Age0r2Up+RKUVLefNA9/CbN+oF+Fy3QJY8s9/i5B0xYySNxmFDk"
        "ydL+72x/FxkI+hC40G+WvG6bPsDt7pe8djAMJuDbyVKLvrOEDXsEL8CwA2p1av+3uRzcia6aXjsacsfYyxvw5dSJyS78j0c/fDLz"
        "ccueS4Jf01PBNqf2/8XVrzzHEOHQGSIc5gwBD0/t/2Z/Cwc5uAmLfogqHHeQE5NwLvLROt14tW92nQ4YB2breUk1kq+nYPLbeXzx"
        "nn3+ZjXY08Kwf3kVT0wcyk4Zb6T0/GBWBHv8gQE1jE8dO3YCTd/wxJo2220zsEo25pK1Sr2hpIPjXWXosMAQprWwYUFXTme4OYx6"
        "1a/c4SlNNk50phDg2NK/BbOfsn6zZw7yiAE65H8B6hYKtxZ6WjjFKjdyMiCngB1yJsDWuI/ez+ZfR5317v6O9jU4uIM+BeghBk13"
        "9N5mp4PWMWsV/OMphzU40Zmmq4TjwLqmU7+6h32JXYNljxgPA+D8SjlIwNS+cGb+w80/pm9DdpaIFUunznbiCJhKWeq59lLo+VfC"
        "BW8eaEzQK1e9/V8DNvmGcMkXvF/oL0f7skMOc3g05GiBz9hnTvkgw6b+gp01tknd7x4F7Dg0vYs7urX/eH+rmmKezl58b0KvSh/C"
        "52RXoCsP7+BZsOKUvULopn5Loz/G31HlihPMmRRPuAPi3AS9h9/39r/TKE3QcDV10NatOsLxXulOvNnNOWA8BzxdECgJXJ1D8Yiu"
        "nCxZIk5NMC9qhR/pzbDhkc48OxHrwFHGLalRUXZH1Dz2jThaK51KncoJkvRUNygNlzzgkFphJ+oBajlZUvsGXHnQU9tcf22qWp87"
        "Xq1Xj8/A+gaAIEh5e7K0GPQSuLzIL7ailQFIG7DyaHExRdP+JxqJYKW3LEjIzs26NzC5t6KcW/PbDAx+kX9XMt292UXqjGQHPY7o"
        "0sFHwNRo4iq4b+P3l6+gwXDoor8HX75jaP7m4HO+2vfIY3X/oYfgqU/ceLDCRXxEPk5P0Z6GiOzgZlPaMWpw7s59+PKVXD68YITs"
        "4OYWLF8j2f6ykM2laBgx3cwhkd4Pv/gVw701sN4eQCi/RXctmtrnbBa8A5CMqJlwxAOP7iH6dAHGQeMIrJuWchP2Gf5NzZLcoT5c"
        "CxeqA+DSyXt3z6MOnrCz2DYv+hGgkc/xpPYf4gYdeq3TX/FGf01oBebg0fye4ByJLk3nE4L0/Unj9ThaCA0Z9yggA2AdNgi24xGC"
        "AA5zn/b2nnf5zJXZuVk87bcvnXsLt+4B7QhiYIRCXLj42j1mPzc+XVwuLP/OwS8x7gP38t7BXWi000Dk/tUk36k978zZdyoesY0I"
        "TPfTjnYV79KF99+q4BPYhYO7KdAqFW9P9mYYrmiAe3BxdTgOAyL2I9gwILGtpu7MWPZFdoon7DEFz5syUat/mIUdaRoadZ82f4tX"
        "T8SDfBHxp8d4X4Ti4QVyObQUyMCPzNw4rNghXNS85nZTTBT9wNqD52KeUjwyA82e+FUKrTu4W8xZoSWK5wafiGbIxFH3HaFQNEgh"
        "6qONmCE9qWvjIaNaygcZZZQ6DGTSx5OStpboduY0si4pDHU26LfwfNTl/BXByRNEWghMT9Lor0K4mP1JCFAppOAhwhReNPdOwaX5"
        "N/j7WLalgBalZnRmMOht5FE2YmLG9mVDocOHtILB69F6hmm1EVk+V2KOBboQzjuzpRnMR+Csd9TlY8UZBDb4S3TgfYR7hRT74E7F"
        "wuvMVhh7Oqz/9/babRY4i+oRmf8bcLW7cnpfpFm0DBY364zDJbh1vFTBv19oRJ279qNAXWaLzsRhULhHe/bcBajUVGwfgwxXoFyy"
        "1Q3dRrxOYtFjcpi23HKyEoY76g//8YcCpsddyJurPev6/MFEJ8JB3WTmibuXLfTIKWKXXCZg9jiNzCaPPdhfSz8ANLvM4WgmpPiQ"
        "UeOd4idPsMrZUGWc6x7OGfkVvcvWhT74vMlbe1tzasaRg+VNjB3KZ5n2/9kOzxSy5dCkZ7uEL/CWo9cIUiEK70zzbWJvIWCNhmeD"
        "QYZRhkbRgIjHjaC3CqurQ8+7tJr7GDp18I9I3bjJoe9OZ9/16sdrz7aO3ANKNyLoEZN/9LGn0m+OHxmJMu4NQA4dbt6Bn9r/HWzv"
        "d4hKx2zsStQOD9/WxS6wyPCPHL5Ag5IdWDcBMIrRCUdeMnr0YKe9Hvf6gCLdUGwQ1Edo8htmpnmsI/edDONw2OqUTskHHb9B8HpX"
        "kb0ft72/Njwt8p6WQLk4AGaDbIgldj4toU4YoRONDSdLc7WSBjoi8JlRcmXzlLj1by7yfExS/xMVcnKfkY+wigBYeDp7aeSI1zjF"
        "6TzbbXi8SUqX9Bjkt8+otRUGoxhkRqt4kS1cgiomjUuczfO//7rO5/2UIlluaY1M6knF+/7rKWj5x3LFm+90F4cqjvEe4W9RlaDa"
        "hZUkgFObCJp8tDeRqKofdtSAjIUei6yhgOwBMsjstrnLLXd4fQoQnSVXnOUQbt/FDmFvJQoIT+Qz0iZ9Q1z9PUKPT0jwJdllF7ba"
        "YNIUUaimEGhFRie08JnW6miJakvE5i2SPHFdMB5LENz/sb+ULHw4YjfScb4QmuXXyGcHOTbNqOODtIigSeLvcTL7Tw7hcjxycCqZ"
        "Aebp+6mxlyqj7MzTh8k0foXiflYbdigltrHHHwgStxxkTJP9AAP/ibUag4Msum5ejC8je6voPKAHgLYdPClhICgq+OAT7a/ZQEhn"
        "JeM2eTQ/Iun7vpIareA0vg6AFLaVviXlFUoBcXQ4mqe9zSskxRCBycEnLI8/sj2lH+rp7G/nWJ2z2xMfaW8cALsUxMFKkqsmzNVt"
        "Ha49TAkzOMjlkAwwR5WvRCZnbYdsndZ03CFsjniCFb1fkljwDfFst8Yr+3Jmdm6dk3Koqf0eevlEK5FpeoWnWZFzRIy+k7cMVOr9"
        "I2qj9pGr+09C4MLJPMcUL6y4U0QVzLcEIw/UFHN20PgdI8rW8yCY+xcUGA6dh6HZNI03u71QUe5F+oxW38HwZKn6URL1KwGIrN0W"
        "JR+YxAd5iKpIX5qvQs0FPNKhRIPLq70wKRpCCwn6yjIZYLU6Kx4fsKYwTzAswFfO0G8SBnvOS6P38l0yZo2d/D8TCD4R9UKumHf4"
        "vI3RDD/Nizkyd4I5bJR+8f0IY1XO0zOZNHF4j5jcZiwronNO77OQRXnOH0ndC3g3X4WUo7H+0ZT633FMUsI/Jmot2rEC6nxEPGj2"
        "i87X3arf4CahuojN9VrhrVlCIC9bEsjMeyTB07ipxH9lZoy8T0oHxSjyCfFbxHnBQI8YgZJqGGW3zF4SGrgL/WMeoS8te4E+GIWI"
        "KwWx2SqHho1umMSlcxQ5upz9LbQSyDoJV94nFRoxaagXQvn7lrB3d5ouY27Hl+cuyYY8Nh/uIIwh/SAjAemeGixDfU6IHcOScjca"
        "Fki9fCeN1NIElO+T9HDfY4UAc957Yp+ApeiTJEoBGyGrlv218DcrsJ+wZJIL9yCO/FYtTRuElT4Q5Q33YJ7timH3eW9p3tj/52/c"
        "+Ms1T6zwKbUhGZ5M801bFXOdiC7eYU4LDQXuW0DFDcDB1v0/rL/Ksnt2yJujImJJygyWBU3OVUC35AiyZiUzQRwhDwzSJ+/5bmCe"
        "ZdAwwIYMBF2tey47Rua1RobvyYPH/1SrhyHxqI8ytzKZB11DjO9m2ykLtBohyvFFgrP7RKx+tIXa6icMOAzwG2ffMlN3oIAwnMKW"
        "tnwL2/YZ3h1GipZmlMxqj+mq8uWik/+GLZtP6eLjpL7wfLZSlSsK7TwVio4voBxaPRI7dKjEGA6Dbi8x3mh9ofr4KaPzF3fRU/t/"
        "pJO/rbIlgXhiNODKFVnrsd2f5ldXzC+Tqsdjh3FP+Oqbh2phUSXtGO8VieGbpTUPtxhGP2G0Cy+xItnxsLLZWBz9Yl/xsOSbsICb"
        "87w6JstYMN46BdIEKjgQ66SUyfSI7sl3hBhTko4hpxWj/HvMPyoyDVD+ryx4qieu9iWLEQW3QZfbgttYziJSqwRU9zUY5H8zImBG"
        "9BcMMnhljf0X0FlNkf2p2dmyooz/4+ArNDnssCZsh5DRXbm4j83Uq38hgwoe7xnHDoEDfSesUZowsWfYLbKKmJ3HL0b2zIR3bpHB"
        "JPvS4UYSnNx4KRhx9FdaTNkW1aWv0Irijb8h9AIjl8fIvVmEwRjixxmuw2GB4Tocppz//hwz9hE0aEUW7Iw6KYVQUBB8Ise/SyrJ"
        "m55SgmaUh1YGTceyBFfh39NXNtXY0sLm6wNcVSSxLTsIoUQS9zinUm4AFbnQpbzbaKRt4j+3mch/TtBxEzGj4ySyR2Bt8E9KdiB/"
        "kT2CsF+KzKExAEK8czLHijRQ6BA2Xv2k1HuHmbdSxq2sC9ifbdf6sVatP9em9WMsWofvqAXnYl3Nlb1uscHL8EmC7H+7/+vMddOu"
        "Y4ynv8AL4oBQ0wIR23r0LeN5hkhx1CoyXYtNwAwA4EuuW56SB8nlh+D1HtpZoMniIFHpJTRHhRZux0Kyv1M6xR7yhZaBY8WK1KAX"
        "lo5w8I/J4eyWbCmJ9SggPgfo3cOIWXVTt5ytOGIvdepl6kf1MUV9zDxPH0e55L/Os7qcYIbRsGQfK26MEsqIKXCmJrbA12a1LXAO"
        "thwIKr90o3RqroYO3poDPexm/CEnYbINzg1280RkbDwV7PlXtKxsOb4xLwMEHLHjtoZ7X6QXgk50Jtgmcc/yurOcNdPWKe6Sqca3"
        "1l2ly6Kd3dmgCb+haIGKZvj+gFzYtgCHb4n1zrJZKH5CuEm4rnDs/xN/g8nepksr+o3UhI4V6ISDdjAYZnhpT9I1HOFImDd+6Mkl"
        "R5qMMNLQTGYOi+yYQe96/kwD/o8d2FUfytldBEh3Ndua4mLIkWdr+s2wOkcHI65HdK732ZbrTaHlFcadatTKTO/vKEPvXR7tJm3n"
        "Eyb47ONLOGlP85aGjRb1LrOY8AKs5D9YT8+v/kO99sPNf6rPej/xyK67y7eyojZNe9co/PaY8DcrWRgv+jPHa99/PT1VY09I+Lv/"
        "+OAWMo9K/GOPSiW9Ej95U7wjpGez1UXQ8NHMzMzRBKsUENhqQ/ESvs2eSt+xfI/cMYgRWv2Ym/s8dZVtgZ5W56OseJ9ke9K6Qbtv"
        "6UDMTcSLxHtgfHAR7gByPmc5n6zPu8yJKUlUK9JSnB3y5mZpwtPrTJUwn/QUC3eWVF5vD8Kl57hrY/wujS4N+TXSU586rHkux5Zj"
        "9iyUOAEjWgmYc/MD4CXOodiVAvM9Hs5WFnsdc7wPUoi1QI7WJuCxrL2rv9/fY91qgV8Bd3ioBlyJxkovhFotW8u0bRmA7cAZ9gIt"
        "6p+V9KyF2mM/+4ZmfDKcP5OUe4QyHii+7R7GJdw5+EcWlAyx8unzniCuh8rr/BaRIVS0Kac4S28naArWuJ3RUuCtNMzGDt7H1Knh"
        "xRezhor8eUr09pGj7vstIVA2xQKH6DFLptxOWBtxSw6YUTy8+imrQ58KSbaUsf6zPynajZvxw80/kk7SVuiKpjMbJUka73wv+We7"
        "1SL38bGCMgenkA3OVeaR3FygXS+SlY8SuHaYp0YOJd8mq0KRDUWZR9gPWnZLG0pyLROMW7ckWuZbhThShp08e9Xht451X1rHluPB"
        "YNTYtvnyCAZLC3NHN46obDxaDJH0iZrXAjft8Z0YWzCA0jhbcA7+/51WPClzmmKwDt1u4U8tiwxsnk+/I4hs5yjZ8HLlQvWzXZVE"
        "7ckYMx/HGpbToYbsmUQ4jNAiNqsw73VLPHyQmtyiyMetiq0T0cTI+NNVCsXacsWJJXlq7CHotKljoO4Thy6WRWQDaS4wf7ovHErA"
        "4SvPG7Klg6vhEzksrA6ykdTaa40VmDDwp2I53im4xbbJLr21vyHqjn6OdqiWuL9KJBjxW5c2rnT7lz/wfPjTjtaScmEFBhH4f0Ro"
        "ZharjAnStNIdHfVSpFGE4idce1IK57GpPg/jKVKV4+Ek9M/tikTFHW1zBir4e8sTnY6SoirSyBLwVvr4aDrEdKEejO5Qrs8BjPEH"
        "RfELmjgyVc523LMCtVR8MfAMQNNvikzt6jmRfRapl2YoJP/EQpxG2h+EvZCSwr8RJsuYTbxwM/Mwh1HbcvgJ4y2BUnEfEFZphzia"
        "2w2cuR6Uo1iUyYrjAnaEi3vMx34sbYPMu2OAn57Hik4biIL/HTIJVD1jEVdhNGaKqK/SzHKF0WjBKbIW4jNY0VdkoHmOOMojcjUe"
        "po1K8TLZiNIiLqY4WCk3nExnvmLFqxsczNClw/+fqoj9Hx1ZhqNeDhfjMOnYiRzQN50jio8UDYa9XIrW0FE+J4qUA3ttXaxE2rM9"
        "QC2TgZz315DQxyRqCelUEsMj8n74VY4FViiepm3GHgW31IraRrh1LLHcBS6kMFztL8Cq8omkdm6+FThZNH4jwcE7VpKHgshwSymM"
        "PXFkJBu23HBI6pOEQ+Owx33DfFxla+lUbkoKHcYNv2qVq6Vlza5btKz/wgchw9ncJy0+6bYVB4rpqEit2gv7S8POydL0VG5EfjZu"
        "f3ykBwYy32QMnx7+EhyLGl4ljHOmMDeTnkI/XJvQTQ8bOO0LVTyT+Q55fx+JFT8UooIbYSYy087TkuNB7OWkxThSSgIc8M0oXqJs"
        "NnoIFC9V4gAFOmMC5o4QL5OmOSaE0JBuQYzEaGyrsfVabUVQmshbGoT3/3q+XDH6ge9sc5F6+MBycH5EztXHUg5+kmqEdJWfUReP"
        "xAlbueqhLNrtt3qr7RDpURwOk2qn6QKJhTWVJMdh9ha/JcYwctu7wzwqkke7G8anaJRHnQppyO7qY3FZ5VyEfZOk3B09LKudeOMf"
        "sN6kYTlEZZUOxLTo4CYH5dN5+CS3PbJQvCcpXb5BLpQUWtukggPBKw9rs9zlroS0abIlO5bj2HNRiaaqI3SfXD5/qSx5eYoVncXC"
        "WeWOsTOaRB3upsOi8i6MEiYd7zeG30dZ0AG+TDnNMO38BtXCWgq+xZZ3lHTK2SM/xLCfW83zqcos0/BOYIbbU4ONYQewwsSKylrj"
        "TUxgZhvPScZyYpIaV4/IoeVlkMJPAVCOUOEIycyeSgLwWzuM+Njhbh65uQocngozU0nCiPCG63xmMYKp1AU6c0FKNWa1oqT4ut05"
        "+ibsCYeds2heFHaOxrNfomvOE5FLVckqYFBdMSQVxH+pi64wh+V0OnL4e0HGp3xFEVB7W7mfBgcuLoEN6ZOeJbEAlLsRE/5sJJx+"
        "E16nZlYHkiGbVooqSnH4AfCjH/JbtuNgcYg1vKxdwS/FL7th5v9XFK3oV39OXxQnzNLRLukxCB01nAB469yeJ7peTy0nEN69Uvnu"
        "ynErY2FJX77D78xvXLNK/pWBD8U3xjoCeoELDwMHWCtJfYyTpakZUiG6J1CghFwdYm66U4U7QJUZSjojXkJcb9EenJgkZIOZ6xj9"
        "pN1ZWVzkjKcSkxItqdtuvFn/l9EhGMEPWr4bsEon66t6AqBPtcIW8JVmoXzlTkxyAj0ngx6nKBU8JZ+Nt5vTciGI7RSQqajkhnJn"
        "GHSL8kwsOALmIfKnfVcGlJBhTFaF7BuSA8VOVrI1pvnFPMz2T8Jf3MPMhuZVQ2AsQBy0brjw5mydsKV/sEKtRQLdEzdSRxW7Dej5"
        "uWOvnzPeGv+ZRltQg5VK2kdG8Sdp/28uZ/gVeWuyenNHeAM4l+cMxfaePXjeYGx6xQ7BFoLyyuQPn/2KX3c8qCbZox3WBKwJviwC"
        "gXi5K0XtfdKAfcsos+4N1j3fhKDzw1oZXqeF8i+KdzWh94pvPTRsHedxDtPscvffGgCjX5KW4b41zEoaTEEmSSvuDoYi+61E7VXy"
        "7uIa1t7LHkAj8k/eYhyteKXqJH6pfpSUmk4TMsInuhF/5WbHWlEfmLCXvJOe322XvZOnvHbUWl0J+8MqiG3neiF+fH3jQht/bkpz"
        "pr8nvZd8IcAgFGEpJHqCBBW+Y5Ue+o44W78JX84O1+EH+IADnMUCUutDvzTVxkbHQI72aOInvf4q1oWh8tLqC+Z8CFb013i13+/2"
        "l+A7ifpNensYoLwpbZqeNznpbS53MTFuaTVZKI20ppqTNt6j4Zq6Den1KpR0kZvaad8e801wzAQ0aCsYJGpIesApeMws1H84m/XK"
        "RmWt0qksjzJ3lUJDjKOFTsrA0CTGXitb2g57IBF2bNJY+akHrDldCfpDd14wJwcd2WVNGaKNQKey4cg9eEwGqawwDMthFHMnk+9N"
        "+zBWcmxnFWWllCQ2ZWvi8z+HaZdK7mam0KbOnFBa+/7rTqmi7eMpt4GnfJAkBNO9kzFouH649maMeexPeli2p2kNp2wNB1+h9CTx"
        "VXu0Y+Yg7BMkiVEE/V0Wvu3AOgyzwiGxOlIyzAUXniuLmaLe/mu8czxFio5+DwshztPd+CAOWsuX4qgVJkkUw+kw1jSQQXo7imxg"
        "LvoUb/Ei9naZs0K7cAwcR3ixPx+txq1Q3zSamBOjtSci5D3yJmU9SiovnesQv2MCzvZ0Ukklih985fr/7aRTtmkVJDtdadmZJg2M"
        "6wfIWBO8VPDrufWhmTtNfkdy5Vli1A7b+cUd+DNyT9N2DaS9oiGw1g1zG+KOV9mlgKZ0C4EfpPVbypENgaPcTEXeGaySHW9/m5bx"
        "8XsBYsq5WsX7eDXodYcb9I0X8DEfveOmD1iBDcTGdwb9PryPKyoGW9+Bx+j3KWCcBTADyc5aGdUNe1k4ZVAl6nMGPSu7N8K/kikL"
        "+Xz2pyP5a2KKGncFuNKnygFK69WUN7T4pqhUKirdrIoYPrhDcyZ9w0me3xsX5i+9e+Zv56/Wrgko3HdDN2yHoUwQBJ6jURQdFiAh"
        "CbWSYRSHChXRJDhtb7d9qvryMZyCG/CnSxFq82jDckDwfCLgZZ38uTCi02d6iXa1r+27qrQ+KjlHNkg0JyepqOPIoUk0iTsSj3mM"
        "0RSFZCpWNy8q08lkZPhNuMwElsalRseCGEvgFnnYEfIgOyAHihgnRStUWV0usVLhpSDRvdywvKCLI26PKTz/nEG37OpVNIBzSsy+"
        "kjfYXePGt3ekANQqoziqiJW9hzB3Ye8oxjj9us0jjJugohuE/T7l0ysr3DpPnF4JWNMw7JcME5FNNeKyEkwkmSpYaHe7IFOVGsCN"
        "BtZg323n+d4YkDDb9A7IuQr7V/jRlWAZ49k0qZt8+WVx4ETXQbaQw+ZztosIi/AojoZHZ+YqJ7Omw4+kHIl0iPAkfYTTB5j+I018"
        "V1KGM4i5HAIyDbZoRRzILdas216qBo9XsVzV4mqfVTN6wT4WRrZ3hLkbe0NOV30uPavf7kVL/kqyxHWAmYdXjD7qHcrEoSMkXn9p"
        "Exgn7w3gZPxydRi9i/rc8IPuSgicCXDpfnnkeS9tQl+j61h2JexVkfM/yxVkvVeoB+xr9Hd91QAgIOr1PogIeauv50nlgy14DqQh"
        "KTudnaRJCXp3vTMAJL9SiMmIApr8wQHcVb62csoS9U4qNqFCQpvwdLaPjaytDofsmebjbCpeq5cQD2LvXiJSEnuwwW4nqanjN3xK"
        "yoT3mQ+9zs1h/6BL3j/oQ9WvKLtt29HQNISzhE2Y0P8pCJXaG41CV1AM4M8P68/LD/ls1xqDMOi/OmWL7ZwXFC+f6ddjJuE36Xh7"
        "w00/USGvxBQ2M8ybFZSbsv3tkqof07WKZxqZtkQkxWolsG1Xq9WqFn0/Xg3jjXmyX0fxmV7PL12loFJoe61UvqYkzYX3ozWNQwwU"
        "dKK1D4IFvw/nUfEWoc9EoR8GBPMitMCzXERWXWbjRYs0JVV5W+RmlCWHVXSMAyCrQgPv5EnTAfRZhednhnDVFlbhBpbI2MEW+LAN"
        "TLBcwqhfLqsXoJMLWIsIpfG+d9qreQ1vos6/vuSTeJ7uUJUfKZXLVfElOOm9EPX5pe6iBwN4P/0pL7oMY9AHn4Yc4U0pXOiwGvVb"
        "PcZLPukh1DY6q6aesO1yuNGO1nB4P6TmmywPOlqfinc+Wgknz/XbiuSiIZGqZGjQ2RPTonflzIWJM5cvnLF2vYubDlOsUs2mi4v+"
        "EPBdXz1kP4Cm1f4j+GnTOxPH0dplLhLU9V7x6hV+9C5Vwep6E14dnvZ5cg0P2PtzqHro0w+jq2EV1nbN7OhHdNKrMINFQGrtMshk"
        "w9VYtjykWtIAsm+Ei8Fqb+jL6erNg4le/cj7ide/Zm9jhXA/HwviCN45HSvCd+k75J8dfMG+lo3iDLFpFyi+1mSAflptar9OOyMC"
        "ka6UeSOdu0Pfy6DdPoerRW8WoFox4ECEGYBvBQUazwZIM6qsDQL8GCUgYMM11q6m10q0fNzhFwJ7U/FJoDcLZluW8oAsA6d+wzfU"
        "ZptfcAD4aYQqLRoB1WJYrqTkdftwa290lwLALGWGfUM2SmQhfsIubbS/dyg274ld8iTr3MBRY5NYG6XctIyvKkZVmG7YphLWueOV"
        "AwFRlVvKVe2bJVwB0g2hVyS8nJT7lScsbuUUvpDgMrpf31hRiML1P1ECAacNsFIDkKABs1vCemn+slztIZX14jPyyFI8D9MKlkJE"
        "UheG4Qq2/Pu/J/XQyGsFmBhWt+eHowrvNPZa8W44HTs9JqpHbGV1R13AbUnRU8sXwqKAsnmovXyXVAMKq/n46HQVtY10r1nhCNj3"
        "Op8Y8UDLVUTso+uAkBEiSDOKm/+7AuYys/HpnDDe2TOX5hvKhM9+tjspXRtJ0Z/Qi7eUlKhDSuoNwGJO0hjLLMGDfv/1VNkQQcyn"
        "t3E2GCR+S7gfVpG2mvqGLszOziL5eMFvVcN+670gWfZ+yvIxTvdD+LncVFCnXV3ukTzKcTm3PWjTwJA3lQUGUUY614eWdsTRDEUO"
        "eM9Aowmt25L7T1N7AY5HhKlu8noUxG146sOdRZ6YWpz2Ss7UPK0IfcxjmLmZ6SgRheaFveRMo4QnP67ruVm+xDI/gFk9wQXaN/ht"
        "BeH2Da4O6Aum6v4cS1nAhpMRFTjUKltQyyk2JI6IPsMf4II0LwJfq+QKiAdZhW+UL5EpjvVyJK9W2RVQv64OHlWMr0TcU8W7ulbx"
        "OtfwgsRw/PUyXQvfdM8PT3tXM5O+Brt0VX3Bx/T7NVXUMUox1iBfrHmnTnodOrdU5gS141Zag9Lopc0YX5jCFzjJATUrjeCaro2+"
        "//qlzQ4z4x7V8RvRgYDUc5HX7Rvwta8dUM/x0f3Kt0fU/UUiZROuHIbgU1vt3mMBja40883B/6A0eZQdAyYZAysxvEwabz3HR9qB"
        "LGXDsqZy5fuvz6sMM46mLAeZeL5I4rcppYNOOV+u5NnMLPaMfZNonmlNPMIofkdplURVdQP0A8UEKl1ZntBsoq7u2+r7wn3O6Hi0"
        "yizj/vWYomBELGStwv+nMWqOdEPrRlOFmwBi28mvSMqDsag3lUzCxyhvCeOsz9UASqaOl1NKAUEEePf4eqJBju4PbPYalamUiwXf"
        "icnFJ+SzrpvRhXrZey8YdqorwboPJII+L/aiKPYxaHvS/EgjlcujwXqeVFqshD1iLpqU9ElZCg/+kR0E09GwvqMILjdYF3fEFDvo"
        "XU7qyR2VXll5jeZwxVsHnzzbbVpcU3F6HDsbDgWaEiCPz4RjaLu6pfruPyCNhxUb8tDxCdsFkP1UgvGfunuVTlpn1sjO+Zyf7rDz"
        "8D8mReohGc4ruXHQGatA2c1NlJNZwTnghjCtKVX7xwCOVcLP+IEyQGglALZ6J0QDi/Cc183LL23Sn257BB+XEeErm8IVYKaJZy6h"
        "KZ2ue7pUjAPWXRDzrEDujIe1KVWYdkk9ZLtTlzscKrKPNn283bYFRAoGG6O+x/uFXIRfspuAwCBLVxIDpUkqayZAfjU83cfI473C"
        "3QFr7su++qWPS6x4kGbQCpoCbZ2pob4APp846b2GHBV8bHC/H8uYH1sDftykJzcyCj9qLBYzYy372AyZtOB7zsQ4Y05ZLVC+6gHh"
        "NeQDSyWcJuqIrDbC3lyrJiB9+X5EgBOpV4l7RMYFumgo/QstjN63diNo50+Nk5ToqcnXqiROgHcCkSFQfqCeqQmMpn6ol8woH83k"
        "j0LJL/Qg/M0aA19TY7zwAo2CbWAQ9QsPEmN6uLPDnqLKDhskEIjuhL4Ru1EkIJ20ECPqfE1grlNu2qprFMTEWrc3JseYpvs7rgAj"
        "ljgHm247yfIcDHIk3kNR+N/a0UtuIrJinsJHrI2kx86Xn6aClPpcVeixeDEXQe8Y12+VRBn7a/InpwYfMTqCSy0rk4s+UnKDpVNp"
        "p1DIm1E8D2dXIE7gGbfx2rQBRdAtUshE5AGUo66Pofyox9DE7aVNe2TUdfvt8qhJSvknWbKrXNzzXoPP5VH+XlJo6nWlRDN4tK1w"
        "4MgDeShk+OXFGTqASwSeSHaD5AO1IaPratEO3Shs3TQbZJNtszkFLyrxf0u8J7KZQJ6oJBkWYG03j27O1jrUwp29Lupe987bRiXz"
        "PAVc+EMFUEmAChPSGPz0p/kQB79poMPPAncMZhaxIg/mclYSzAOmBqypXV1AQXrUdAstMwTCj8Eqo1Z6f/7c5Qtn3v3w9TM/e4Nk"
        "yieEB4iPwZsmtRZYJNKu2tsmzIfEyeu630mvHs6N0HTyDQsnzML/7MzlDyaU75mK3bf4JUwbovSGVt/XR9Xr3isERz7t6Gnvuufa"
        "eg6+sl28crCYcJAGAgHU9M4z5JnNH5lELUouuZd1bgUOmvRaJQuD/k4n4PsutwyOFXPj+W9ePvPeOZAxgqWknFFp5XHMpidbYkYm"
        "0kY9QCkqHpmWtj03NsuI0uI5yyVVdhw12zEQhBwp/NBtTsvlmt27R0ivavGSkm5kO6safiJegiB7FGT0w0TqrjnYpszW/VuTK3da"
        "5LvTwlOg4KZ/EpFQ/dax+SvsF803RNdRG/vC5H9XwT61v6terU3MXPu7hckqurrxBV7sxitrQRwquf1mDhwwtUofyY5Xq86asaen"
        "FDNK04CvgDd8M5EXeLw8LeP82TPvnvtw+sMpmz9F9SsZBUtF24q69OLkhfLrzNhfC9Mnlq6ltHGkUMsynq6JMLG0akw+ogK0R920"
        "5+MWCuVJme5x6ocO/SBoj3bjanJNkaXI2P4SgwzpXprtxBN4wT4SOeM73vwHr756/DXKjoaJ5vgyPBG9P/ZuGSN8EBI8EhFeEAAj"
        "Pb9/yLgAEJoIIam29k7ZROUKXK1dO20GhK4PacorL+eJCqVaSWk29n/PqRjTmCyFvDirXT6BJ417XTlTca0xkNanVO7nT0mdzG5W"
        "exVvWiFcB6r8I6Q5dWJHy8es28z+78py4bowvJLZANi7GgsCZHUZc0IgEgEFYM1Qt+9n2rx35m8Q/JpsbUECcRTXwUZKmbeNVTLI"
        "p5pdEEgDWew2KQ5P99LZ21OKMyPm8IYMxRkmLZydRgEi1yPSx63DOoJlpQFHsbUCkjB/KsPesEeBZ0uy8IuGLkfiMG5JWyklLKxq"
        "T2BEHNfOXnz/zQtvKRcqxH+VTP4U8Y8G+KFcaHtkdLivUilaJp6ofxlV9GFbCQm2zaeZ8is3mljX75p4Vc6XiAxjHKzNhz0jI7Jb"
        "dllEhT03AgkYpxADJBZC1U54T27t7gUyycqkQJxeAZtOm4wKntVk4XXi9oyTHank0hydsIkmqZL2s3W05ETx1WnIcZFw4xuXPDtS"
        "0xVxt4zX2SMltj5WTl9osbgjrvLR8GwnSsK+EwDhbkW+X16xi39GVjAT3ktrrESF7/oWHtM2JTQmIVmFG4CpscsVjz9hBdiy8sfd"
        "y0nXWFyallSsqiRBbjIuq8xHxV4JBT7vwDCfUGe0E8eOBclGv+VpIEcfKyAC73b7y3LlESzFrSBlxdVyLcesDIMBvaYRwZWEvsvL"
        "GGJSQVBVHjliIQ3Wgi5bjqsyuG9LnjwE05giSNQM7r0UB5kjEPqOeAEvnb00Va9NeTrn5ZZXr8xqoaTctNIL2LBsefOjCyUBjtJt"
        "EBVMKzMaeiEpsYmFGdW/yv7CMAW3gebxUHnbGj9cHZ7DTP9jWu5uQfYKHdVl1C+Ps9v1OCUiqBmboJf8YP+UewsKJbdl0s+HIcoW"
        "f4cionJUQ5CaD4f+VYWkFEOOjSr2R2jsWDuqK8HA9yXSi9qUr5WvWSZcxCLo91Rrek2v+8orxnhbBNbslULPMJaKYLrC073avaag"
        "2xNfi3FQbuFc9XrTWwDhdblJrBzfEvTGQHefTbqK5GGFmmR6Q5yyyt6wg+VCwybTAoSolzZVnyNOR3wfqUBYBd42CZbCUQqCD740"
        "b+AQ15A2yCyUsZdpsU1lirJ26ZLmt00q4DtOVW6y19wD5kzn9WJrop19LMebmiJgPiV/1i8VzdQ0AJUhhKyBJyYBSNvU8Rfdrpx/"
        "KIvdpcvS3vRJp2kRelThuiT3fqqEjc8uLeQG45dH5YZSIijpb1RRTwZxhLUZzYN8PQN5J8gjTdIrntJ2eN51kwAWT0e3XX99dXEx"
        "jJMRn9NLmywWrgTrl4KNXhSQCqY2NYP+y29214GzqYEQtP/r/a+Yr1gdtIHfeZ1Cg7V1XxJ05CVMNSC140l8HJdF5YOmzDDG+eu6"
        "QQSNQzbg2QPP3dXrIFJGyyXtjgZCX9/HJ7AtOaeypfyMcvyQLPcx3/ZGKl9XLhKIoEswpJ0p5Hr6UHmOzrFaj/LXxbucYQJTM8Uw"
        "ToWVcNbn+ii8+dqjkZ9K6jIfWHLEGL44COLmXIGffQ4h1de/nKWxVt/svGtcK60eSlntc8YNMi8d0diEOGqTy8ob18oB53p7s0Of"
        "8q9Ncy+rSfgBcRv+UFwNh9GAN9bc9dPsHsmPrXhbcrVV0bTkcG85KuZTvh9u/tF1MjSwSM8q3pgX2beXiARPzuG9GPfa2N/0HcZx"
        "iU8i18C+VbIPumlowyjnTmsOj320EeBwHgBxys2T8rZoVxPHA4RSSGJOum8lwj3lyKoUnr8XcHkk6lY7fagJnUwHyRT46af0e2pX"
        "Wr2k4nXCAJiAFXbhdAMRFlBlphxrW0Bkh6GEe/ulBT6MBQfUoEOgxmmd0g9f34VLjeM4cQkXMCtEuRqHg17QCs92ur12HPb9BZkM"
        "6qJZuYRfR7ZG2PFLNU7hDNlGFUGAQrcjI6iRmdA2qylNvrZ8OWwzRd4wFedAycO5ZsUInksGgGQSABhVkcsSbg0zyxzS5NsfnHnL"
        "889OT56dq3h/feENb7o2fQYZasV8f46tJ5AhR+7g3Pyl6amJK5cvXnyvwVz5esU7e356pmZxhTe6GabQ5fcWe8HwPZvng+0qK46P"
        "+xho0q89k6vsrgzn9/FqmAzxNPxND7D4EMhng0ZlThJ6++uw347iC9w/tLIeeaNy2RsJFpO4/gF/4wENgtr0rCh9eWdk33fLZCjn"
        "6fJvltVOI6kChECe0Ig0VGDCOK9eO5cV9UXyix3B62QNLsLq2457MAB5Pxyejyh0SfsaaON8SWXF6lCLprR/E3bIuRR8HRbhMbl/"
        "Ev7ipm9FOQ0FoRL1ys6gOoy7K35ZdyG/ZX3uJfbC8ronlEmBC4wxKelFibSkai40E0Lj6M2colP2CiwUhallWL0GvTBGwXizZKgf"
        "UlpLRtrwcwo3UYZROS51oCpCGCUsJDpM85JhBlMZanTM9VxlwF0MkakoTQaD7iScVCu6ESINQvmm1QkBjPvRBJ1nScM/2YzjarSs"
        "pBO8sOfiOIr96zSlm6zOTUmBAORwHQmiNYzzbDa9dnij2wqTCnuww31R04upqrmKBsnZG3lT5CXh5JD7s9OB7ultY2Wb/cqIaiim"
        "qnpjM5pK9aOoC4QZrhn75Z8uAf8oozRglN+q01C+lNaYz9OvmLN1xtIRJxG2/abFWfU7K7HpaQ5Pk0jke9o/YscJZnBkKyvvLKkt"
        "jS/Htl1l73rGGbqNthvZurQj9FgSTBxJSUvPC9UuXN74/AfvvYtk9wRmV4L/LcSnTiQrQa+H2ZTo73XzhhPGRlQ9DQXE2uO5oxGa"
        "2Hxm0tvV7oCoMn4o7JAGzLOut13hrm3x++2UjwN2m8ZTm14ufqS5OEgMnyBKaWoVBdxkkE6B/PgLZcszO0NIcq7EdRtd5MTguOSm"
        "qrg4U9LQTaNZRCFOXy/i1u2VIeI3+sYX5Ku7Lyq4TgUv0VINyiqksFaOG42cUh6AmvZws3HUWEjjX4oUs4Xj1xQQpBJaASP1hAob"
        "7EyqYtBiNU9lnUorzTHziPFchdZ+vkOq6KuZS+RqACrh0xabxdKc0ekcukh0gI7QDUhj4qhEKaCPxAn99KdeOhbIlmxxb0tp1aAr"
        "1aCHnCORFbflbaKIPktAY2kPTeUkYgdYRkCHqhppNyPAjZkTmbbVEQECv60MoOo0RTeaujn5B7jjOB7Tigsk86xUfsjOMbDB36Mc"
        "rDlVkULSwYZ4oEkxFw3njhy0JV6+QCAAFIyhQoDgBQUE5LRAnVYll2uiIahsBysKT61+U5q4kuvOI8lx8mVjSxsQh5bFIY9PsxrQ"
        "6tMa4653wqvXHL2xLdC72oZ8KV/Mx5ybYHQsrfK1THvKrpvrDJpBSDJa0gvDgV+v1WqiURgZk7VkEcsGJzzI1e+lYw4wPYl4iHCd"
        "jF/vfzXJun+Vr2vb0f55Plk6GI8RGsXk0qbQoqoVpkq6uVa1infpwvtvibwh6aqttNDKBWuPuSwqAfFATHW3OM8ERdMfY5MbO84+"
        "4iTUkr1KLql4aJiMMWiWTcIgbnUm4xBAs7vUn5hC8zXrKCiKgQOrTWAn2d5YM1JjHm2LigZueWT591w/VVVTPJU7TKfFucezpsww"
        "296Zs+9UtOnReKC5yYuadi4qszNPhe/OS81lnI2tkFd20oIhaRFOiedM8mgDOPyc0CKuoGKSHD2mMIlcFxBozyUenJq3WZfex41U"
        "Mq6dcSFQlB9BObT9gtPOMsddJcC/dJGh6o0LZ97yXg+SEG+mlNTg87BiXxqmez06BYujrbrKfdi4SGpy5OdmL87iVJXEgP2lK3iJ"
        "MykXlE2qZ0uPnaDfpiRgveqH/Lm6AFgWGhGaVA+R6xwsDzVGZwQNT6qYddF4seC+lPUcTlepyYDtBkKXtGtw9m3aCaC01ksiSFGE"
        "4Rzhtmq7GywpH+tBECfhG/DAHUhanSFVShhjhTPMfVrtR2u+NlDxymhZEuOvkVzPuF3+Zx7QZSCMLrwdwWQBdblxWLBdPqTRBUSS"
        "rfwUKAe5eChZBbEoLotyIz9kF3pVTzCb4eZCH8SEbpvSz7Cq2+reCRQUb2QGqThacFJIMuhcunzx9XMfvnnhDSRr64tALZqs8KMQ"
        "gAtt49O1p5LCqGuuHba2JN06r8NtbeWPsy6rM/jrf/vBuXkYHsPoXiarVFNby3X4E0mmlHrrU7wsDZNm/h9qlekfbv5TrTIL3Vcy"
        "OQEEsW0RorTvmlK/wr6EORok3K9QSHWGO7B+1Hyv2mBkaJj8M5eJ3zn+w2Jm9GGoiAvxTA2SyzrVpyT91A5C/LVsWTZyNPqwKJrc"
        "xdWsM3jJHJ9SCBkZKs3gwJRhtpQT6iJlOiGOZ1axPDaPMVVTNoJfWDme7JM39Vk1uEvaPXZE47RjSAEseY44dfzE1Z38ermZqv6H"
        "QMJ5FRyCtqvLFm7bhSWVD+F3RuejKgyKrwZJQJbaCbdP87q0rXA6vjFVFe40ZTay1Lj5bBVybthSxRFkpM5xQzidcnlrvopIPVM8"
        "4dGmkpZqR6isDHo9BSEZDKIcxXJJegEelUyzkpoKzQa+PgXtZUVSDIux6srv75RTtF9TWANMBdnhKzbq1uaLrxx7CC1mAQjRZXR7"
        "RPqSExblZRGwpfCUZIWbkvq3utjt9eYxjBiv3ouAWUtN+6fLKFwAK1mrmIjkihWNrEkcdm4hBi1NE3ops8ZFTSQHI4ys8C3FiTpo"
        "GsgviHRXN4XwVryw36p46xVvo+KhS/zoGoU3WDxoQ3P8hG2JK10cJA5Ln+LhiY7lYdHXV+Nk6NMcGOzp2g+Bep1pLcsS+DYusgFI"
        "GX9AgsB7STYhMvIg8lrYGJI7e828Nqzl8g8FMh1NRCU8sqU7Tm6Tj5kAV8qnMvyX0XmXlCCkvLH2SI7ZNWK+sU7R+Fe71yq4XCRG"
        "hkC/4nXL3k+RSsN/on1F6xRI8f5iV3FmtCfVwWrS8fU0YSexRcWbRmlQGvJWveL4wiRhv01Az80HVQ0TFB0xqHbwH4KPGn5ax382"
        "tAM69wQUdaWbhACfPZ9mYweAwply0jr7jKtsbvP9QKw8sKpOkPhBFTPOCidiRy1EZCeFd1Nv8guSQk5zpACfH158x3o9CTFE1kTz"
        "hxPTFQ/6wA6FVT1tfq5Wq/QLWQH1OKidaGThquxNAMSVyb0GJW8T9EVjRsupbmC68EvUDn+W5L4zv7pCNoxWFQTQ1Vbo+4nK6QOH"
        "592AgyhbPC/Dar/hwDFgleUGDq2+9qJk6DaBWVurrzBwYKrzFvu+LC8kDYEYdhyCP/gjXnura/UU5vsePMdp6/2UxUzaTzEnGAMj"
        "msQapg1uhOpMBcNy9e97Kuk+ivpu7mRLEXbfrmnNOiF2G99x8uow6fuHukripEtJG39LKxHGPYtkqnxiuTiNuARLPrsiUUUKyZ9X"
        "31VCF/TLUs+MjxYc1LJcFvF+srDaPKL9IsyGwu2F999qeCpCQvJq4JIlo4rcbCK7T7jEr0SR4V6waIwc/TJweMzIslMv0GvO4qPk"
        "NOE+blGVqdscZqunGQ+HGj/nodtZB8eqNIVLguZ/1u0Pj5+J42DDv1pbn5kFYF+fBcTThdsqG8D4sHzNQaRL0VB6EFzk+7El9eqB"
        "0BIdDjFzJ5Bdn/n+WBStFXMZ2aSvJXJ/YJmCBwqUEdvAzNVXFICr4Y0w3vDRFeQjemVBtbr60TXMiOa1emEQq/GR4sfi3IVpvMSo"
        "46ys8MS9NBq/BPdZuUggLFRwXItd4eawU2U8JCYYmZ4RmWnsnlFKePRmgh4TfgA4g3EavIMGKYZCVuiJO8EuSwE6X/otTFPJ2cB3"
        "VM2PPaukveM3WjGZpVjpqDy/lblbh84Jm8/5ZJ/9SVU/QykD/ecdCZXuNSfCVcU1OfKC4vIeGTjuOASjYmJ6zjupYOgiT3r+FEiy"
        "V5AZMDc2DtayYH0F2kHfL3tThRwJvGf4EaTXUwQ57BOD4Oh38f252ZmZ6dlX5+pl79SpU159zuIVsA/gKaDxDfjROy4PyNmXHnJL"
        "cTzjuMDLNF295DlrydM1+RJHq/22b0vxk9Z006u/FLDpgFZexRod/qbHTRs83gju9YcVZHPYv0ZQTAPfJra0wQT93PtnP2TIAj6V"
        "8kpuNDzahrhT9n7i+ecBCGFbYX3IJTa8K8DGNvDJyJ7TZVe2Y05UTVSDMOumC0QLgOxvdWFACuRA5S+6RUvYrKrCLPkJVa7JZ38C"
        "ECe1qMoHqxXIn2IApko8jsl3H2NinYJwroqOhd4lpKyHkQBLvdaWwN7FxUXONn2WCvr4sDPnYY+WKM9ZqkwJOnmskaQSAFeI/lH9"
        "YQ92GlGU4CXBtzEl9lgSyz6QCUBrb8HDLhr4WcahgfAVbIw869moF8XzqMuAX0sv1hfnFkP0xstrUJ3FJuF0MD1Tz29SxwbTiwuv"
        "zdaYqV5y5C98oSnPLMFLTyrv4s255h23w+udpOe/tElAN/MqAt30XG3kvVr7CUjS0zUAPfqpPo0/zdZGPymLFL5UXQiXuv1LcH9Q"
        "ylyqBnGLr/Cr1BamxG/O1vEroJcZ1RkNMzVDM3+1rJbjawS9lBI54eqXqFXE6p96fbDuJRvJMFyZWO2WnHVj5F19qgl/T3jn8Q8i"
        "mpmy9PkBgUSB97euc1irT03PzM5hyOuZ18++ce5NgCCY7YYFKd2VJQIUTGa5EiyFbwTDwD4Lyitqmm96Hw3CpQpAv3H4ATQA7PLl"
        "pYXAh96qC+Tozq9XKFjzYxNviOhYWyKxqyrysO+KNpp/znFRui0KYRVjSSjgpc1UByNv/6vU9UOSosmXRbyuW1vw0SBLBrBnOyj7"
        "7cHSn4V8Pxrk4d638/BcPhbGgRELZzDwR4M0AsZNsdBvzUK05xHPagRq6YdSyp/HDRUiIvlcsFxLRasRiVUwaVPvWSVfKekX2neM"
        "k28vIO2t3tmzvWBlELYNnT2PVzV726f5ttP7LqEF8KenTDqnZmfTgAki0Uf5kMm9ubB5vGYBZOY8rlqbnYKOhY/Kz7f51/TekzGm"
        "sERwsRmqwS4UXxElIrPEd+Ty7ZhHnrAxkAUr21Yiypi2xSkeEt2Qa16fpQh3fk0sQadE8CnnqKHrml1vKxVD6i2QQvVjK/Z4dEyf"
        "6zI6qvnMyfoLmSCZBbL6T83UoKc6Sq/WLVtYTSir2jq/vM7pVTCov3qcEqhWCiTMknIJVz2heO70FC3DuOtVTF1+XSdzPXP2He/i"
        "O4CW8IcJD1sZ73KtEMBSA8ujhrKsv7R5uQqyfCbqB3V5Pv7YJ9e15QXf4uO4Cbx7hX6MOyNH04evkcCve63jK48Pbr20iZviXy6P"
        "0KkRgBw+lVXw0nX0vxPM+nZ1ceC+TupE/GHMbN82szWITyb78UubH6en+fb4ab6tp/l2eprkfwArB3FH6zOu0/er1jNku69leudg"
        "IklGZPxdt0ojnbSmTVECVAeQ/DC3PMD0Hi2sjUgfmK/wfBgMZHEEAlwySNr00CcmGb7ei1rLViNNiSjxzuriOwsS46XimRpezp2k"
        "HLAwGTZpP1FZYqQYGCXyobna3cMsCLXJ7vvj8U5Zgs9Tzifp2lcpN/KFYX8e41EsU91Lvq7fm7XgRYNQqnmJszh0cAYY1HQPqmBt"
        "fg+XqHao6YEqdmabJqFKM4tYJcdkaM0mWY0XA6oxVloA1iMhB3I30gN25iwb4M5yIYJeGDdsm4oOkuFiupIXDYQJzpBeGJ45Jukl"
        "02BjYvnUMqOpaseTqTLIx0ztNulWlVGSDlEYSnnBHdyp4na9iT6dr4ed4EYXkL8Owpbozwds5aE64DmFX5zKSRVTjAilKrpEt5RR"
        "jKG2aulQWnpH8QQy20yJ69dInS+5LTJNfDtzhVYqD3Pc4lawYN0b4k6+pLOsUR07X2mjqDxdA3gKrk0HEhR+gYdBr+FNM9fQAHEE"
        "OTNJ5DXPINTwFCyNVIxisNruQmdSA2gQh8CBnF2NY5DEPggW9A9J2Ft8nYFP91UK18kDDyvJ8bP5te6w1en2gdMpiXteSQ0k1cY/"
        "2BiE0kOS06parfrWhgNB37QPYFSuOFouiZzWDU5X05DiY7wB+QNPtDpBfyksuanrRVuMumI3tbHrlmHhNZ1X5LGkmBKFJsMsSNHK"
        "KAxC0M8S44gp5mcVQSUl5x+peHq7tBf1aqdD5agpqtOSUxSPXrfvGYdx77JMr2WOPapkcVsksXu0untaAWu5RXPFRH+8d7NtXM01"
        "B2s74m9MIUjbIJsMdSo0OyGlpDW2GJ6mavCdKqyQW4CtykXDVQXdnCqGVKvQdTU4rNwgJi87YiHDCh64PrqjFjTMM3TaR4BKlaFV"
        "szE0BRtJlNgc2ZaDqMcZU/HlvPo58PtpxCtUDRNDik6f9q5eQwUhlo4J++3QRAtiUmvyHOH07arCbII1mEwdSZpb05SSFE8GwlFY"
        "B+Tiwkdha+hMiuGMW1AOSR2JzIrykXIP+UdyclKVoZ3D3Gp4/Kqq4rHNWdTvq/zC7Ku5o1Nf7JgkjeIEmRUVd8hv6LZk5LgtdI/z"
        "wruFVt0MPr4pIFs2TglfMVg2sgl+dtxU626pVnEw4NjKvDpu2jWTqlVa+unHxtoTs3DLe44HTpVR1aljhUedmSA1BDmZ0NmiD7YF"
        "+RRUJAUZNA7ESgAIkcgC+odAetmUCOCzp3+v6PgX6+F5O+qdJ2Gg0085JApkUlGKoVsEiByqhSNzfPftcsnaMUVYIfapz0EyVpIV"
        "94qnCDW6qKRRD/G1mORfB7gLS64Njo+c/PWKCPCGw03YpfJqWypJBiZxNQ41rBOxvfmJxeNcjJaXuxWGY2XRlkOVcpKpIpNPODoB"
        "+Km75Ne75+RY4qUokHWo2HYe9KZK3W4ds8sHu9Vu7fAGLcQCG6uLBVL++OfAtDnBFYU0UcXO0ehA+daBW6dAIKn0nqn+GxtvG3bs"
        "MT5Ucj9cR+R0ed1MkWDxliyi2V8ettqSjilMzRWnkqkavKcH2VMOcZ6vRIOci5Byqj4qTJeVO5XUKCYf7m3tCashtZIBlMMgxCz3"
        "aKsr5XhiKXJnnEnzyqDqeEdxD9Cu9+xNRyxXw/HbSQm1zt7JMFIhVgcWXVwdDlbHeWlJ7NQ6IDwDnPMRyJPaDE0G4TUkrOSik/iE"
        "SDn5RKZWKZexgDFFeLH2IZd5S9cpSxV/9a2ysVbyVylgkg3YEJPrHdowgrDHSqde1gnvHDDGixa7Lm4qCqZ0GPCYIDHxhZNYl9yK"
        "3vmFIjPI5dmfxKyRDjlwbjoI3D6t8SmhQzi6sJ8A6zBZTsXMpEnKmLt4xLvHjikuBbBpg6lAnNXB0BJ2WLLYsTGPEmAcolGlGJSv"
        "i9FdgQzjt2iRWIZPoLCcsyyW67d11SfZh2ZaBMo9JUuo2lF1QIhKGhi1Du+Y5TAsKR/TaNokPHOrcG+llRif66rUzl6U88P+NOmR"
        "7L63VElpuYyVsVS7KplWlRMh1dIhDUV1ECXD91hOQ1ayxf7BExjaS7LtU8kSl1/r3cCrvFj9KAGKSAEDLJhky59L5kKVbTO3Y1pB"
        "J+z1UK3BAXv4AdnQkff31OnIyq5Y1AcmypWpzIdYSaNWYew4jDc+0F/fDLo98fmUsr3rQ+WnEq55mBKkrH469zcffPjOub9FTEm2"
        "FOw5bokEUKqXcpPZOHlSCoC9cYhArpkzp0BOHqTtZCDNyiePLuDoV4khNxWqMmmJjKLyd/2eMBZfs9dihEWu+5VXeFebSrWBW0Zh"
        "0ej5ia+pCNQ0nPmbqNXBsStkkAI5Eaj0AH4BcRZfpnigEadqwFlXo7i71O2bUGnX42pTkT6aQTuEEw+xXAuy/gkMFqJVtkCHjooj"
        "HGpaE0nWLMusswGuotPIC1tOmE6g3CHqPxCRQpk8PU4tiH/HjThdlY3gwFZYS8kWXHjbVyh8VRm4ccyVakwO42rtGLtOz05X/RVY"
        "WGpP6Cc3Bp570QFYJRaESjp+NA9YGynJG0jdS5vQiRIS86TCZ7vXeT6oABMXNYQf1mqsCMXVUWH2lGKYfJCEVFaGtQo4u7Qigyf+"
        "5+gyikde7aM9JGzz0DrljOCAsqrpwlZGUXhQS5xKOcOIzRKIUbCwfR9xRzBx76ZTXUgGqXDBYRxFW+aIRcU3HO8/jdeceiscOfko"
        "I18gEed5YojWXhEenjiVQWZV0TVpRSfF33yGVBm4PCuU4wH5I7nEmoIpAH0we4diG0qT0Ncfy3l6LwMhm4wYCMQcBVd7EOscLZe6"
        "62HvMt4wBMN6XlqaIynZ4URiV8PuKsWJgj3AOtmS/4K1gDfR3N3wmJFAnkgzad9SFbHPmGar2gWZxGVpbf5K0G/j/DbwC7NCNCvm"
        "RwEcgC8CPJT55UK7Qbu1Eqy/aQwCczWThRB+ITVLw/YEYc5fShq8jBtbpj5Y95LXVEoccFtVONbo4l3Smq9Q1tpMosSOa5jnBLjn"
        "pybBm6CGQXN+RhF9mFScn43DjXIX1bUNlfa1XkkynrjWXXT4DYt0mU5gkxPCf1IWzeEC9kzCaEeIyNgCOF3m4baA/R2qSudcWx3j"
        "phIFWJuGQZHA1GYz+WTFix2Bdy7wkZJqt0keRsHYKfKn46SznRWobIgP3lNOtzuklnGtg1LmQ2HvZ7tFuEUOQLnaF2FTA2eIVnLo"
        "wAtCB6jcQpYMpOm4SY2luDGgcZwBy2Rzx0JQmG5EN5QrE5fL6RLccZU4HCZHfaB0NBPnKek929nn3f6NaDl0Mqnk/W6SXhXwA0/I"
        "4fmxq74RJ6tPmQCJA6ybqBETdhm+gVJJqZQKyDOoPO/iZYTnqlAqE7YHLHl5Y3LV2HDop0XCO+SatKtNTHYuRAK1hwe3rWxcpYLl"
        "59/GNM1Nm+CUV29q8+xdKxaOjL07PdJ2yeBfy9xoITa73oc6buRhMpi0CGPKS6MM5ji4e/AlI9Es71NjxsRPp6csvBQk/9lXggbV"
        "0G8XwsmV/DwRQWNt2yhUAdixxqlTeyIlZzjCnwCW0xOxL1XKBiUgzXnrD+OI2fxxXad/BcTh1v3TYx3Ofwq2cdAaMpu+w246o9Du"
        "v+SjtJFb+wu+HONrXwIGTWkrnhdalXNvHgJwLnzDVGNL6Rbz1Dv5iqBUyddDFPp2qVbGcSglfp3PPeRqtv4Cajggx/9bGXAMQ60y"
        "hyjbpWPLt8KOC9QfqoqAVi3uWKpFVMZicdrL58688d65cpVq8aTgT6cWE9uo5m9pXQd3mQa7ZlHPZyaUIJGEsEtxBCx1EsUV2ajJ"
        "c+2lsNzQTrhOkp09+YeTYhg+IKXNIGXWCeKSUTrxJPEqGTSJ30XssYD2TvRKNSZjAKtJCqRl7+E7Kt2hC5Kk0hO7AGIzgZJ/qI/J"
        "uJLiLLIqdq75wtkwiSMPgzb6prQwUqqXY+5WJTS5oWWX7AVYE8zKDMUPUo6ypcKDsJyT3KC5WI3kpwZGDVhRbyCWsWV5hPmLgzbm"
        "GUMUxW/7KlKYZPVmM53TcdMTL/s28Cx2Rk56mzpMbQ2Mh221mKCj66iAZoQ2G66BoJIcpndLnHs4i8NOpmyAm79oZ/9hWne/J9E6"
        "CIrk3sa1uXbZ1umk0nemgEFSptqYB0I9wQcVaNSLyE0YkFPHXSVq1DqLUuEVoOOmq+KedmvByiDpTiYzDXHMKBzDby2YxJJHaasE"
        "KpHI4xaOrOfjy46dxuChhuyfqj95heNfO+nnLKPCnjT4rbQ/Ab2S8SfgBLskdf1apYAwHGBOWi3fKSK1k0LMFU0jKhmtSUVTCjv+"
        "+ImplMjxVpjEVjlwYMYgcSlhg9p2Tuqf/ccVFre0fWGP4NqhEUwK0rm6x1YyEmvzNqHKrxSptHajkv1ZlYGXKlYcIP1Ecj/QZzcZ"
        "kQN3dtE09KoRsMAsDZQrGd2lk59X18gzBD50OCsJgr/Kpax9cjBjDrZVHzpZGWyxG9OtfEG9xC7vi13lhUtgmnMjBbTP9LsrpMrl"
        "bAfqKpmCDJwOMhhgLmaVy1kESRrb4rCNq0/GPwKZbVjeCJhK7VEkjOcRKnwZ/jLrK62ZGKcnOMJMqj59oBRzsEMlHreJOH6S59Gx"
        "aRJ/wNGNqt4y8yjsPkl+W49MFT3JLG8YIidm1/MxhnT52YMrXFkTPp0vNygNnH1rtHKAOSxm0mBcRbFF8SCsHntNYhDRbfL0/ZLr"
        "492kHNJP6LL5339dV7KNWfAXmS3AknfoVlVT+fLvsUWQyMeWujHiE0Y1AtE4JopLrG5ssB7VlTltRfnD4dXnamX22D2f31AUcNBy"
        "6rg2UbUwbgnb30ALCmwch8PqYDB8pqPBOl3MBqHfhd/fsShD3n3UeSetqGXdHd26SV4bXl28fPL9POY2ITqhMpZfZj9AH7hDjoiP"
        "Oep9HfO8xfBHvp3gb6/Av2v8bINbbKhvJ/gbtujY4g7lKX/HbwFItgAmhRFLVdtLQSNcgWWqQ/ULjseVpAbSSVlVAZSqlQzPnsUW"
        "/IKdxTIXoxC9EYijElVtWsd6cN53snNgxJalh6Wjhpl5Ex5u+xTFQdIZwINymUK7ss034NeO3Ryzd3SwuVxayUxh5zIdvgnU6404"
        "WPLXMWIM/rdeh7/wv8U4DIuxN05+vU4lMXBsfEmmCLCwYX7Y0D907Pwl69AAXp/wcNQ2koEN/LZRU8gUR0c0j4ALUHvCq7uMzroO"
        "gwToXKdp47bYT3ExG3U5CHoaLCR+e11OwjzZcLXDawiExxEEO/zpdOZ81jNHsMHx5NaTtTIxJ9aTDtI8LHk6cmLMdIiZ3jTrHX27"
        "7QXYN9Fehn0jK169IrtnbfxRYNJscJtuLMa0rddgyvDPBIIS7nJ7Q/20gT9t4E+dQyF6/UiAvHFU+F2JboQUtA2Ypt1ex382xoOs"
        "nl21Wo0ruXNklETdmbkChiqaLSMoGNmeNeArLPvhTvfnUbSip9uNTYZAG8hlhrHINBmPA4s6prQiqay3Gv1hfguFGEVju23Fx7bw"
        "pA0eJvTR2vAszIvPmg6YxtVlOHn89xVciedsS2yTClMkyCKhOr5BeGCeL6tUCAHvPyTq/9BB4vsPzQGmCACfxLIN85a11C0iniLf"
        "MdpCbbLBISJWxeLk5w2LaEgNO/ITqtjz21K+nOLrbVIeIwtz5fuvzxeel+9WJy0L65/DTtnckVZ12Y53dtS58Zdizyabvu3lUze9"
        "6qolOh0V5MbySa6IYPjxuJK6plbK/7iY49f4888D4pVlRQGel9GREGaFkcQEykpdSiQPXQNmRHLlLdvkCH4G4FyGC5FCws0MEjae"
        "C5uGeHEfa5rIdtwfOorI2um8/8/yFeKakA2B+EJEOBZYLYkn7648dJKA5ueQ9G0xJ1fYFWuBJ7P4lmXqTCVrSy48hG7Q/E/agKuX"
        "gXtitaLgEdpU1O7jbp3OEXJJhtPlrO+NQ1H5avKdAj+xbFjl58d09JwYZN6ev/g+Z1f2UxWXqrwGqS3Tp5jWJoM3LudqjKn94FLh"
        "P2v4T+eaZLN6f3VlIYyr3eTNbr87DMmaqQ8ajTVWMJ5FFI10a198fc1LOreOgoqSRceZDmHAtewtzGfk/TeyZK2PKvhnY+T98Itf"
        "oRjNt40rsPBFG6FAiI2WR/QvaRvqHJJfb4hrjqnao2OjDxvQz2LCiqdP8DEZk17ySytRW9eOHz3bxUQw6hb9zj58SVyFYrkj0O7v"
        "iBrzNimenhgTwT0KdiWFl2TCQ9p1h7Q7XCvgKdfSrnqJSg1Elgayp3yTZTtwC1uUGKji+RGAQLShHFpJx/FLJ8rNyGlBtz8klqcF"
        "sAL3BF6klwE7r6GHC4gZnIMG8+Fkj99lRyNG7+uAKRPmQiNG7hv8ZI3w/Rp/6dAXdHhJqBc3BU6MuThqFfy/6uxsuWSaWEmAcIog"
        "G6R+wCE7av4osxAyzHawQalSO+77uII1+q2FOHedGWr1ejKMo+VQTZKBWycvQmBUmY6wz163H5IOFFOQNPXbepg6T7WO+zKBuBsn"
        "O2Vx+J0kL5UMY346lZe9WnVOcXAEIZg8bZsTZt+h0tIAmgyDqsCCrdm0Hc2xsCOaZjgFYF4+IjeI8WoHN2/jGroAXr2KqqdrFe+q"
        "2j76LEdhP6fv18r2jndwjzsJk6/Ohv0FocTOQcrhbycLsIqnUMX1LAa4LsfPsHx9rlYDjIDfRnZipetWlsY1yqu1EgbJahxSFiUa"
        "vSw6Ijg3ACE6W+r0FW/OmifJy7hW+B81nvFOITCeJmCkpJ0zKJRJk5lDLsCr5ZILpBUYAkZfwxmUm0UHJk/N5AHgYbRZfBv+4rwt"
        "Jvxf0Svp4ItJwka7xLBKdh/GKw3PigA1xM8KEHLwTCWFsqreMJqPW+hCBvw86SpHR9RsEsrinT1/5v033j334aW/QYxUa5oMo5Qq"
        "kGvocazPfaGud8luyIaFXTPvnYrNKUsxFGsq+zuyLf+eedNiivYoKzNq9AcNbzPotzpwQUyNbqkYv6dyKOJlowAePR+fiAJj/HvE"
        "+6sI5tZqnKCjhxg8kNDjFvZ0bnyz5KNvolXGK+6H8RmSdAcV7DeXuCse3r73i3B0i+reIx7G+12Xv/C9Lt/reM+Nt6BWg6BiccIT"
        "KX4RaQXJ7qhKxOUBD2M13eCmBK4b1LSjm5aF6mtWmve/wUw19++j0mpxvcyjEPvMvfEPG/xDBx3RecMbOCXkMmA4wO39tSSciMME"
        "+EzC7/0wWdPfR023Ng/v1n/dfdphe4XFR6SLzyCeV7CVuYAcQf/nXkIKLL8UxpfW/XJGQ8+qgJwgU7FAcWIF+8Kx3dbpwoXQYDgM"
        "Wh1dx691o8Jzr2BAFmbBwH9kRpJ+HBNXxZyC1pE9B6TsDh3VOurp1V5oxXqKQ0ZQLSNAZp8D4JyGPkRLyJAghCPqXVzUmnyDr14m"
        "D0W1gcC7SwaqGzmhDoOoi8VJUwVM0/nGhz7mukVpYSkcOvnsB6nYa51HMnvtLy5qZwHZuxapUxnG2d5f0TerVeVPrHxueC8gJR6l"
        "uW82MIh1ATtDNaDqaoBTZnMxP1b5TpQhG3YkwVpktAUqBjKsyp5caOtgkfGbh50fsnnFO0bPcD/IwRgmhIS1yhjC3sYlzmZvbeVp"
        "1er0ac+XjVCtcDNKNC9EJa04SpJO0MWygk5kiM4lSP71MIkqHwYq9Gx7AP3E54Eyn/11w6R4lx+Uuj6sJmgNeyfcKKePjdrh9GAg"
        "rbjl8ak7QJj0TfVsvqf7cvvNTnqg5ztwp2rNzhxEH+gRBmbA36Md/eqgVPEsw7DGCOPeXeuEYS8fYPKuWOwCDMBnHGKHb4SLwWpP"
        "t8V521rlECOChsHfeic8lYluos4XcIQe+YMgSbr6VqiYKLYgEz7nmGl2m1F5cHS+lieZYEcu6Wz7IYa9+VbQc+3+uED20YBlvo7y"
        "Rbe/dLaHOWAvS6U9i8zGZCSJhRE+bfQwpJiLtRH1/eD9tIJdW+mVByRrIKQQu+sEKZkhTntp8zpeHiBAJaXW45lTFXg8zioGRIJY"
        "m/ilCLjgHDfwTcJAJ629sHIBRus6O9nr0TrMasyWQAeCGnrhopSVjfnzBPZEH0HCuN60mg6jgWqJH7khfKJ20umaiI2ymfy62JxJ"
        "aqaPTSdHMDZJpQEW0YD86y2xWY9Qsfqltq46gLa7ok900kmjbZ16mXot6hg4wSkCY3Rou0yY7OJCEsY34NYJPJSrET/xrY1HDyEk"
        "6TyNd6OlD7I11UzutlgFUtoaLWUYJPzIrB8ZAYkVxLTSqJQlWF4miuzY/VLVZpXereI5DiGkqANQBejoLm446WeshI6He7cY/5V0"
        "QIRZv6XClO3IRGRyGM4RPFTgzGZqNZ0Ly9v/DrVPnBhY5edR5RlslQFXa+IgMpJM4GBTrFqCgmaK3UJVe+rKOSrwsAp3FVaDfNIy"
        "nZV68rf4BPCISW6r4FIffkVn8lOdVzG5AoJgTgHchR7l/ytV8vP/iQsu4VsW29C644qKD8d48fiSR4zTCvzwH39QKRYMoqYilNrm"
        "xY7GzpHha892KUd+lqeGd3VRvGe7ZcbvwtlQfh3GX/wZi9EPWjfkUesGAiTVlLus9OVci3bw190QNR6bXkI5aSNOUBtxhtr2AHi/"
        "Op7A4HKwyHleEW4S7YEj4SK6VLrlSUzecA2P0nR9hkvdAbB6Qqa0HdKAipHMIhN29kYjlipHe4POOX1hbrZE5Z0tStrvv56RptpO"
        "iN5G2eiqqZna919jmljs4LU5+PIaZhMfZ7+rsGv+jhVmknK2gq/lMbYLcxhixTgt9m/+hkhJWaBPsfpbrKtiC5vSVrApy8Foxlha"
        "BavxYLSv1U633Q77dkUwgA5drdtKaEvUSjFTRB90Xk0FDfmeefiqck/Fz1LS0KggrIxQwWDQ27AK8tlzdOg3uW2nBsJZ5C5N4VYq"
        "msEjmMsum56alLPAowe7ChXWpkDW0eKOtohluOKEdrY6Re3O23Gdaur4M1NgDHdrkakVnwk/QA87KKiYhtisaTfCJnaRCGQY8Odc"
        "hqEATPkS2rZerpDI31sdNz7Iwgh2dcktnXxDR3Vw2fRtnWotpdTAi8joKcdeaKZrG1tbeCtwprTXk2x3RaSGoEx6fVrGy15S5ksT"
        "Uf5nshbQutQvBFUGNRrjCMLDKE/xysXici0VLaWq7WL+/PmVKBpigs6/Wg163SFOoNSBszLFHaElcgWUbV/5ZsNOE7trZqJWUjEz"
        "dwx5KaZuoEhmjqXHAsn6jAChLk3ZzePRNV/h3KYUPzBA3Y3wAz5Re98m97S/VdzQCfkckQMVf064QojNDeS8sGG9oDOTWv9JYVDN"
        "LsQKnxnMazEYZoBJuH3SK1513A28NcNg4UK/Ha6zc8EgV57M8BmbKaLL0ihu7cW8HMg2euS0DdT2LGHAQ9qrwEN8oSDrcXY22QER"
        "wttAEVYwvUx2hcvhRlZDNRZ9c7YO5TVeOofCOmW8yBGfc+dj54uwO0pawSA8Uk8qBazTldqKn/7Uo16rlI0qudIddvzSmTiO1kpl"
        "pcsukvSFTlCmEKXEQAkfne/qdpOr5Ae3cY1QCnX+LkiJDe/qRJuV6PTsMof+X7Wf/WzQIA37RFs9eQP2n5+1r3mjqzT5azyYOV6t"
        "y9HwzzOQlLJ5u3C19Aoca+kk/jNRulaV3MAJb7reCzOG1nHoMazjmcDE5BOo66irGBTDZWu/eDaCfCvxxffcapdOIXtyyPj3PDd0"
        "lbkMf7hLVUiBmSPNFqNRJ1HaPa8+l/FUB+56V1d4J98MLvPD5Ii8sGQsXSFof0sF1AzDARfnCVVtS6P5gJNKSDjBOHXguBM4gwTx"
        "NzoMAfJtw992x2iyoRkT4HNktjtJLyCVwJeQHuGLSOnx5a5yc6LgQe1XmPLi87//eroCOzJHaT+ElaUIKiamJhSbY/FY0smEZnnk"
        "2vZtA3qaVluj3c8kJR83fSxNnYyo4XrA3ueEM9a8n8DSCU5q7NEL3zvmO/l68e/k5tWxHp7AEiCYWa/TBerrr3mn8OnL3pS4BmNr"
        "+fYCjeqXXR/lvlMoC0/A8jgjzhp9qPpOBbF2x2nV4VZpRbtvwwJWIfn7v8+v4tRfwwHKlmqxZTF7feKtWjar1ydWr6UZvf5a0zTA"
        "n10lcmu4nlcgSk14uH4EboTbGV4kiZ0qs0r7I0sRxSeBb6vpMZEkyK2xZx3OuCNT7b7ySsqItumlule+ayYs1iPJUuJ0TRJ8yeuC"
        "DGfa0MQWNwCRKF4uuwwmGaZuFbixSTCW5C+m+yBdueGL4pJqyfgUK4vDWeZg8eZ8jK5AXEA5W6Or3JCyZeiI99aln03IeFzUhUNp"
        "sOTeJ9ThE7IJblHZnR1sXqF92soG4OZE27K2mBLk2MUExgTcknLDLc3JyJCKfmLJDBxG54v0pG4lIdJylRQPtCVK67DG0MkaN455"
        "Uh5Yi92hJFim6qGIyxuZ3JYwc11+PBtQylULhYrYTlme/+blM++dw/4RzMp2odBMnTgCDqvwkbL/y6TweI+ZxPX1ucZrKgvwD5/9"
        "aqYGmHZmBnCaVdeU4uPnL13gJL4MOVQ87uCXynVQR/AdViC7QZWvkdUgMPsWw/npADiW+65TvrFi+U7vcdoIctpG928rAYAek5d5"
        "h+ra7aqqNel0rDj+WYyMMvkXmZKr/McmLN5zvaiZ6H7pZFOk6CrjpU21AD5lJRiGqqu8AWI4L3N6xf/X5IK204gcunmej1JaRSUj"
        "uU9bt2smbDn2lXMiQGHisvlNOymtZK6UyEJcii5OTtNdBGgfd2CpKpcFddElQ/ov2acLb+lDvMUHtyo0ANrbVI6TPRXkKMnKdUZz"
        "rkqIHfj4DiZqlBSYFKNH5/6Io/7U4Wt+jBLFIud1n/79lrHgnqfidDF1QWpxVPRXnSpfNwfsGUEoeFY4QsOXeqD2z/5Oy6Wskmoh"
        "xA9p7ssqDw8Exgzh9oWUU6hm2O0Bc4ihfCaEDx/6N7Cy1By6jdTnmrqqgqPvZIWuBr57jPM4aHlbZUDAlOCqgpochE69zOjti4Yb"
        "0ZlQPO7IVGpIuWzQKL497tR/T5S2pV5V9YQxHg5jF4piBtCl3s5tgY6B39l3gi8+XjBGo8AIBUsJxmMeDQsRaocpJZQUKHMnOYUU"
        "Hgwx3jT7Z38aRINnuxJ1oVWxjuNtjtK54GJnfMxBlI9ZlajDFDWrQTuRxxtUspGwyjRAG69oqIpXpyPwQbz4XV7CJH2vKJW6KYdt"
        "HYIo0uSu7SnjAS607KjBSMygmFf0OsBIV7Jf0eM2erxEq0NtpitzTeucFsp6lxjlH4EYMKT41+JSr+hnFp96XrHaiuIXlTCVZKXM"
        "ClAvz1/MdDRGbWlM3KJPh8lupgvwsbKw02AlmuXOgy7gbD2xncFVkEkiUS0oynEsCwp0bLhFsY6NtRUOp1SBlPgX21ypkKSDBQbR"
        "gDhIpRLhkVF+hgtTcgUXR9t5BTWca3iO8Ffx3+21vLLHkkSQVZ/lJo9f1Kojrbg/0p1eQZ+PtTLVS2vyaqhiLwqu9MyqKmX4L0XO"
        "JRSdimW8d/ZnzOj6gGcH65hy4Q6bTPaUlyUDPNyYB0SznuDlqKSZOSKPjFFvqpe+QjRIt+Nuum4lXv7931LT77/GG2numq7hYK7c"
        "t3Y4x1Ma9/Mcv7d7Sin90KT4xJAulKlpVZLN547F2NDWEJdCSu3PYFu+IiFZOyI4cUUAK0yTQEpFmXTBCS46b351REkfOjnB1xNe"
        "OIF3EiNe6H7SjScE/uH82TPvnvtw+sOpsgZEVtPicS/IcbMeFg97oaOewMVZ4GuzIJfGUifZ8IsqSLtOyBoV9TzlEYxdMVWxyYLC"
        "DwGYzzfxgr1ykl6YgB9ZJ883DA0cLOhKHJb0QCoR7n/Su9LEi0k9oG4fbRTcQ8eyiOD/EP3kafLtn/KqD68dTYI2ykGjB8po9As0"
        "QnoYI4C3qyQjt8mNily8EN20GdMglnFeVtGd20THt4vYXZNRzoplEeWbnwZaoWrqLmo/aMwwtSclfLSosMccSsUwRa7g5tT3OmZX"
        "gkBw7UfDcB6/nKYduBQNVgc+bogcA0AzWzcdh4Kc6qqKhWp414GdmHxpMxldt1G9yXZCl+C0/siBQ/xxw3yUYDH6LPFiyLaURty1"
        "wuPcGyxEs51wJ3AsecTMLRrx4EPZCYCmV9W0eapHXKNRmtjVEqQ6r6c8xEj6vyvag1T6kT9KW+2YbqVto5RpiIJFBvbt2hRyxhWU"
        "GSp2vnlXd0ChhI+I31TSNwmhD5Xhj0X+bKUYHvxTlWxE1BzbrPlQ1QQLYg6/YPlEpTpzy6eYzD6cmySdYghdq8dqVXacFWAMzi2p"
        "Da97J3G3OJ8ZLuHfJGnePcpKtM26rT1Si5iYBl9Cyp5yuVUgksIeOjWrLK6yrDNeutuMOg/vCnBdYVxwQDpvCtXqRYq/wonp3Wz1"
        "ypdGuy1Rdl1xN9GZtExdApUL5IHJJ4vHIyDacCqXejnwpWbFpZtVwjReiV+qTsrz6kcJMZCYW7yB3rft1V5Iyee5PkG/daHtVCDo"
        "t7IVCFRfUV/yFeMubHIS/5GY0+RFCtTEH6rdNiaDx4+Yi1h+lXzwqgGZ2FCGNDq/y2+9fsZb+/7rjjmYKjpyvL4B5MKKXzcSAGzb"
        "x0UFzLY8qSLBVTMUQGx7vtkfwtn6lm5K3fYK8NfdMMFTHHHoAADZH6URT1dSa3Koix3+SjD6bNeOOX+ooAsnNtOA/2O+yUyO19r0"
        "3DxEs7OzCBRSNQB7Y3z0Ld8l0fzSRZI6MzuUyoi82SgnEVbLsuU9q9b3AD05EiVgf1wx+wwQYbt/qLoLCC3NI9VrUAeeLcvAaEoJ"
        "eLg+tZH3SZtLyK9hL1ok/rFrtMo0CV9tDhi5QzS1vhUDyKnZ0W9ubQicp94KtTdqS+Dhe91+w/urD9+78D6QmZmZmQaKRR/BBxCL"
        "Wp0QUz5XvCUYBMQoJNhJtZu8jqW0YZFYFIAWS+lVlIH+Ko9yzSoAQRqV3yOSzcVWDCUNXSP2pvHD0rAwTvEtTMgjC1Vl81w68LJG"
        "I85ToXLKOP7nQUU+RIw5CUK3DSOd1RzpDHErl9Awu/a/TM3FLL608r1KpknEx2VyXtvTecJNnuSVxAq7o/Zn4rh7g+v+FVOATQfX"
        "w3VObV912AnRW7f5/7f37stRZVee8P88xSGD6ThpkkTgstudKkpDgZiiTQGDqGE8jL5SKvMIpZXKTDJTEoQ6JwpouzxR7q4oR8e4"
        "w9/X9ni6v+4/HBOjwsglQIiI6heAV/CTzLruvfY+56QEVXOLGIdtlOeyz76svfa6/laiPmCphszBlHdBlvjNWVxFmJ6sOWytnh5m"
        "7WzUudM7dfadGfgx6A/Ho9MzZ05x2Pd6G9jXXWdD23GwBruYFC3ckl0DKBpY1IwAFdojSFrUDOxfeuH89QVcgY8HzfvdfrNdtaWY"
        "5cD0YYzmPEX/hUUY3MeOlvPkmgufJHGLd1od96Ii2lqz/X6wshSOWHPOiGDMrqiueHFRuhHDcUpDPWAQGvTsOqe2HCiEOPtEa+5O"
        "G/UzQid+ws3QKVSd1aOKS/RG9arPSFqykxe98KZHPFd7YFP6Q6ZTa7a0i1YXSqVJA8r77gwfrO7I0sqPLwpKOwZWdrGj2sQKOPn+"
        "LvB6fE35oOiWMDNgzbi4rx4zIxaPuA3vxYyYokPpz+HoTe/W6L5lNGj/oqIRKOVLUYgPKJ4aO1tLViiZrZdd6qVaRs6YvlApIesX"
        "fPSe96zT7/vRb/a033K/2RP/gdq7Bvcc/FdokOqsY5INqakgAJGWehFknFhdTvRgoHDMm9DlFN6UikQrxhRYH2yYVuAZdjLLE4N7"
        "YruHM0XfT9yh0xr2B3S8+6ZvyZwaE8W2bynfbZ6rmsyR/Lsl/65WXSkg47e2YsW9+vLGyko2jF+kg5XwA4GdXBduouybZSo2G6H0"
        "zl4DH0pR7Hp9te8LkL30jBSoFVipU/h4Zk61sC4D9QCT6m5s9C5g0kynhUax/D7hglrqwGiw8f2bbYsyopd+pHcLqX7LU/2qofrp"
        "NEeoDeVbI6Dhb4EoiylB23H0IOKVS+vKT3tDJeY9UjeLNPWAgaVf/47HhToev6S8WONpH6BuqslhPxXvHLxH5FAfbfRUPZR5QPxn"
        "nIbkNE3dtRVyzlPIAXblc3/QUY4MiJpoS8RH6+/6vr1XPaYZsb3sQhMExECpknq5zrOC+cjjRniGP+VE/ZWG83cQdT/kU8Inxk88"
        "TeHH5nvj4X2sQ+ZzB1wf6qvNEZcoU4sh5ZqFA0+lPAxpaP5VldxAm6ROyVs8R+lY5DFPCP7NO/Qmrbqfk0sYOEfdBLkp6Hd9RQ6v"
        "XwejjjyLpClyeMgphZDxMWlJK0kR06yanzuqsWFpCARZfw66igvhZuXBkNumxRyd5sfsV7PVOm0DuptPwOOd25p6VBy6J1vl29FB"
        "XGN3LvfguREV25s9ZnrbH66zY4f6DL+YMRiogzaVN+N+3Lx2df7j6+dvnP9wITz5us1lMutKmCxsxeY4m+9m+CutEOwGJuGMBs3e"
        "lOfwNj7W6Q2mPNXBoeBj0z65rMFd8O261qtv8198gwvB15Hl3oG16g2MgWTY7FGNvXXU9droXSAVkP5uooF6jEpJu47/unJR0ES9"
        "36PeucA+1K9w2baT220KS20kJ/E58p+5N3HcuMYZqDTUkQpCOy2bEcjNdl0QTPANj26/rvfhrlz1ay4fJncGNb5cgzWdKAw67bD/"
        "6kMqKFblqVO8zUlIp96OFISiQvKe6SofUi6bh/suLh9Phg44Qf9Gyp/uM7A9N4MxHUVW+qdiVBFrH2esyclM0WDu/LXGEW929+xf"
        "ex2X7fAxPxKaQ33JTYnRDXG+uYSx4CRrSeNzvqgxJr7rn40EM+tXyPNBf0j5xnp/Mxt2mxg0TeVFG3KX1hP5SYk4H4gkUjZEyncx"
        "kLc//9SI+7bTTl/8PaHMW0cJEY545V+wxBSEAvq5ohHdpAFRkOhap8dzdrxkJswRc7md2ocuo4kA3kegAbkOvy6TgaeRSAtptb58"
        "Z8pKyIv4kZs6zTzP/0BS5D7nG+YmXclQwskKKT5fZg+b+ttwH6DEGEgzDI6nVHrYR/zSFgZ1EAPKWWyEYFNNbcHfnOrtMseOd9ru"
        "/MJDLp9BPiZBNDi1TXNXm+tZLllmCUdzYhv7EC2I50IVhq4KqKEHjU2Sr79K3HVYaL66xG4m+ep5yvRwg4g+ZB681vMWOxwFMO8Y"
        "5WetFjJNwvuRgwOGg6bh1HNaEqc8d4cmb68tztKVdmeExUnwO8fpQ8lyPC8ntvHxCQyvvtHrjGFMNlNtFU+kthfSzEmMbtlxNkxT"
        "kaGU4aN/u11vZyt2TRY21nNLQj2iFUDqshGLB7gS8u16N+vdIagDvbAOIqx8FFeLzybYpVf6W4hZgiVPJgkOiztkhlat/7jfAV0E"
        "TrqqQ5gs42we8Ie4NYdKBbWWMEiw00YsITHO5ALRsC0fahZXeyeWH7GqUOTjEQN9j7w4DT98SohTq5AGciVMwhoqsGlI7M9pNXim"
        "5u1LBfF0aiT7Q2TrzLm8jL1THbHqUQ66T1f1kKkykWF/SUUxhbNthGc4i1Mmn1XoELYJLXGPQLVBO9zDOKSZkQBWxtiDSz2eszf9"
        "DxkAp56JxyYBhAKxyf50PlnKCo36tDXsjLNQf6qxIzvUbkB7gmt9EQLfTL8i7crzdteAkOntTnvR9RdGcdwwwFyxUHzx5urG+vJI"
        "1Dz+UYSrwBIL10FG4ca2S478jU63vbCGqCNVqmntaF3q2+/R+v41uYUjeAWJrfiK3MBkry0CWUDzW9DHGcrv83w/l+F3+GqiCBad"
        "Ekc863BtRwxP5A8qPJdGzBvXWAeYKr2soQc01rnu4TlDzCaki3tEFo1SUoP74+o0quGiL3nZHqFe42NVxRuJ4TJihmDD5s9nKrMN"
        "n7GEEBMnDgvYvVs3OoZh2eh2geLU7zUKT2zJG8XrFNRcsPjaiJzYK8P++ryc2gXHqDnO+MSq8fG5SHjagYiE0AwEzhOCEm90eMIH"
        "REJSHjF+tTfu37nTNSONEFZsI7Uk/1lXjXsGVVxsfHncu7HRKxh/OtzogUJ6B0VoKjeO5mFM6iS0M8f8NgZtUJ3f3xjDl0Yelcg1"
        "a4SXwbC/jA1irnva7fQISjwVkCKsTovT6tKloYXr8EJW3gY2MVdvdjub2Wz01VBG8SOpvPotEe1LmgT6QeFXlbgBwkK6yseweZ1e"
        "Gww7683hfX0HWNwhHyWNjQaMPfiN81yrTyjO9diREG7x60VpIF8/dwUfo7mT5tXFjaUtMdonKMj8PPyCmwFsleaEUFXkIKYqmXEN"
        "dZK3/OHHtLHtxqt4GLHc4sQC/hnRja8h/XfcbxZMXtrBkDFX1cdicaxRoKCHNVJD+UwImoGP3AAU9SLuo5WCRM65wrAc7BARr8AV"
        "D9UhMDhlnQ0L9KkVRKWkWSvPRZlALxxyWVS4M5owA21D1Q6vCP6vprBzAY5X+xwh9UyMGLkCcVQM1H7nCYUbcsD+vkuo+EpSVZ+L"
        "PPksSinjcquIwHYQxtsPWze13izT9BxyRqrBR1UbYfZvzyzOsZbA9ZadBG/B0keqaLyXvPMDiT+sj4CvZWgcfedPq5M/fvKPGGc4"
        "olMkLC7rKp4pE2vxhXJctSVbcJUL6PpZBgUGTkHogIf54nBH91tCHl/9wtbhrRlcj9jCFIIEGXX+9Wf1iqlPEHqY8gaDNDQFcJRD"
        "tM85riHyJBzVNFfDA/+liPLP8g9QZtZeBNRe5A2Ltius0rWNMejLYS2D1lBSFiKjGTnqSLrmItECgIQEE0Pe8cHKgHe15Di8p8he"
        "0R7lHFKVfkj+rAWy6ONId3D7WZDpvIkEPuLPnX/X768HBhR/l2Sl68Ns096HMcltzHBfH4zvB2/jkPGQNENmio7tNKYdZGjRbX8X"
        "urgwbIWvctM8TeJBjQtS+3LAzDh+T5T+WCpABEhfhXXH+Mvn4UOhIMDXBZrDWkj8eMMqhu6wLrQs6fm5JOl7qqjilmb9Nm9KkutG"
        "5l0Kz2VpLqCgAh6xJHCMiSvNCpuq4kXhYQsp1J8/SJsliFGKBjir2BwBKB6rffPtDkiNC2M42lLr6Rl0N4ZNOht6NRCcQSNYybbQ"
        "ddG7H2lDTXRDJv+C8NuX3d8zhg83pcwE6nWk6Z1BzC10iDbg3nvnGFKgifgD75AUuIyVoc5SmgXw7jPvYKwbfB4ex+8zs5a4tuls"
        "pRGhuxGbiZ/zp6xFW9hJpMLIS8xU4RAcDBQ8cFQKf2lEjq+HriVH5ZDHkKV8v/aDDNOQq4WrbObZImniTRuS0qSIlNsY6NYw/A4J"
        "sRGaQydkKxCdZeHaRzcuzHuzH0ehHYdzE8gBkbUOe1SfJIwUxN0cZgSldmEVBgEElsbq6AjV0Wa3G/r8prrfSOAil9/GtOdG600q"
        "3ULNLqMWdH4MChq8Dnx82O+iE64ybLY7/bKHmsNO85TohPDwAoFQpqO6aPR8olTdywa0KHoGqHWGgGj1UXSzYroyGQ7wYZ9SpDOI"
        "abSWc7G1D4YcsaYKEdxXGNBWCRJ2uLGc9UELVedbOu74UiUQ7nZs9V8jWGlAEL0gsusOVeDZJV3hj7/8PJZpK7Pm61aJMt8O2h00"
        "N0aM5tzvycsTOzxxw/hggz7WRFHfDOO4DPqDW6vZEC1wRRPYrzMkzxZ8b4sErshU/fqzgonlfBm1tfBa18ldX7RGhVORmwQao/1S"
        "viWWWMkMxKIsWsGZNafhDSButapUzN+vdoJfwBIrVfZxIF2Kr3dEJxZtMEfdeQMIoo8t0AQQnemTsOmlGV8Q2zKpIwFdqUX4IYlK"
        "z4kpuyzHvCRAQVocdowClufTuyV8OkgZ2w4Qoc4E0E/6iyGkTp0xSFGnzgSIUAxpbs17xUhWajIkBCPgp8HcwKk9vK/Abue7XWV3"
        "jV5/nDaUHVQr1UW2KS3TdFmGEnyDnFSj2+JPAN50bUW8x1WsWwj/wztMMFU4pv2vRUFK9mvsHXAl3U2XbmM3TnXa5yrohZtUFpeq"
        "cx7y0pckj6BZcxUej+jZrMN5730GUQgBBarHhvnd2Ry8RgAsoQikTs5SvAaHaRV7E76TSCjrDnVYc/KeU3jeI9GS7PcCcS8XKZvD"
        "WFE7zzOGFlCHzFQ1KFo1IzL01/JuS2cf8mf6qI+Fv/VEl+fhH1SS9HxyJN9fszSvalbCZ1qBBRKeqHDkV6kXQaslrIyTuTmOadMe"
        "4j9s6F7Apk0urjQTGsGr+juLyHgS+zmY4+Sc40XBKpgAfYi3fPrQWKTDoXzUSU3WypuTZlHZPP9WOeHOloZolOSvUroRVxlXkF4L"
        "khN13Y1IrIuEdoKbMtWBYAD952hwhP+XSFaCgDlwUZBfFIyolsOk4LUgRyTZRLjCJyWzOMpAEzCqNSl70VdKokGqCcXCXcRbzmgX"
        "pso6iOQ+mRmYGqt6ZlOjat5jEhvd77XosBMD4UqWta9Ad9LKetbuNCvRReDynZX7fNVaM2YL3JbHjEnUYjbldMow/oMj9B9xasRj"
        "0UWrASsNk4cfBJgcPMvxsiKvFbsifIszKKLwRp4xLTfiXd1iLg3qh/QHI1W66/jDRLYbDIfEZy4nBUxC/FbbMkQPZyE7vYjGo7Cj"
        "gtjgWZdFQeZM3vu7gfrmCkiZVNhdqftm+lyXYUYDFNc4h+cR2PxUs3CRwcBRXwEMvgHqmfVMJ0DoNsmBhPpNVe4SzkjGeAdRZBkF"
        "6omAjwv0UZgRhUA0+fwP/7ECKi8wqhdvDyrIyTb5apFpvWRnBNzRsAtlOIpAFts2me8xUeFuMZZdW3wYreCIofHYb5Ak0I1ePyra"
        "FsJIzEm91XRbwAXrllK5j+e9OUSkphTeNnLggCDGscW5OU9/5ftAkvh8KlRE39EOOAh2TW0a+RMKan9QNXubd4Db5gyDA90nyugF"
        "6cw5UYpm26RphdZFY3XJETlHuVDkyGOHRnrQ0MARWrZCev0GDLyAtHPHQ+gUyxmYU0dpnLdd5fXbY15d5vYKD1BBT+N4dkQHe6jE"
        "o94q8fo4U7ZPf7G+w71GsSUb2Ua8UIR2yg5Gf97Patpd6GjkdSO8Fuiay+KYAqwQZEGjrPOEbIAvSQr/XLInLl5euH7l/I8WWOPu"
        "tOQkqjaSy1cu/9k7P/i+inuCykBZNZwgjGK9TfChpMV8jk8tWbj5p3/6gz+jhlBIxv9rrdpHkXP8je8cdveBD0Djo5TgYDUNuXjA"
        "aeQVFplKsPkwNvmYSYImbAUvJwpaFntTQh73+ieaqOLngWllh2lFPXySeMR3pUyiucMF4g05srzx6oUmEYZr4GwKx49jWeJohRhH"
        "wHD4a6aqQhN3UOJLHthzwIkYwbtVm0HL28zWBou/o+dm0G/MrQj6KKEoBCrf3EJ4g1Qfnctng1GwhL+KERPJBA7LXrPbJVj6wrFS"
        "98ypx/KoSqZiP4O/4p5x/QKh0bKT8lcWEzF20mjQ+he0mVNhB+cv/BCBDRAtwCFQhbEFUT7srqIiEmOpBVgiz61H6LETPoXBYNLr"
        "Ey2OHgMY4IHkkvh8Dt0ewj2JA9rksR6oP1oQQOuet9gtnqTCFao2UElceDRkb3CiU4iFIAJq+BntExyYchYRM0yWbi5X+NVT7npB"
        "su7hU0K4ozss0jtR5HFCedXDex9zbtwoYTUQNaYzJmQeKOJWp9fub/nYnhwJzSVnk0Yexwyhsc5ywuUcfOh9+c5f/AUiNlfdxr3U"
        "aUtJG9YKaftdbkdInAWHN3KVx2TdfsFIA/uEgYFAuRHnISgbxNAUueuTgnBVFxSxJ9CJxMSkcrNk8x/TUOEpx820o4FwY7wFR4mo"
        "YVJE8vmbSWHCt1fePakdAtkShOQiNe05muRXeIfukYeKcG24nOkfJNDIp83L2a+palpo9BlNIs5zetbMLW8Syq8t3vNmFTz+vBjq"
        "ChkBd/9wyrdwA8EeLUWktbm8hLeFWgqc3XeDeKsc9rV49RwjmYYzIPlCtpARTdBdRCw+M5NwMlO0/d379YQRLAvQoYvhvYyEFhew"
        "fZqka1k2oCA4kD3uCuvDl7iA80upoCwWLMeD2B5EmDU8mTj5CEZFyE1pa9ytszjLSBKIGcEJIsUHcnD24bF898Mm+snuOii3kyfS"
        "yl2L/ojwFOMLY/FNIyeBBsYLWQ95yakz2Z/p5WarxYrR+VYLXT7jGwSiNMiGmL6G1Tzqvf6Wtb1Dp27mU2WVK516D0mJygMLkoIE"
        "Je0UlVBAYYzzZ7KzWfWYB8t/w1PaovdRMCBHLhp/XTZGp/zGKK1IchqKvLAkX3nXyBR0aPT6bDWHPfV1ypdSllaGGcxMj8ouko2M"
        "rxJASorQ41jjo98bd3obmRq7LAY+zHWn36aK4TMzURlDXFhgNbq0AZB/jw6dwpWSyqR9xCWkFX2PW/cTwlRnHqkhKdBpdDMYJBBr"
        "1VAa0u5dUXKcy8jy8IbskyCxQ/Bk99gWkt88u/G2OUBbJ+5/pxfzT0KU13KuIe3OKu3CmMTXecxZUn8Vo3ISe9mXShwMfSH5EMS+"
        "udpEfELMlkPPk83iC+FlXmFj2DDDRjyZOvMSgQjiMrgt+q4ulpCSxbchisKy4+E7KAXDfNQ7bdg+JwvIAp7FiclRIs7O36GWi9aJ"
        "/4h//FSgQzVpBeivYaZFrZcPOUzEHIpkIHXppmUc2qYqPlHXkxhAuCiHB1CPSNlMkGyaU8mZkmlyDxRMVDwHbOYGrkHw7rAe/sdx"
        "h3zY793oY1xP2z8qG8UYCl25Opd/MlO+R32MZgDyXB/NRiC1QF+ESm2xWBtWbjnC2W2+uKVIxoKyvKq/fd1W1/3hYd3fThiRbR2I"
        "JOu1PhxRNgYvSAGCBjOSoAXBLZIz5aNOb/wDWMTm/RQbDp4cn5nO8KQlH6cag5k49se2YZ3AE9vhm5Pk1RdHAmBacqzSc0jHvt+Z"
        "qbnLQKczebZKzNQf5M52xKfmbmIEhSmMR1Dbv/BC3h9IhNklbKY9D/D7mdlaoYCFuV7SObc3zDllDzsifvyL1Z4UdZXoJVmss9MX"
        "67ie8S7Cnur2iYtoGf5ZC/GaTWUGxV0/FK08sBBxJGwBklMevIatScKp8qUncqDIOKAtD1zsocqJAh2aOQ5xtfQxD2lePKMrpAmy"
        "SijXVT1M5a+TyA//JJm5twL/EcABtqvA2bBM2IEndXfSSo6A8zDfWcHcNtkHigRDvZy/euFj1E5qXLtPPky2OZSwtKgvJYWpJ38H"
        "y/pmdcGjnCwVMF2hku9OYTAgi5D3m7o2nnGwC06SHc8YEjHWVIesRsdQEnUOCz08Zvp/JqkY3oUrmi8qxw/RYVUGo280UgeBzymT"
        "rE1AYxyOG6BOemW0wOXb3wCRPcZrnu9pDJs5W+RJD7nMkEOMUWLw8z1QvswdkgEs+fjkSRYX+OBBmhhjvUKYT7oMjJuuncFrQ3ft"
        "Fl4kJs+XiIzwubP43JlZbb5NF7+LF8/67w4ILBuxr1f5yYD1cW+o9FaEHszlJTwwRrmW9O2pRzW6wHsLw5bQyX0LFAC7DIpkF1Yf"
        "C5lEcZGaVMwFu6QVviAY4p9Rhd5nKhCxAU5sA+4zkjPtuHih6UrkVguRLcVaQO9pHDMMVVxUO1NOl+AQfOHrCSdOCtxjsGMZupGy"
        "d81c+DON+WniahU/8faVL19/JqsxzNp9O9X/O2qqsUuNlYDPyCFoc42oTHYuWUpcA5Rg9Fx10Cd08kjRE/HheOeSDWPhOIHZwFlT"
        "6A95YQyp+I2cSeHIOvfx/6t0v7XSfYi6PU2TfXMtVgOEyvlS4F78Jkovm0ex5NRLgSYn26sEjdK5y8WapH5FTvE9jjt9iqL7f7Xa"
        "t9dqYQ6uOD9qgztgeJypgxdap2uBNTvM0PKYoVGYE3oRGFxVaznsBWj7jloJGUPQ45+6vMhD1QznZ8HtHovHVhYpI5E31zu+batA"
        "7lQ7uo1ABKPATPB2aroFTp+msKumbpBJ/5fo63rOGmeA+mX2BE03YGBTtqg9RFSeq+YsAXGnTgMPP/tOtT7uX+rcQ65UnSAj/kL7"
        "cPfE9t3JkYwF2Hg0wFzrM9q6Kcv5ktw1wOO9tcGIo+piL9PdiyRXL7t6FOa7hGJpYD2cBszOQgpxesEGzdkwaugoAMi+NAAldbHL"
        "hM0X3sT7rBQq20W+PrP9fkaINDyaQo9MzhvDvNdrBtFiv5vM1H8ACkq8THPeY9saY0ISW24apGqg94v0bvjp+REpN/8TDBiR3eLV"
        "nrdHhGXQphgmCP6XrRNxnbRpdgp57XBjRS0AeWYQZ9O7EM3Z9ADUPtBVpbwifvroVg+xrVKpRYFiPnlSqy82khnPhOiudgFr0+Cw"
        "pfIihbu4Ioz6xKwt6gifmI2qQoYWjial/bjz7Hxrje0ZZ1m8Sbg660HOSMEeeYoh/YPgD5Ao8RRJPBHPOm00wYbcz4Wm0RZ2Fh6l"
        "Raqq1eAiHrIrfcWwPW8CSqn6LD9ihIVpEa9pUFiNbNbMJQuqNe5RHUJs/V7y7rvJqGrX7Z5ON9ceKqoGJmmBghsOLfDzWuvu6C/f"
        "9y9/E4tZjKUd2c5c76iM1jcxpIkYwSmNb25VA3rkKgfpaGwqgmg1KD9lQH4fX/uhV+fC7eK2xTm/MUhhhP313jm/Q+iSbmInNtkq"
        "p35bmWKq+o6OK8hcXJGkGrXRkJ7q2RV2/OL8hWsX5z+ev3Hj2g1WwMykxahvfFwebnVkrrOi1tf/mYbI/zMNhKEt8Iz/xDBbEdMh"
        "CqOo8MwaG6EcE9+RvRQYB/EfZwlkRA7KauNihqDVWYu9T3p0mqhEP+VKhztx45kGt4tt4rGUM9rXU7tSoSqNLuoOP9LOUHD+eGPE"
        "8gvF+Pia2nBA+WgcCbKDTi1cv1wVUQpjRByql7NJPU4ISGzIeGJJ+tHC+wSiHtbbYo8zw8vAh2f53KBiKT7TyQQJUpEjbIBKefv6"
        "ZyJh7ZPRgIPZX2hQSz4EL9UKHOrtnoqrlPzxp7+gsH+t/eQGTdW/opz9/ngMAlkGJyUZSdpjtJasXcKQK5joD+mfzSvEdUG5NTjq"
        "Sr2k0rn8BsFNqJhah2uY++45/GlH9yKRk+TRlmfoz9PUjS0uvuUUTr1K6cWR3UgNl2ONzJdOg54DUub3qoRNuESptgdcEdmbEhum"
        "Inui0DBEPgizinMQqgxU2/6FdWnRhBNrsarJfwAdpMDiRS1WQzVkBZnvUnKS9uySKAAqixxFck1DZSCqS1p1CDxammufBYYgwgwe"
        "XHJ4G3RA4VrgBH6/aP4cVTXy8bQmjA5nwSysrn01P6fpie215ZzuV/PzIi0pGbXHWHqbJ7hYszv9+oFWntlnHag4niwfElMLtCt0"
        "75opnLYW4QwS3doZdLoz8I0Gzg3sqQLqOuAaiS4U0cmsWgdMywA5woVOlBJrzJQirlPEcTwtenO6Z2YOPot5rzG/wXw95Bzot2BN"
        "DV003IXXL1/9V9VwNpkvocQzU/8zWHtkBTqvrDdTzs8ul9ZpGO5LWI02dBw+ArvmHMwZNjKJvyNWUKIxXD5hIJV8AvhLiZL9jPyP"
        "uxyKusOxVyXOIcH8jMzLuLE+JXUjtDRLXGfF9ZDH+5tXv2rQp+Dmz+gU/jKR/SFiRNFeOyMkUWPboryAAsa0p0Nut2TgcZYIROMZ"
        "byGnt6AYPZ78+96SAeVhe7sP3N4mqZOcjrSf2f0I24X+QGZBf/BY6E/opf57i/7AJZKHVuS9ATsz78rlFlwlAHlK6DeI4OQg4KNO"
        "HQMWFqi1NlI1cgyS63nCbZsNc9PxIQcp06RBNeso74/IDZMT7f3rU9waUnjyLBoy+2tR8yQsY80S/o741uAkIXwF14UxVjfGRxGS"
        "M3o0grRpEqQNDKTKb0hJyvClGA58BQR1ggDnaTN+GNgqpGgHja1YrB/ewDQ2sQI5Dt4e++eWN0ivTL2t2ckG1ejR5iYCHab3GAIA"
        "/vUI3fewikt7o4UAAbVkkzECoKlNrAwCzfhnG1K5R+QVG1iku6KWnDGPOPLAxYbGhyKnqMAsT0kFbcJsoxpOiBAFEiapT8YoAxLU"
        "sL7qrxotQbA/kLHjNzbvpDB34YLDWrFI/NGITkJYgeBVFoTO6ex/R1rjR71RRKH1SSJmhl2LsImtWBtnAoSSEwm8qZfUzyWBhI7S"
        "+LEyW2JBgCo5QUo8Yw1n9xDphNPFjah/10Wz1kjbcGeFz7FxltHZktaM45nrE0viBvH8YybObNtEkqUqSSNBG0E6EHRBQokD2jo9"
        "7xIg62fVwuCThfBqf5wpaQ3rI4Ro48PVr1JJ9foT28PpxprKP//yTP17VH4AYR7PkMmmPsIKAwJTz9gqSPox/pwIDVb1ZjnjIPFy"
        "4Nju+vC4oVSPt5HzVGDx34AZqaHHgAzEE/k3eZcjVnC6UlIfT2zjBbiPxmYMdydrs3+sVkCiyR//4z/QC9Awz8mkKv/WnMBbou3k"
        "vRv8ZlUHMJSvejfJUAA3gUdMTEny5F/SPapIPqzfn8QZIyj4S68Q40+IZuI+l1T+fa+ich5KcjhHSK/5FYGt8qVkjOli0vkn/POU"
        "Z+iTmt15nHeNZcJwUYmt01IGS/gvDFIozKp3PqII4eRQK4A+Y70CuSFGiBSoEixBF4WWxGI1JgfWLHeKxWgvM1kO6AYGP2BoymUL"
        "RucH8Sa6to6t6iYgqBvZoG6OWsPOcpYOszsg1oTTNV0yXDuaSFjwGEKualFT/+yt3MNGafM2KCbsktoOjq7kabezarEpbycJdcrC"
        "0eheKBHCpQUv5k9duZQYrF9/nH6Q/oq2yoUbF+hma9iaHw77wxFsPhIV1jo9gTPa6qx0Km4yTHAaTMBHF6/T6xvtwZX+yE0Clj1s"
        "DrDX8Nlhln2Av8rYoexwxsXSsCAP472kia2N/I4XYwTjgmK3FawD24wmwHu1iDsZd9Wk4P1aUumvVSyatPzHpuP7q5QW/ltbjJlP"
        "NJeRaGO+FMj+xyAFaorMLTLCwkty7zrGIWLpa02Q2eEAO8383tNoUQusEMacUb6b2k88Wogpd3tMU3XIXUt2R4KPIFm6ob5EtJam"
        "QUUXDtHY5TAys9EDSAMllJ+rKYKdHQxgQQoofJl52WOuGyxKd0on1zPJo1SMUJrZfdpO2BB1fS+REKJn5M23NYDz3aDCtr6QtMuD"
        "0AngjftAwHa0K38pUE7Po35qCLgBgir4JCzBP/mp2dPKKeSHo1iYp5o7TeMxwTZMFHKyuLYD4y50gcy5vmbm01mSaenzDyRXkUXU"
        "FJ+8eOPa9evzF515LdrNIsxKlUp02sWoBHFgj0QtUY3NBwzTFUZY7Fsutg+z8UWeOnAab5y/9b3vf6+ODTE6iYUY+RJI/AnL7FMc"
        "jKHwT7Oh2yIv3smkuE1Wz+4NQBfK2rBiFh5FI6M+oVxeAcTweTMSfxKgnexyLiwDqHxlwWxyEZjGvElIHQ7lQ7PnlFq/fl4tRFCp"
        "UyK44x/S6RpfuTC+5y+YMckvcaaZFzSbnBodwNR4jJigRE/MoXwn2GQSvMNok+xe+VRAgIucLForzYQFEpPzwuwOZ4kzbMkTBceJ"
        "bHa6LQ10eyFyegRkQtYw7Ajw2dd/+fphtRyCxe542K+ch82X2Er4aveYKj4wJQg5b/L/cdLnkts2wsIcRItwat0mpI4tkK3w39VF"
        "LR+ofIRjeT2thCASghuxe0TciKffDDUC25mKGlEKEPFCKkKYmYqwEt4ME8HDVFMQMbAVc4AyawoOZxh6Q0NkqJSDEeo5zjGS4eLe"
        "XkaXMdrgMLKtkXDeQTq8s9z0pZJxGFEcXGqD6ajQMr6SK7JcrVPAXA3a96FGDZkZngEbgjSXnH2HJMKz7+ArW821TB820Gd4iybp"
        "b+gckSpkzNuL8QgkTjdAAP05B84+4GAvOoA0eJM8BbjEgfCCG4MKmzDr2pUylM/CeFghQ5rmRKYT5eV00ByOQxS7FtWj5eGZwHQX"
        "l27q05CGrOEFju2ZgE9oC6PVxT7sAfAkVqLQ8llLhn2K7ykORw1ObhPRqByy6njl1MDUcRCXih9Ex+X0/nJglTJzg30nMVHu79Ko"
        "qLKIJLcbvz+DBT2A2Diotdscf0h7cAZxSb6NiCUTZuPm6UixNsNx3QXc0K8t+XdV/oVNJ3+RdUH+Htbvub++YeyNXxNpRS5tJ9RF"
        "nFvOVKpFRVDooKD0hPVRBOD4w05rrapz8UPGiXYxw9T69WF/vTPKQAsd9bubDjXTIBWfPAlDv9wWXDpUsZ+qQ8spx6F6S8IbjZLN"
        "h4+I739lpcHHCfD1A1fC8GmEK+ydLsgBpY8p6P4jE1gkJt9+LzOlcVA/h1VWgzxVMndc7IaRSgqnhGsaRbCP/BZ+h2/oJ7RsH96p"
        "ulvAmYf1AWizH/LqpttUDpDyRwxWz4zsimF/A9jUOgY7cpzQxMA/ObybUgy3RqgmIopQrQDXLZRHfJxzBPHmUoPytRvrWJT9CRd6"
        "1iwtfyKiYdoJqDumvwaJec+GmyZ2e1dFGFNhN1YdXhQJH/sJHykMH21BSOF7ufQpSWV+lEuXOjKuWp3jVX7jlFqBQnrJss0TlhJ8"
        "nI9CDjPehFVb96qzebVVsjxYxKUUkoKAc1FtBT8bdSGxFKuyyzUHniicnA3Q4EgmhcDZ0baKwsEpE3XXp9ERoija//7aIQQaacea"
        "Bw+ipB8T3blnKJXD6XeIoe/6xI5dAad1GkEMKyeFuVzZ0Z9wFIuHn/KIioILKjX/bpy/unD55uVrVxeqibe3lNQ1DSOjOfUpjZ3h"
        "NVP4XGIlHpIvaafamJ4lZTPpn2psE6nNpKnufP28prVdd1jNi4CpRL87IOjXTzVCCscEDdlGdgL7UIxOhEi6D2SFfl5Xyt4xEJPB"
        "NNfCjKQcASs6fB7aiWyBlfGw2Rt18MSqgCxZnOKKDa9l9xuB+O0VJr+JJPhAYKzyphOj2t4cBmCl22MQlLEsZCO5trLCAOAXmr3N"
        "Jmygcb/oInDqjd64053EZ64BdaUTKfrcsSCHJk+J9RWYlzS9RwfXPYVz14pON4dBliDJcWMuDoWIsZRZpCvrgN6nwrEWVK3L45YH"
        "Sy4SO/MB9DHos9KhJQwoGTlQ98lfyG+qx66/xqsZetYnSzS8pbAwEz/mSzLZ3+7FfGnWFY6QR9kgWq/UTYrDRnAXjKMZG8CQAXLl"
        "3RunlbNtLEjlglqNURUjW42HmVKqLjbHJo7Br/t2otTFxPR2HTQ018DvnYRW6+2NIQomBUR4HtHR01u15AMQEsdBhTWlu5tDR0Mj"
        "O5tcrIUmw6dz3KL8Nb5q8jU+cHKk2VEOorMwFyWETI1oSxJ3nONCCSsOSwC9/UwtkJtSivoAyqLABviXZqfq9ska5cdqipexwcqJ"
        "jWfDTsBiTfFGYj85S67nQl40DHa6XGPbN1GClmTiSzVumLHOZ414r5jgQl0tKjw07ueIk4BMW4eQqFru6qPmZgB+ypME76b6SE2W"
        "uEafg+7VEiQhgjzNqy/hgUvl1bBFKaCW12ZiOpnYzgFvR3Rss3nMtPVgxCImt7JOV2NKU/oeOmuAOL8L6iLaIZtDkKhvL8rckoxQ"
        "o6ld7+MGaUBzsotGdfqjxpJV2JaNnYKmOhiMZU8rmBDeeBE6hMFmDpUuD2gbFFW3cLahdKOZdhTTWwI+AEyBdRUM/Bpmm+fHbG1N"
        "AttptrUgv8zq05RIKn4A669UdxtXflGZBZe5DDLjvQyhqa23whSwW+GNiG24NI/A1lzAG5kCw8fZEO3bjjYGVhLY6nS7N7ImKPRY"
        "Xq837t73VQV8Yxa3PEg8Oa6ZIy59AR67NWtSGOD3B4bJOfumres5pSBwXB7TILWb6qwW1uExVzOJDMOSrmJXZkAqsZrbPQq9E6Dk"
        "YBCro5sPF/6Jr9Zv+UWk3x/o0tEv+B+SRLA4TDhkJCswpkU2tOMBcnLYhAHUZy4wV+fdq4+xTSiQNafAtuaKelpwVA2WNXpJzbg2"
        "vb5YkIKe01RM5rnPRY9z0J2m9kQSbSSBsilp35sG7eIww6En2qNbDt0uOqq9MNzyQda6pzwx9o2n9VKGmdv92BFe4A/ZJodnOTO0"
        "2WgarnsQDaJD4NiX+kNXRMF/hzgjVqbEoEz6cTK5bgylIFkOBhnlC9HBstLt9zHQFD89JgvZaXg+HqXjsk3XMyZT7v6VbJMKKlHX"
        "us02mn26eM0S7uOYdiMtmAlvn0L2ces/DIo4WCS+wCVJxgZbPsbW1yGF0JgINHOS+vFCMZp9dNEe7o1wW2cUQumoFDczm2pNuvL3"
        "4SAyRtzTydmqT391lJwTlim9Dc659gaVP4GV4kmNhBPmWngbO+PeHPfhvpGjzbOiNMADGMbLol++SJSxy6jlA+FzBavCQwWLfixV"
        "HCimi5F3PpE6uLtOMvSs/YAgv/cCY5ulnFBW94OLKjsc1bqhofUu/sIXYNoL5Ko49iBYopVhyH8dEkCc6BcJnKXZfjSaglOvERTO"
        "0tpQOwYnObRGGkYSHS1x5miukICF7PluBNhTUB46Z1eYYr6JitXYFEyvwxg+WgRf9D8EwuhbgDGy3O8bo5SYxeEXnAONJOOgiowN"
        "KWhxbq7KWlPmwAaieLWzUVpcRo/6XH2ZoL+33Oh8vPoH/ppQuZk74jRGUAs5cy5sIzCzfCJVkR9rCUHBM/fA97ZrMmnneNq8dJaN"
        "rXQgp/Po32Ct9MRblBB8pVKtS+FcYToMLqww8bZaZyHGvh3arFPeA+O2uH2N/uwYzlFgaQw0jfOR0jgHG6NVx/RRCyCuBIdLM2V2"
        "RPIpVdxEE0xNgGmu9VAbkNmgZJkAs69QRaDvaUxPSM3DOjr7RlXrX+Tw9xEmNnsRZ1Qqac3MRptsZagyb9AsSiZho5INujKUx+sr"
        "No3dCPXDOjrxk3eTy72VTg9hceW8dac3/KyZkxmOIn7HeGF9mF0tQPUzMV4CrxTqJMFwjibSuRGBmjsVB41kANaDRToxsh8LczDq"
        "6yCnqBiIpcvxpL3uNuqBq2OPRMpDUdcL3JvlKCIKZyjzouQ8KJQ2ht4lQ+s848Ecs6RKsFE5cuesYL+2ZLBAIC4QEWYL1aAkh8hh"
        "PeE6JKnZ4a1gaWzdqkYy6WNaa8kVDyiVscRgYCE9Ne/hHUtPXpiWND6xXYTS4SFLfRjSfKFs4GI5RP6/kcfHc6EUeR2pyIYiVBdB"
        "wIc0L1+UM9Y75HGWTuXnBV81lYW8/TB2eAkagcsqXPD9dKmFwn6i7ML1KMmQuAnfEe2Lcw9ZNZJnMUfxuzNRAqGdRskiPEL+IFEs"
        "VX751IaeaUCPK+PhXT2zCbkudz1gvgEs8DlYOy7Yb5/jr3iTStYul5j+KohEc+Cf7az10UjJsDgzkNeCeFN/eZQNN3E8YY5gLUpD"
        "qwWpkCZkZ2qGpHQGNeCgtdAeHKfecV0+7B1ONQqQIzQN+rQ3bvV0UZ6hQKu5LRskaDmVfM5CEAR3NG+QPt9sg8wNxOeJyT7ryK2p"
        "55hSV1OOsRp3Z2I8K1dCZZpstZJpKCRuM6mAjvH5EXyzjaBzPf5Fp7Nvkzt0yTUUDZO65luNh/umiZcgeHDh7ybw+uXSxMvp6WRe"
        "uaC8C+MsY3M7Zxt4lxlfrTn3M1vnvQdNjfQ1fcubbimTIbbaBok1NomEMtXjsBBSRE9sR8khp18/COL/T2yvU/LJpCBeH+/xpE+C"
        "EHu8volC26Qgsh5vgtg7hiYNlETAajgoHJ7s3RabKEIm8dXFiUsACu7itUWXzZMOMOdZ8+KeKFIyowgUJCqc2OYXipPO0oj+lvJW"
        "TRiV0muY48Ope1Zi2mZPhm4n2EiSkZOL5Tgwso1kHAnTn3i0CZg8zOSj7UQ9QFaHvXRX3pcEv/gRTssh2s7l+p32llEyvGKSKcFM"
        "6GBG42wwSVJKMLyCQ5NB3MWfmMZ4pb7a7K5gmmYt+fpFRXKkkEJtFuHRsTLO+BzKIA8vsJ3CvAicNq1of21SMzIvX+xyupInFKbG"
        "Dw1jWCqgW8njM8/n8/misb1tJt4SypuWeYaJlpq4ua5Zm/LYlP4E1Px/fo6YyQwzBp2Ql5VniOUzvJI4RKihVlip2IORWz6QL6XC"
        "4VWmLBJjXv9cq3g/VMDfg9LasRrF9E/RFyge7Wcu3yUoJKpoG1henIpws4+EOvJhtp4v4o49sJFBpfVrPYymiSip1oIoP+dVYWtq"
        "6HLhJCAX6uNqw2MwFZ0JUQU4DEULrLdazJm6DT2pJ5EBckrxdRcDt+PTZpGFfq4RV2hvF5QXMc1rYExo4qxLENbfiLK1b1DXyFhc"
        "WN2cEI1kkCYwcs8jxstHo4LOgqCJJz1isXab9/F9c3XQH2wM6t+pauLEl3Ak7CgkfVBhtkG0FKGwBLFXVLkyR8/e9flScm3g3dm8"
        "P+2vuPRsbouIc03p0qaLcMylqD6ORC3o/jFXRpvh/tI1Er7WOFyfT/Vr/2b+xpXzP/r4h/M/QkMeCdIgId7qjFfTJTNVcgSM6tev"
        "Xf/o+seXL07qS+4L9PUF3DKStXEnA1FWPpdq3witZA2LcrorCEqyhm4R2m/ykzIpRtyCInWkPAh+nR9Gqx7fb/gG3cUqBYGTUoP3"
        "XCoW/cKIg0u98FqsWcrIOkNCYmBl8na9XtdPLYLQuQ4y7W383CJ30o4CZxNPBTSMbkYzJWY0SSEZthayLj1XYWd/RUwxU5gjq39h"
        "1DLsq78Nqefr58e8Hxq5halYHANwz3oIRcePDHmHBNuYwixMEwdRMpWrZEo5QezYf7VPq4Q9vNlZz4asfgq+oM0Ri2aDWXPRmBum"
        "qLaELcdlab/U7LX8dtPeFlWFdIRiIloM8aB10tBXvkhzSGhhiebBJpui6RnQ+TcrxQEqTM5/8ieGlKyL/GgBK4PNODYFrsSxbO4h"
        "CvbwD3CsR/C9ARpc4Ik3iz1BvRyZ8jkeC7s4By0NtMq7NPWebNmb5MtMXWZMDv6zsOAPob6o51PQJcX7Sb+8B/SYjSYI8ywkmSLk"
        "JsNZZFtIxf2NcTo0QXkYREVjpZLZU4xchazIQm7mxBmbOE4OlMY074mfIT2EntNp9qgwzENBhb+iPFLEKncJENTul5QMvcd1ZjEH"
        "0mJ/+owGPDFxYh1kz5nvzZDkHKFPZsChQKaM9tacavdyhhNp9gfz8nC4w8jWmGeobr9oVAm+7bdNq5s1h7pujhMp/KzhTGZ5NZ/m"
        "zb5Il/FMwY830dl9ER+irJoazktV7VuMzoFv9YcokMsOjvmLt35eOH/94w8uX71JyHT/hZSDPZbr9mGZfsaJLS8Vmd0WC1LpxwOK"
        "zIYOO+bukn3tmX2YmZr+8y/P1JJ//uVZaO8fYW8vrHZg9BJS+pjal9RUNcTvc+Ynq0yVV7/gMl4OtZruR75ejUuiwOuapDo/ovwL"
        "AXE1+4HTKc1AJPjpOUmcB4qvbaBRxPyCQh8XViIbwXOg7ANNBYlxDeoVlxxrYGxJYXkqiFXkH49OGvHrs8z+kvZpGBfh3bQ2wxpT"
        "O12QlugTu8Fe+8KnpwRwx1oP9gF17FMGRww5Y7gbCwjQhk6PxXMKpI83K7DiRM/uMoVy4OUWei667voF+llx0ciyec6ZzeP2JT1a"
        "X+2021lYcWE0rlNRpKscFltZ7fTGFQE5xu/6d44fN4WU6Di0j7U7owIMZ74X2B61HNMcEOohag5ZYV79QleNHzHZe1QYXU0rmhvj"
        "NhVsnmAg4864m9nvL8FGkWSt/NcleslJZmjrHA+bLaeXf/3cw3bRNIajPG6GGYSAOP1DKBEHySJkwaOsaZKfYTd/sASKMU9WQWEk"
        "rxKZxqXbQEgYfIaLH9uIzTxxcGnx+EMUA98sEOMHSEqlrTou6ycxjFOnEBMxXYSJBCzk5A+znNzN8sgOi6MeDYFSRJ9gMh/TDkzY"
        "M6uc7ym3tlaKw+wkJlEUYyGkW+gzIddjf3BrNRtmaR8uLPebwzbvKKc7qPJwyHaN9mRuq5lteJw+U74PC7ZfMPhoLxZtJR4I7WTz"
        "ZrHt4ZDZnMZOmbRjI4vNKJLAJvHlfSbf3wu2SEkRO6tyVQ7lifl93q8Di8cpwO+auKHXn2G3t8R4GQRha3YjwuSyldFbNwoea+SZ"
        "Bh1fwXzKTBxhX9N2PrEdbCLj75Hrzt+zZNPut1YpFpefAZoGfQR4AQ0/jmQrs0HhrPTr7Wy9zycVUH23Qi0cyOi+ev1TqsMhtiNo"
        "93PMStUoyahFjn5+GABI69mNxkWm6eec0K8vvPR2RqCbKhNY8P3DOdmS1arRKo2TM1HJkLzDv2fBzi/Tie1+fflOcETj0OmzX0oN"
        "gN8LCgjJV8zWy7OyK5P6UhnzDMTzoxsl/ElDWdu/sQnVyCYka5Ru/hoeD24Jqb4gHCLKyi5gZxETO5Iwktt4xDrnXHYfzaml6cvM"
        "mMoOxB1zdNaOOjEVc1h9+1tsCq1VQlrzh5qPcgXm8HtKwpes20girZSngpE3n1UpsqJEq+XOmLKzJ1o1mndcOW6U5swtZG4ZeZWc"
        "JH40ITyUmY6yxPSGl8iK6L30UHCLXijNum7kNgpzlcNkXN+wPbt99dLjbfNpFWHdR3/Bh50itwXCTyjOemHaP2+PxvDp2Wl2yccS"
        "s/bCg52pmArfMTRkR9SWgIRvddNM2TJeLvHgWHaCTGR7nMaMR43JuEK/XTEjrFdoUzUiKvhG+5SJphDTK/I0ia3pSO6iymyp4avA"
        "XgUf+kXy6g8Ep2ISWh9yeCKq/haDI6+R12z2QwBaYApssS3MU6raz4Lv8nHyFaNKow8OhaLI2mWtP6xYl1uhcqlguMXeJlU8hm8n"
        "5wVGd6lboxp7V5zRCd0r1EXmt9DJwcaY4u1Sp8tjD4+/dRY7p9Lm8Fs8GfrIncMDfvC8Pyzkh8s6FlragOwCMwaIy60uB2mmDmKn"
        "xPZXFbNgiflynI3G19HziFY/iv6MDIFB1RWpjsrT7SpAu/oP/UHWW6APUK9nj4VGlsJuFy2n85L5FEleW+/b06QhB0xZYmAXP1iV"
        "vHjdrDWW/oViDg9BjbghYtPyRqfbps9/1AmsTuSMcAgQuJRoYAKJng6fIgVb2S2nF93ob8GcOFkAXpQxHUH30+SISAILc5GeJYrM"
        "p5gQOFlo3GOlCD06q/VhNug2W9mFVRgmUF9ar9fRwYnQhZT1O8BZSCsOgtYwU8xrqVQJyXARhg5vXlv+MdbqguMDC3o5RJcP5j+c"
        "X5BqELepntqiQ8yTD4xpH2DpjCoH3kLXOOifpkYdtTqVvHfU26obV89H0Ko2utnITq/Ouxx03iSH827WBe/TasdrA88wKcCulpob"
        "9Pt6c9hcH3m2A89W+Q71ITXb+kpHE/3LtnlEdfwpQ3NlvjQpTtG/Z0ZKb7NpE27k1tnCZKwPpuV4w3K1KK8bniuEOjBMfM3xb6V9"
        "5IKjENVvmRC6WhvrQCd1+ByMf76b4a+0srwxHhPqTNLanPJYi/qnCVUt7x08+/13ZvG38w8a4C64l3wn+SA5ndySF42vD8eoHj0f"
        "A05YC9uTGmlYVYvZYlRdRl7aUYW5IU9QOSLWoPeliBGKBn+N/mYBeqGMBfx1wHBdUrIOJZx9FyUNAsOj1z9TeetY5Ie0/baeyLV6"
        "p111bPIQJ+NjKrDLanOYc1nIVS1CI2aBbRaSBTwSFSn8166aBKgzd1Yr+pTPWwQS04xFXdSaX05pdrkOhxQCRrY2YX2Icbg7Kt8v"
        "vfqtID7hebvmTlkf8b2mKD5eLIaTAJoI9GegRW06d3zpm9kY9xrP+GzIJSIeIRsfl4gOXOc3FJgR3KgytuVq6Gz9B8qZ25fAIuTC"
        "P2EfVNLOVkaCpP0SaGm530eYXzrtasmw2bsDbLXV7/aHQMWwQAREDh9qJAPV2rgivJw0tQTd+GvZfYe29tilPErWrObSY6irCqU1"
        "QisjUS27T6Ew4m47eP0Thz1HjjJi1u2iL3j51hqVQTq3H8oXCsQpvtQfrqcwqhpNB5zDNAych7F+kZlQKS80XKxNXAzaCflWtzmN"
        "c3XRql9xdUIdkbbrdEdvZONE085JLquP7w8yNmfhylV8+AT5qcq+1umBCFYhoU1aSCqULQjjq9BVyR3E4+t2GyurLno8CaTlVaQM"
        "H/kDC0dP1cy7GhzgRUDbXSaxo3ZYn9ZOWMl/Uws3tet9Egdg4qEXzXY7tSJCLVkAuaJ3J92sVg04hpMT5K4Ot3rE8bqPCsjXbQmh"
        "ch/jfBD5TvX2zOL0eaEtd+RpGTRNXrBPpjxk3WGDTTtEfYsikQFH69zppZRpiT1taDdryXqnB2IUJhrWEIGY/sZy5hjvjT/wX8Qd"
        "PgPfxAloOHoy+ZibkekgJrkhrAB13XDP+J2hFMy0a3NyqLhqyiJpOWVrwXAqGG2+OX1BiPm94YLQLrAHATcSLlTrCBtUX/C7lBuC"
        "K06+jSZLqABzhY8gKbkpxudzRk/LOSuz+pAckpVX/xizXvjtcSCtZOBe9qIznhPUczPK/DKb1Wy5xYyaEkzXSTiW/IFr2sIQ8bgZ"
        "KYbtJlZOGuljIQVldEC0phMQTuo3Ycz0/qxlVW7J8eJokHW7xHJDf+RROLVHHdQkR3P0uFPHyBVw20sW4RmqYooNrWhu0hEikg7+"
        "MroPHbqqb/DbyJqMnXFAF/XSQD5Q03jc48epydtrizUTYGsEK2pUjD9WXGLoMGklbBwa86i8bxHf3Zga1Z1KaPYeC/1SmQ5zk3/i"
        "ZWeQ4KlCM8MmB6E0BaKL6Ilm1kmiO0chvkGk842PrswvIAsnDLXK8h3gfcLN5XjFUsggbKAB9B9y34a7ctI1kqDd9//Vgk6pto3e"
        "xWmtG2+1liaIQIsjnQdN4aUduDj/4TXowmKOslSVx99EWiTcBaaAmuwLhpSzZGRUPCClaxJOsJ0AhTTg/JyY9E+OQ0dpX0x/R7HC"
        "UHyX6oEOsAX9mJvszs47s4t83JMlBaR2FiiHLB3Zl/LcwOwVeiaN31COO1UtCRQRbeEG8sYis518kninb+PNPzB/D/OUSwyDmu1b"
        "zmmbfPY166vDbAWe++jGFXmEhR74TeLj+93+cnr7zxeuXa2PSKTrrNwXA2BGPYDHkSdxAP7Z6qIRktAa2mk1kWZP/3hEAINV+Wob"
        "jj9J06XkhM5ocIqGdSr0wFxuT05Z3wv8rmNTS9wMjTzVdKcwohNHNMw2+2tmRDxc6C7jwhwz83l5vWQ+9YFLnS6ShPtkdN0QlxS5"
        "iFZjxZiX5J0V+GcEIrG1ocktPevY80exSCs2DsmHk/PkdNZ1MWitgJ+PMsHHWSG5JvWFB/LpLY1c8JkEax6UeJ74sKS9bpxLJC/9"
        "JeHmP+dMuaN60yITvzFMqvHB+ZqK4gE4iIetQS9DZ5Tyh8Ms2BEHKYAGxa9S7VALYfhZHhJ0QjbwsBia2rMCa5cxQTeS081B53S2"
        "CZtzFNVLQ7AoG5y0h7n/nICEAQ8UCPH3JelWUlHkEYM/me8+Sig/6OOtbLk+uJ+kC4gAMDy1gKLvPPUCi3L9lgRYtq45LA4O/j1w"
        "VU8w1uQzhhgsTM7QwleOTtCiRp5JNrDH7js2srF9LzoFkrc/WWA0/0XLnpU0RNG9DAe0K2nE+N+8P1AyD1/tUxrcq/+XEe2E+Dyy"
        "PuX3UWDZC3EfflZlKJZPuLNU8onCxLRqnXVx+snc00AicUAEHt2c91hmLtGSRjDmh1zytqEw/g9MGDQOwRDfHGZZn6sVwznRi3mC"
        "UCIIixl8xZFiqAXB5P9tXGI9qnGivhUOwiBp0EzFc55ikHyYlaxkWXuEPU/ZoPeImsP4braVcd7IbXm6016sugy7q9duzi98/OH5"
        "fwvc9XszBLWvzcNMnnoPZ3CfMXNsYsTCwvws7DQGuRB2JOBBnO/9Qv7+eRFFP5aPX5qfv7hA8L+jrDfqD0ckH9JflUTy3IQJaFIb"
        "/5wfDlW/0Uu3GCQJT4gApHQ74U42yPYOOlynqZi/LRT7gh+X28HPW4RdwRd6fYJYQdhhmm5sD/vIH/vxHVKwUWJsi2TDCMx8Gy0s"
        "5iQK0gJdSZZNwjUCYaG/gi+QEElnNUalbaKDyoM0b+tLdE2mapRlvfMDAr3A/qQVSnSEjoOUUsebmLk0kXNvG+QRHC6v76RREJtH"
        "sKoHUnqQd42J4lOoVI4nKOREx/CkphJW9c6IS1lpH6tV291tN5HNbre/JVdR4lqAceQHQ0/BaG4vumP8S8po+IxS8/yubpTGcUbc"
        "BT0YUiXu799eXCe4DGFGEroSlfMUFPJcuNve4cBrktBi08Z5vPAMhqTTgYyvfsIFOYkhiKO9FqwhlxQx4SNBH4vOgt1o/K6+MEfB"
        "xOnmXrGVjE6meKJS3EgLpmyLrjxe/6A/8vYeCeOZQzQofWVursCXL1nt2xJT5hLxXHqqpkkHLSN+S7Otqhz79mdV0w+ieWWtkmg9"
        "gO2dLnu28N5hC0wvVSo8ZwhlvDuFegs3nKk3pzHuOOg+5/H2xQSAfKZfNwF4RxktRwpLA2UvyUMlLR82/orCNXAtyf7AZM6S4+rv"
        "j0CZQeIgHUJY5KS86EuYVWjqrbi9ivLxlq8lxGmCnBIFzKdwVAFEa5RO/1IqdUtNnse+fNAeC4qcD6HoezQGB7DIyG8/zZuSbCFo"
        "LVdpioB7fJ2g5JGGFDqxiuOFMZHO51jis3DyR64yzFwn3S8f5KUr53OhBH2+HBifVDq3za1qB7v9klQJ0NBkAuTCVjhV0IE+0Zmh"
        "bWBA/FXS9LQX6xjEpRCanriMqixjQhS15GTyPVOR6xtnVOSCiQK/JKd8F5oXSwLtgdR+QgVedeXp/JOVdyegy8fzVshwFU3QllHO"
        "GaAvBHBW9pxWGV9CI3Lox0JzfdDNEG2PkRw1yOEYq8WVIJfl7bUWttI4yguXR8umv+FEvnpKdloGRKVAeY+UMh20lZW84vWtFVRe"
        "szmRub00b5OES5Jk+fJVFESN5Xxh2LrSGQmdo62FFdY0nqviJFuavl+TTFEyKgZFkek6EKUukumBtXXaSfr170i+Jj2cxMKvf8cC"
        "G1BqLZCMcrthmhiJGnBAHAHnqjIf3cuZcbigQl7vE6zu4lUNFwYlfQq16rR9+jaMtNNj3cWlcjx3Sq8NdZFA+prWPaSoi91Yl4qV"
        "4llNoLKRQNTuBqz/SqeXtW0dxOYYLZteL5rzj8F5iloQ64e3Qe9j047xl4/QVc5QaGILXwTBfI7e4CKH0Hw1KoyY2pAnS09lOQ2K"
        "hRj0cjtpbjY7XQxJ1yIu8HJzhAVcCrCxXz8IbDRYnkVGx63r8CR4rMdYJJjJh3dnfaGiZwVB0iaukUOb9hBcI8L7zlXukFjvHED1"
        "Hz/5R63Dhs2iGPj6EX+QbIXBwknkUIV2ToXmhbvslFUeyxwPlq4lkQZLd+hvo8f6i5fb4s9rmMaB3SBWqDYu3JwUq6zNPIZaIL23"
        "Rg4kp5stIjiNo7JaIm81vPZWx9Ih7CXNUZs/SQ4huYjgStlXkV0uIheXBPXqoDGNEXl7UWjMY5yHiJFQDoOaMve53KMaFfcxOR3b"
        "wkwyde8Vnz/Mv45is7OsyXJ6e3Rn5GR1Ca+YD8kZrTZDq07GEbiephJfnLsTX3dx3jFGiw3k73GsdYbpHvjrEjKetOpydlw4wsay"
        "PohJNcfFyAN/UxsYde6tOhoqqVlsCQq1hI5A0n/Eeu0xa0pVG/MbnDbW+MvBzwo9B1p0Vfg8dRM5PHel3ur2RxxrZ01SXn51w+H7"
        "6uQPzFM4POaTHHK+w2dbEdq9sx3OBtUGiCyYCYXW02CIFtCEIreRfZnuiHWFCEi8ABVj9qwgiCAtxVyyxDbQE9tc5PajG5cv9NcH"
        "/R46zvBOVXEvq0FJ6DvNTs/4+YKw5UiSoWP2fLdrohdlyvs9TAQInHkOk1qPEr9Cxio4yx1IXWnmuN0MIQlN/0gBKW2To0F8k9qc"
        "jTzjoPOVHkWfRdHr3gjZ7y2E3L3f+xD/IAMjSEp4AeelllT4wqlRrzkYrfbHFXpZfqB1wweR8KCa7TatJ0qDsNeHKfcInTbGILnS"
        "sz6xjIDzq6b8G1o1gyAQO0Zkz9hq0RhZIKq+WW/6vUvK9o/aKy5tznuTlIsYs+c3r37VSMpKRzwLpQhxb7lQneO6iYv2sOMA0UZy"
        "lcXyZJjnAJqxWiaEOQV2kRRmORdFPKj5Uxer7elNppTo7kQjzCX4259lTxUW54ALAUkGMfkcn0my82MHEsQyxFw4+DAWEB+r/Q+2"
        "tGv8+ad0DOwJz3YeLAobQXZKIKl7rogxVzvaQ2tLUqBBTUIBJRDtrfCvwe8qOETOKYNpQ66wJ/T/T/MgJqXuKC5IpvpnrHYhW991"
        "8o7zsEVW3V3nOyKozaluscB+JGfh0wJPuPfHSN8rlVAOsce8F0O2jPm+WigFWp1DRAnNzBHxdlF3HxcmCyQUU4gl3k0r2LxWp2XV"
        "B43It33BWmiYClaYtd6iCOEVA1NF3hWUercQEnGIdo8f94H9V2qVKMHGnV7IXQNawnG6net3qc9uWsvuK+NcjAnOfsKwSVFEQ72O"
        "Mmy996gde4/aVl6n5bCfOhZ+SnBy28F6NhmS3qtbbZlOUroKb2CnGHcT6zSEammg/IGoWXc/vRIoQdPtOl8Q5Mlagunr5i4lt+u9"
        "lc49cwtRvAWvcjIbYjyVDoWzE3EyU624jOWMXf+4ptHYX6iGkf09tlWqg+LaRzcuzJfUfNbvVucorAOpVC/N+pASjAAxBVftp8nE"
        "br2uYoJfIkUoupFwRvdoLPM5WZJoMZVf9ds+k8UAOqCuEDyg5Oz0gZymUM3lquW+oo1U85zZUaibpZhOSW4KyXS12b4pAcnHj3t9"
        "eY7DlB2lshINg9ROufdwcZEcOaw5HtrlQFePxuctDE/Y8irlKL7+HQOMjxQ4hkzxe1xvDNk7cFz1oL9kXRG9e4+kazB+VeJhDdh6"
        "jb30RzOenRSXE1yh3Re9OUvVFy7gxTR6n+VkN+k6xKICuL4NtYqhu2aZM/9EFmI7me4MH56VL/K0koF8ly6R8sGSRqddrGxAey6+"
        "Uasy9deq8mVujYP2KAHs/c4Ys0SlKlp9GUP3XCEWJ1Ye8yXPgtnDKaYBYPNe+IkrXxNQ31/p4a9lSzRoJhc2EljF+t12YtfRkSf9"
        "QkCn9UF4DemPhjuHp0vDzXbBsiXYvBHaVHb4JdDlS7I/OCTBYn9vigWkOs0uE+ZzKkaIhZGoYqKEez1kK0hJ8NATjdqJxHB0lH/9"
        "O1frbF9xasLwH5yuap1duRJs42N18vCgEQhBm0xYqbHaHqdd0GbeK/tITnknquv5QIrhJkiiQfIO8mc4SuqjbgfU5Rm87V/qUahJ"
        "p21OHyAfAg9EURfahCv0o5acnZnhO+Z6LfnBDBV7HuOJyJfpRy35Lj2+3G/f1xv4dy35Pl7n/dVZh5dO4hvrZLyxWafDrLWJyTe6"
        "nnPJDJCOqU818ayZ4yaJe5xjrbea9OxV0YSR9q9fW7jJoVLMxNEa5p50LXb7rWY3aE2umJY4UvIBOYIx8fChwan4CVAXctE0/lw1"
        "Th70JLlTamhzRrJ7Y39Gr2fDOxmRizV49mo+NsodXvyicl96Mk9F/h4JwffGLmZVBl8lFnoZ+pL2mCZUv3gUTgPF3GlOpUfI8lZu"
        "wj+XYeAXEUu853p7HBMjUcg1QTdSdEou3Kbcq3NuVVCe+K3vAOZP2ilH2YJ6TAcKd50ErFdfqPt5h0osSv0/hxal0BtFEUlRNLXv"
        "q1f33bxtq90Mfdx7pZ5EVInU5fncQHWRcvQpubGknqc65i1emRZqQNMZ1QL4uYbnvRDu592ru4WQZlWFWHbmcNQubHZTyZRoXFM0"
        "J5HxPTDPsAyCN9JYe2F/eSg05diiZ5XW6+6Zmqfm2/5PrXZyKjmzKKRbpA4/ITuDWwVRY/0aSkntRJFxA8A4qrytgPCmoraWyywq"
        "jlBiOce4yCAPR6Kn3zSfRy3DvToyVVdyLnKb3O4t5vwlOmHwSs6R3qtWQz+tP85VPBZX7s3VjfXlER/nVmEToyDwr9HYL20YeEf3"
        "qrnUZH7FE8GRv8/ixP+XQyOwmUtv44sPEJAsiKHWXzQohAS/XdTOnoYzoh2c/dgcF+M9PAJVqdzVRQAfyS9s5mI6qncBon2U3VLk"
        "65dc/dMorinz3ysBT5zmWRLu3YH1rjZEu5B4dZBTpSK4mowc6ljuK7si5z4gh/YDCiiWiD9m9D99/Zl3WtvzCmaUo90FQCEINGTS"
        "oXikHQzdrCev/n+JpXIVWB67HQZnDZJtkDUXQMgUAOKXCKblsQRxFe9qXaLpcArPjzgH3ti1CjQjOtb5UDdMVk9K1w5VDeHHAkBd"
        "dx9PDJENggSXafoTvj0HLxXrT9yaU6HYjk4alP9+Es83nVEitx5RxQpSRrZzYV4h/xugrBwwwFLkIlzwv9LAqsJwZWs/zZeAJnB0"
        "Q54UglcUxJDjdFzniQI0hPm4StT52PZaIrb1Z1NTUfbKQpaL9zlmvzhv92G92EmcvQJ2EGZZ5oxBp5NCGxGXtQ9NGOgwSHm+aDax"
        "JP2gM7BCkSQovKQiTY5nxhGDTQREYuNihrgi0sda0l+7SWgiEQ77txgtolbDSj5uxFmFvdyzmnFRzemYCFk3h/6BL3rxmw5jaizM"
        "/6cC7rN8I0yyF5+SorEXRZZ45Eh7D3PqI4A1Y6EU1pHvSX+tuB+8IJ5PFJm/tAKEWNPQ8e1/su7qBHYp0Ei0TuewHDoNrOLwiIJq"
        "OCzHJ3OReuf3cOJjaFx1dJ97X7pSQzQKV4KMsVJr3AuOXOfjkVmM2ucozj2Xs8PZZORlV4OPqrJ7Uo9yXwouVFzBxYSiol29Mq6+"
        "hbErO7TJnrOUCnIL3Po97aZ9cvIQRmgtFFhQ12L9GI73+Tai81xYHfbRz7owINENXvhvuGXZUwbymp/tU4UnPfGCJ3yQQi8wV242"
        "6v0LzgezbieuCEDA+CQEEly0DfqM+/GFfaHqQOheP6xzMKce0D/XYEpid48JqtOlVD03+Wmkl/2VujdtQbiKrUujW6RsQ2RDBeYo"
        "2BVLf/zVf7YWdFZ9i0LJckb5iUGLGo3JZ2FBII5Cx4Hl8/T/gxz4dB3jd12DLhox5NWH8umoIjkKDtPw0uA2gar1B/ffAFMkoXZz"
        "9Qeo5/aZQR4Z/1f5LleiV3yacpxu7Ap5U7yBFD1qbnbuNEHgxvzlAeHm17eGnXGGXM9N52xxb34bT6GyXyfxFL6GHFuqVqsL1q4G"
        "UMpTRiB2NagSjzJiaQSnkWc/rrbun3FDMIYCIT30iREXX2mjC+OoPBSefp9WVGzoHk3sVyG+1q992Jxg34bJQSj7sM5yaaPbTS52"
        "RmvJ+VYrG40ayXqzdW3Bue53iLVaHUVTIs3uSph3auj7q/04bfQg6o9GkUncndTRoZVB2cowbs51swPYFSVRLf68nhwMasUNrp2p"
        "EVuPaeWRZ++FclhRHCoLX6qQ7AW5KALW+5g5ryk89T14AFcF4wh36bN7QREGDTDjqXykpYZc3JsAbFCmx140kiAc2hOBkdWWj8gF"
        "lnN74jBaiaarwq2Mxve7IGY0h3c6vZuEkVr5/uCe3JzGCJYtBLbHuT/cO8WhcRiKdgqm4BTW8AW1ZUSF4Naz8Wq/DTIZGqgrBsdK"
        "EkNdU0OCagCth9iEwDKk2xPP2JdzKFb9NZIFf21DUbVek4p/ZQsZ2ilRbEx/XOewNzi3lmBif0bRqc+o+u1QxGGnHnp2ll+3Q8Vt"
        "ZWIFhcWW88WJvg3KwDpj7zCMhfBNMYIue2PVL4pieBFPQONkxPp0FEVv55DgX0yGmAJUUJuiG1aLClaxk9nuugChFW8jm+5vesjg"
        "uQLMYERv8qhbBZG/KMb3N1WF8Y9bI4FV5KAD+B7/kh7M+eCARlQFQu//8ZeflybaBmnkgnVDz+cE8FjKMv64joGakm8Lrgh29yp1"
        "LwbwhXeOm6AETzhfHKrP2zzjo1ika0cjslqhmaOIPiRywhBIUPdIxt7fvNZD1BaH54j1coznc41idgM8pYUfXr6q8StSaFfjV/rM"
        "ivNFldzXFjbWc6UApETPkt0dDYYyD1DOsTrLKGuNJgkWbT+xvcXi9gspMHTECjyTui8MFtEtRVo6uvXhWW9EnCYxS30wjLUkU51H"
        "WQpz6QI0KTRm5Fdp4vLoviGUVJAU8OaoUlOw32OQalvIEvFfouieIEvtyEjlZdgWOVgU4eGMdbzDjoPfvPqV8ffVXEWJJ64UIZ0H"
        "RfUTjsV7jRe6iBcjb4G7GPN8CFy2uL1d+Q9TViU2aqY3s252Z4hw+VJS6wERN+cI7zEotHNPHnARIC0myQZuMYNikTWaaU4G9rA7"
        "gjeUsPVUAYV2HeA7qJFk1GRFZZcMp8IyMmKdMVq7OnER1GmcDQWrnULHGa1Ps0cJ+evaChC/RErgcxQaQSFxE5tf0mRYCINld/Xa"
        "zcuXfvTx9RvzC/M3FxgVfsA1rQeMazio80cp6hK7xcGcabOWLNODzdtnFtm9nKGpvAkMbBkuARsYboDSvRiXlghC4LFHbwHsC+rb"
        "8lHxPlvLBaC8esczcu9qRsdCp+3fLuRAqhD6NqqRt5piULmMg7veBkIcZ771b8ePXeZwdPovwlAqzminnUNF5sSC1vIhAJUhBNWt"
        "zqlLHVvn1aBMic9nq7PSeX/cI5Kr4I8b2QqQ6yoeEfjzen8rG+qPhVaz5/5ubmb696X+8E42rgAZ+YhpuDzfQxE47fcKg4b1y1Xg"
        "KTDZQeWefi8MDR6t9rduwfPpVi3JKHPF7RetTkp94mqmysczyXHpxgbo4TCPV0tGscCPk38PF7+djVrDznLG3VEpwE9VLAlskc7B"
        "kaDUwK3Lly5/vHDz2vXr8xe5oJLVcoCZYVt5A7i5J3Z52/3ir1y4dvXq/IWb/J3+mpYOuu2fuHrt4/PXa+aV8x/d/ODjS+cvX7EX"
        "r126tFjvgNK5AaNP5VtUgw9nDbvK1n71CehyjDpth2uHaW/10QjDDYtun5O7rhpNvTOoxjuvMxrUV0GkALqj+3ysUobqc/Vt4vlJ"
        "dI82GPHyULjdY4bRcqVJGTYCDqaC6E+zEYzz+3i301ubg81Nsfnj1WF/ixPMUN/E/H/fC1dcMfRuSP8+WnjfivFbTn3GD9SVkjdE"
        "zvDEXzUq35aX3P+Ty2svjkR0cWbOt4D0xOj0iVGR9yRkUfReOl6/fn6arzlokM/E9kx66nOqwCfAWI910C9JiX/mAAEo6fAJWXbs"
        "OqmRh83dsamHFICCdbkFE5USDMbZGdSFLS/oEXx7NgRms45VdCT472SyPpqVEF7YNLgtT52pgWLe6WI7Myzba6DpFsgwWZLmm3kX"
        "P6AnoV+0gFi8BVy3JMUxN0fGFG7vhhuWtiNF4xfedpuzyn0/eVIPFxmVvBZbRA/jDqUfhI2PN3mi3oMZBykYjvE1qcxKwx91s2yQ"
        "/unMTByZtTVbsrPO05/pSo+nxBwVZCrxsQBqn5J8RIvP6DaFIKYpHGN1lpUIYgFFQI1wEHd6cD5j8+bLx4PNLcEpwqj0SMwDhZrR"
        "mAcZKdQeCVPeK0YO7VM+aAlTqE47UpTOC5jKhXEXD2NVtFg/koky+oWLTFZHrHskVJr8QYsnfLgfaJMWcS99PFqkgpOVFLKJn0sM"
        "LipG9NXJhuMQj18WJMO3VIacE3BxHNYAnt/qD9sVBdnF51mrKfoK9jx8iKGCS46zgkdno56ugGg8knxgN0oUsd6IYELZJ2dkRD5L"
        "5lFl6buvnlKd8vjFAu+9iSWmJNCYHqGvFptoZGUxrx7CZY0MPJeciVSNHoqC2HyQB9cTScHlv2k4pZpLWaPjIypfKRCzFOCw+5Tq"
        "rP91VCbbVMhYOrHNX5okiFGb4M8h/J7gafbFq326nbU2hpSERERDDwawCTuvP69MlkBf4j476FlSMPqOKY4KC5zabUA27aeitB6Y"
        "5cJ+wQzJJIqhovDswe3iKAkF9LdgPTgKs38MVddBx1nHaHvcOf4RoWYmcdczTyUgvWGb/FogMJsXOWlY04uccCFRTkEcnsIZRImv"
        "dip57uB1srjhAoOUEtTW0dqYEZxRSTzKUqG0FjK6N+BoukSiN73RItH+gJ6sdIbrIHP+VnwiPFw7RClk+4jiGOU+RW54fXAOUZFM"
        "YVV1w5mHReo/DdtgiDS4WjPetwOeRC7NteMwHh+InekZFhcNIv8KSKNCVfFiLK14HYkCvkAcZgWd9qOofMuLE8E4F7hlguKhVqeG"
        "dUUlBVa0oEwgffXi5YXrV87/SMw47bisH/cMmug27yMvTjG9hrJsqnwSSvOF9g7Qky7yq6l/0he8YEjrJ3QacNDPUz8Z9pPwd3Vy"
        "YrvVHBBaiX0AKJaq6OE9V24M/5aCYyTt4rNo/A4Efor746hW9iXzB7iRyT//Un5yO5MqG7R5UWjgd2nUUbEU5iV3N3PnnrzgeNLd"
        "D5tovbzrCqqdjJ/wqiZ2H3NM8H4taMlJMK1xFw6ncbd+F8u54b/SPvxThOcXo/kpCH2zW1KkoKA38nQtMW+6YgXN4YjKD6A0ccjH"
        "RdhptpuD8ZE/Lk/Tx/VNI1OdobNxxpWYQUnTfenH77zzzpE/xA/Td+S94s8cbZArAzxgcigdFe5JpRYId25Rx80hIx2fdE2I/Ib8"
        "wewyD3FcsZukUkWlKdjut2cWqdqdKyHw54PsTuCkitsyT7HDbqbi3745LGAxQflRAUwMSpy+2uEKpGwmllqjN85fXbh88/K1q8KS"
        "xmWVRsfKhSzec2GvsXezSdBXPeM3NSO6l1VUpiroyagPfEi6MlZP3GZVIKIrYyyiUHH5qVPgwIkB7TlXxw6F2xPgKPLwVOFP2enF"
        "WTkYlPJ5NZzqfFGhyCSsj9aKho0uPRpxfv2nboqYEHzjEfWEWwM1rp4DbgrQSCdOwipGexRPzc+DmNTHPrNEAML+wN6TY0aOH/bH"
        "KMnDPwtZF/MF++PD62MIltZJfNgxYtNoP2iy702FHjCLcq9CLNA0F3D09e9e/Vcdj6uf8Hf5oK1qIRSxi5ctNAMK72iij+QIXadD"
        "Dq5TiZTQ3gxXL6z2R6QgKISWr5tmRCeS/u7ckEYYn8qdTK5x4hpbmjbPAKVFBkqBA/xEYM5drtkBhaM9RIo6yrhKBkV9oq7wFPV7"
        "1O+snbbcObhOwZZFe+FwLk9UsNIZNyyQ8E7i+d8BSzoOekAD1gxuMGsCOcovlAQ/5TC8RhhTVwaSSAiJMTWGPSHSoowd6+pnM6sV"
        "LXFX32wuY2hqj2LNMFrhfYzqJDOx6G7D1oJUIIs580anDncrdICZsij+DVMEHTlWhO3BHHnEzE85snsZA2pAP4V1HSKTdtcbvq76"
        "7LGNQRse4Ng66vO7p1ECH4zfg78w2xv/XR2vd9879t8BCynnbA=="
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
        "l948/7pILTd++s4lTqF2qqPrcvsUe5dcdakuctfbaxsb0SWWcvGVpdUuLrflfLpDcJuVHd1e3TSvDTa6dNd3N24LX9z219mB2xb/"
        "voS8zjH8hueBw2TFd0qbnUr8hU1Ct9G+S6wReecehRQZi91BL90At/o7m1eVmoDZixdk8KLVoFsiHDj70V6ozNnvhXMZDEH3qF03"
        "aGJ6r+idSAG9DAV0tIpCADL2yXQ37uuyWgAA8e7QLvAW92HPPI1ro+XuHUDaYSmqGcrc4JxfZkQm8/0Gb/ML+40Gw/fFvR+JnLZB"
        "FdD5+SL2Dv1CW2KfS7HRUKYVKOcDTLH98lvWjcuXrly6Pm8PFjC69o4VrhdS+KlTrrTF276tF950LZ2/o1up7k99eSlnYYu3XUny"
        "q9DGxduuSPAmX+jFS1eujioWL2rB/MSK5u9C4bgXbYBSi259WBK/NceuT4MgJLws8O3DxG/0bGDhwsCERXh2wbgWCyBTRggOJ5PF"
        "VZybp0gqhAJvabs/aIBUl3oOluTI48xTfWgRbDXKm0xADI80L7fm6cLaXLu9I6I0DRg1WmTqbvNjJUHUVFKhbCkciqJJdEu52KnY"
        "dz2Eiv4s2hN+dM+dsw6IgL5NbE7YD7f9StRoDFwTKJ0QTNo4WlXXGad96t7BqVzzCURRFQfWWmMA24kwnEd10FLEYUTMd+2UjCvT"
        "D2yLgKVVweS2Xs8KWO3cc7frqnLXATgACuDB92eZyuxYWUcVLb9O1UAqW2QnEZI4q7Yt+8mV/XrZcU1Wo7OJwe4XBrs/arCj3f0E"
        "w96fcxzJ04l8k971pKK2vSoKNCZXVwAGM2QFBpzsBvY0zFnU4tLs3XGAjU4Ex9VBWOrFkt2s/rWs969srJ8U/CI6Jdk0EiRrIfFU"
        "kqCKIXSlzCd5JHIq5SQM4PmnzJP94fMvMlvvT00TlyTH5lBktXu3AVclIyL9eyVLKU+Oy92N6/KeyAh5JwvrE2QxoErNH73vFdsZ"
        "smQcmMgopOCcDmLGmJTkXi3BFDe0eX/7p8v3Qn86dzkVWwozGWe4SNJXmirTnQi+Cbkzgq5M84aMVJjVXTSkGxDtyqMwi5plLCsL"
        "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"
        "e3CE/7ILWeJMqzDs8d58rmJzToLv96Jd1sjF0Uq8hzHmHvW9CrOSVjzcS3Y5/wqCB/KSJ/cu9dHOF1A10SKTN6lYw2f4ugH6O8dm"
        "8XLfLvcjz2xUtrudS4F8rDtuy/C2dgZ+B2t2UCxIusNNcl9uwGC3j2t+40NhSTfJYMa+2iHLXVf2cCwmbX2NzT3DXmAJ1NheXO83"
        "o0W42N/jN/VsoJ9p26JjGsh+gEK0scHIJOXzSSvX5kff7POb/WauHYq+2ec3+y13hlHPVUfs32pGoaCZt2SmCtXRSVeGx9SD5upX"
        "ugmrs46ps+0oEXTnkVa9hre9b5Iq7L6iwe/QGH/dwMK/oeKPOzs1SAY9kDsDlo9OeS0bn4bmU+5o8olaDdYZDiukHsyPTE4d9CdC"
        "cGPCCUQmW+tCC+XNZfOhKJmnHHgzug5NkozrbsVrb1ExsEOATpW86L82/pXIeWtKtu+n771fXqcwqUnjpC3C8aS7g/n3F6SPvb2h"
        "6uTR6U3IWdp9RtFEV+8XwnEWDWlav3+VPWnwIne9ugdJ9n3ZSq0W2aq6azudpILTcQXOnhVCG8LAqbytGzSsC746GVLdq1/Rm6gj"
        "kZPdbJl9qnarnpkPsW4A+GhNgQz99fsuKM4YAW9uFsXPnUFsEKtRDCAz8tJxh8vYXxckYa78IOAmnxbkYTKF+FVfakjAd1Yj9X5O"
        "kYpw+I8Yo6vS6u8KAu9hNtb+45djbZFoaWbCURsrWmOyH2sUGn1MLPdi7U5/bflMd2v5zNLG7gDxvGUNqz+7aysy9dx4ar5TrbPt"
        "iQnz2iCmp8XGPYGmjGp3dRj8gogJwBcZ/+OX416TfEhtmSH9H5qrWDGtLfZPVWPPZm/ixgXvcwfhPFV0mzuImQR/p91sjdWzKfr0"
        "1dryszWD6GCaQpBVQ88P6gvJ4GW1GzjW5LBIowS6wRPliKihhxZuEk+FNtw1w2/wG2uLZ6HEuXjp9WB2+VT20bXham/n1rC7uNEb"
        "NFZzlcAVsoNej07vqBptzbgOZ97PXey+8oSLb924fOnarRtlXcL85GS9NTNTb7Un6u12uz4uP8fb9enJentM/muO11vNdr011ZQ3"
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
