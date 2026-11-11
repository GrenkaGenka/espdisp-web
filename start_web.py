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
        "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"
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
        "Z8Uodb2cp5A/LWIqv/H+U4mwzu8klp6ailRyrj3mxMXFRGCDKndbajzril/QhwAc3UcxgT0B3/4uWudUWc3LDeah7ZnVS6ZLlkQ5"
        "zOrAs1UqhmvzJnlszvdacPPoHti4O0Q61w802D+HDlBYL7qqraJK3Q1cHjVlvOfydhsDLT5aZ6cY26tIb3cCXZmlH80w1PfEBNlS"
        "OJ+KQWYPUe1J0QkLBknH8DbpU3naLR+VGW20ueaZmky1Dj6iMTTto+TtcjDjMhXpCM6N7dA3p9KzVlCBudjrgVWQeddGnQj//RDY"
        "70WlOjQevDnClNWCzFU52PsOaFFID4PxR/GuBeXaM6FwGgkRVqjPnrzvCNRDr+U9cin5hnho79+ey2B2jn1lZGe4CYWEUWU0BOdk"
        "Iz3tN/Si6cMtAfLZEfoXZh+LScrj7j3ghF0Ovr8nuPdwM14ws1Qp89SyDIQzB0kUiUIFTjE+stzbU15NlEzZ01W+Y4SSmdlMTIz0"
        "V7/VWpEAr4uG8aYFJXLwpkKCJ/CWV04lE3RsKZVC7rycHDN3jhyJrVU3ELYzYFApamqmPRts+ueoD5RCCeSuLXSp2pifNz+RHMOO"
        "df+qrRoVWSttP05jdJEz9SDa1x+0l5YOcleiDoD3C/KykelvCdGfpgXzcWy1Wr6OQUfqGMQRTfa9LYrA6Pbaa425zXML5N1Zcrj0"
        "QU0NI2fxUxhASmAgq1QkbJKwPShFYCJLFjsDKRTMYQjuxw08R17IGtXzmc4SWyyshob5b2ZMtriiUd+WyiIEsH5MwfuecvstwLuX"
        "8ncUKCLXm7aWmly9rHrg03TdCKjwITSpWNgGkz1YqSkSxFUttHL6L4iQMdXPRMS3zlxEcgZRbkmwsQ9mB4I7qTeUMCeCNjEntcIl"
        "GhjoZDyZnJbQTXaJMeAsp/zXbFQj431SucbbBCAitZLlkLktTl+p+Szgyeksx4OWqlR1IXNbJ4h0MFv6rZUFSjDeVIL8sNmkM9rV"
        "XDM4qrC9q6A3rcHSfDiJhZac69qcVj8YwEAieL3JzpvawuWPYwBK6jcOq944SuAA12EEttipMFiA8D9VmUtMS3E0gFPvUGWRFblW"
        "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"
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
