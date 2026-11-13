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
        "4gVuG1Viswj7DZ4GOyPisI2FgMow+gvgOEQ6tooT3Cx5vxZUkiXtbdaO777Jwo6g5ZeCgwA4RLQ5HZ90ilhXiNcvkO3OBTnKHTPq"
        "JblxRIkeTl5xQkaVh1QjSlAzQ60FCqzao7AsJ5fTueYScP0hl/hKZ63R+i4TvvMzoChoaiPzDmJN0jGLXiuvPPM9AHRU6X14Z4f0"
        "5p8VilvIl9q9dLSO6duykBJfsp7fcz/UtoZClQW37M186QuvgCMZxO/bxDxFtwVhiREpX36jHuhIFmuxho5VmICLGRU1/BHOz/bY"
        "WFBy2bC+5Op9bD+5LxWCH8ox/Aca0BMqjOItFJ2XDzj8YdfVwHtoU52xElAyo70nShxriHYWDC10sqY9p8HhWDRBZQYn7dQJyq6e"
        "u3Hi5AmWH6z+3yCPT42R9X4w9/17/2O6YcVkLbsj5q1j0hlK7BlcvHrurQtev0hY4Prdt879NaepC945d/U6Jdvc+2cusIwutYhk"
        "gu9/9XFwihOHhpQ/KL/3prNrV958/bpvHyadKos0DAA7ZLkTkZUvqET5PWfV09K+qfH5mB4+g9P2dm+tFwfTJ2DyMy/TAJkkUyHm"
        "j0lX/e2/kx7yHnaE0PotJkuzKgacASdvleRKnHDZUzGwEoEsaaR6tqpMGukz0uYRZCJVeiT+ZKyAwOWl7qtWsN/yE1cUrVu1fE7A"
        "rTEWaDi3jFPN3i3gLr1E5KGm9mAhmDW35yXvdlnyQt9dQqykGFSTSyC0G1StUfpaPBqhk1lTJ15VZwjnL5BmAePK5SteMsQt48QF"
        "7/wakd0O6SqfilX476YxTy3urMkNyND5d43ay2Qn3hW4ZtAPjfUNrZIlK6ncXMhsifc+wmPKSpP5/A66jdvh8ZIXmot/Q0Amu35o"
        "4n9JmFb5DfUu4dxxl075+0Gs5gP6d1vAsWA6RNzxGZeiEXs34/HlKF263uvHGWyCOLEhlsBe3v3P77x+4bok+R3L+pide0a5CN5n"
        "zzQH7Vs25QxvJG8DUYAHCslcfP2v3331ndd+ar/3jcTqiy7bZCrEWLl+kgFzLD5J1uqUU4nIOjzzh8bum6TBMNZhm9gKF4mpWJW+"
        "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"
        "QQ=="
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
