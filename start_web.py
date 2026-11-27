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
По заказу страницы (/api/events?want=...) там же ленты сенсоров ПК, погоды (Open-Meteo), календаря (ICS) и состояния
(«В эфире», микрофон, «Не беспокоить», таймер); координаты и календарь страница присылает в POST /api/config.

Скрипты и хуки с этого компьютера: POST /api/notify — своё уведомление («команда завершилась», CI), POST /api/state —
состояние; только loopback и только Content-Type: application/json (примеры — в README.md).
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
        "t7A8CtQ1q/XpVdmVSX1lmvIMOQnndkr4lYaqtn9jC6pRTUjVKJ38NVwenBJRfUr4PlSVnVBnkRKbyxgpTbwUPXJIzGlJo0sL4n5E"
        "+ThXx1TMYvXtT7EZslYJZc0vaj7LFZTDF1SEL1W3kUVamV4KRtF83kqRFyUaLbfGTFt7olGjfseR44dSn7mBLA0jj5KzxOczwpO8"
        "4DOHmO7wFllK3qcuCm7Qk9asa0ZporBWOc3G9Q+2a7fhA+2YV6sJ6176C17sFBGtzBLszFlvTPvr7dIYk7fO8EsK86AsuhH3YMXI"
        "kP2ijiQkfKuTZsaU8XaJZ4+zHWQy2+MyZlxqTMUVxu3SirBeoUnViKTgG81TFpok6V09STc5V7io0pzq+Er4q+BFv8ie/57gVExB"
        "qyWONhgc5R15zVY/BKAFtLBbX1iJzzp8Ly8n+F3I2/sTRoaIvF3W+8Mb6+leqFIpGE6xr1MqHmM8U/ACs7s0rJHH0RXndMLwCjWR"
        "9W3I83vG122d/dpV7GlSVyOGPnPn9IQfXO9PS/lhqo+kpw3ELnBjgLnc3uQkzaqD2Jni+1Mu5Snuy3ExGt/EyKOjUo4cgWdMpnJI"
        "q+xIgpt6TX9Q9IS/G1vdPBM6WZLNTg2ni5LNYhQXHD+tDJ/iYFcuWIriGcL1iH+cPkGduCFiU8gCbrxOFIxwCBA4lOhgYhbXs0nq"
        "aoqhrNeHxWCz1S6urMODYbyr9XodQ4oIE0h1tgN8b7XiwFSN+sJKkkpOqIHL8DK488bqjxEKHxQ24uU7DJW3F99dXBKQ9rtEV7Ds"
        "MOrkBWOSPOJ451RXaBqn2dNeW0Oj2niWVo1v6lTRFQn2MdubBWbJOeNGu0aWFu8Eg4t14dHz1L/2IrmGOx/mkUDh0++brWFra+Qn"
        "OlHV0hlqQ9VMJKJ7nTmxonHmV5lRnha9Esz4/n3zpXQ3OxPhRGmcLTDF1mBWVTUMV5sqqeG6JLiAUZsbTmOqtKHeGYU4equEidXe"
        "3gI5qcPr4PsXNwv8Va2sEtUtOUd3ZlzWpvZpCVPbx+Ne/f5rTfztInIGKgvOZd/J3s4uZHfkRhNdw2/UGJrPuiZ0g71JjfY0lv3a"
        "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"
        "kTKv"
    ),
    "espd.js": (
        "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"
    ),
    "scenes.js": (
        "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"
        "UaXeBSTF2Fcf9i+QRMI2669qzknTDbmHXbyjlgYEHMVmMc2kFNDwMUK+ZvCcyLwqMlc6K8Gb6wX/DVBptV8LFT3aRbqRSOU4nyGd"
        "sHvHaTipsNSR59njAWAdg0KtVzZFQQ3mUtXG27y6s20Ma9whzPDrpYJKNREANiAUbAwjNmUf4U909ypxdRvRndF4sKNmWYVAi/T7"
        "H5m0H16+stxfNfcYXl4dDldz5V3ZGoyd99pr/Z2K5WSVZcBMdKSt7YNeZG1yQPi3LXlBXuKK26q8J2ZFlZg3y82Nnw8qPr8tcxDH"
        "N4GIiRehBXjTeoHUVC/P+wKYfj7KXvxvwWIwyeN/YtKTisdNYq5Rj55kR788hUO2hPpDEx98oLbP6hEq18iHPfHbMpKyHsXEIkTg"
        "gHV57TW9px3pOP22kxyosY5h3GywVocekdHu3eyPXnNnVg8u6UhD2XBUEEf5KuI1+6urg91KJF0p6S16Gl2K5gQaEYcXGeGHp5bQ"
        "rV6k1lDLIePknI0hVpu407fL5M35BWS+U6sdoWiwsZZ2/Qj41lE3QsYi04lUthaYY0kkzSjJkmWF1mFg3hbrLnCNjc6Rrl5zT7t5"
        "4XqYP3RtuHaMouGjZSacGrE0zRbwq6efaHbKJyW5OvzRDeZsCJN1NO7MyrVR1Sk8nA3E0luUL3EbLJP65PsK90hd7z8ZIQlxf3wd"
        "fVFte+qSsuU6T0YjtDzG55FPHJNouSJOh0I8V6yn8uaWistb9e3QhmqawPxfypPS9xwRPikk8BP6G2/IyKimVOUUOXVYHkBNz/J7"
        "rtbbmhX96QeyrWyPTSGFY+Pn1Nh9od4DjXo9dTxyhlEzTVczyn22l33zjxqzqrHBd7QOnoyTpMcuYWLM8Z1ecD5ra6SxNuYr+rkR"
        "Po7b4fMwPVYdKrNlppIz+t8Shv8OdVG/tjQ1aQ02+/3V/s6Y0qMNDYVfHTOVg/v0lI4TxLFmxA0eJCdgTror5vlsBkJ7fOQD94jP"
        "AeM+YnkcGdmaNf0Maz3Q/ErEA2aDwlHA1RPIDS8+7w4CWrIcSdhUYGvOBW/isi1Tyzh5MuyucsRp+W0qv99uDW8MKppET5kJ2lv1"
        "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"
        "BVs/0tGJNMW1xB3LiQo3+f8X6i4FDw=="
    ),
    "encoder.js": (
        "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"
        "OI7wW/kuBAjn+UyXJ1y3UvgHi4tBXQ=="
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
# Ленты FEEDS (сенсоры, погода, календарь, состояние) клиент заказывает сам: /api/events?want=sensors,weather. Их потоки
# работают, только пока ленту кто-то слушает; status по ним и сами данные получают только заказавшие.

SOURCES = ("media", "notify")
# лента -> имя события SSE. Лента «status» («В эфире», микрофон, «Не беспокоить», таймер) идёт событием state:
# имя status уже занято доступностью источников
FEEDS = {"sensors": "sensors", "weather": "weather", "calendar": "calendar", "status": "state"}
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
        self.feeds["status"] = {}
        self.state_auto, self.state_manual = {}, {}  # лента status: найденное само и заданное через POST /api/state
        self.config = {"coords": "", "ics": ""}  # от страницы (POST /api/config): координаты погоды, источник календаря
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу
        # «что-то поменялось» для потоков лент: подключился/ушёл клиент, страница прислала настройки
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

    def set_config(self, **kw):
        with self.lock:
            self.config.update(kw)
        self.changed()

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

    def _push_state(self):  # замок взят
        st = dict(self.state_auto, **self.state_manual)
        if self.feeds["status"] != st:
            self.feeds["status"] = st
            self._put(FEEDS["status"], st, "status")
        return st

    def set_state_auto(self, auto):
        """Найденное само (микрофон, «Не беспокоить»); заданное через POST /api/state важнее."""
        with self.lock:
            self.state_auto = auto
            return self._push_state()

    def merge_state(self, upd, reset=False):
        """POST /api/state: upd — поля ленты status, None — убрать заданное (снова найденное само). reset — убрать всё."""
        with self.lock:
            if reset:
                self.state_manual = {}
            for k, v in upd.items():
                if v is None:
                    self.state_manual.pop(k, None)
                else:
                    self.state_manual[k] = v
            return self._push_state()

    def get_state(self):
        with self.lock:
            return dict(self.feeds["status"])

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


class Retry(Unavailable):
    """Недоступно сейчас, повторить через retry с (сеть, файл календаря)."""

    def __init__(self, reason, hint="", retry=120):
        super().__init__(reason, hint)
        self.retry = retry


def feed_worker(feed, tick, wake=True):
    """Поток ленты feed. tick(state) — один шаг, возвращает паузу до следующего (с). Работает, только пока ленту кто-то
    слушает. wake — будить раньше срока, когда подключился клиент или страница прислала настройки (погода, календарь)."""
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
            delay = getattr(e, "retry", 60)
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


# Погода: Open-Meteo (без ключа). Уходят только широта и долгота (округлённые до 0,01° — ~1 км), раз в 15 минут
# и только пока ленту слушают и координаты заданы.
WEATHER_EVERY = 15 * 60
OPEN_METEO = "https://api.open-meteo.com/v1/forecast"


def wmo_kind(code):
    """Код погоды WMO (Open-Meteo weather_code) -> clear | partly | cloudy | fog | rain | snow | storm."""
    try:
        code = int(code)
    except (TypeError, ValueError):
        return "cloudy"
    if code in (0, 1):
        return "clear"
    if code == 2:
        return "partly"
    if code in (45, 48):
        return "fog"
    if 51 <= code <= 67 or 80 <= code <= 82:  # морось, дождь, ледяной дождь, ливни
        return "rain"
    if 71 <= code <= 77 or code in (85, 86):
        return "snow"
    if code in (95, 96, 99):
        return "storm"
    return "cloudy"


def parse_coords(s):
    """«55.75, 37.62» -> (55.75, 37.62, ""); после чисел можно дописать название места: «55.75, 37.62 Москва».
    Дробь — через точку, как у parseCoords в scenes.js. Неверное — None."""
    m = re.match(r"\s*(-?\d+(?:\.\d+)?)[\s,;]+(-?\d+(?:\.\d+)?)\s*[,;]?\s*(.*)$", str(s or ""), re.S)
    if not m:
        return None
    lat, lon = float(m.group(1)), float(m.group(2))
    if abs(lat) > 90 or abs(lon) > 180:
        return None
    return lat, lon, m.group(3).strip()[:60]


def weather_url(lat, lon):
    q = {"latitude": f"{lat:.2f}", "longitude": f"{lon:.2f}",
         "current": "temperature_2m,apparent_temperature,relative_humidity_2m,weather_code,wind_speed_10m,is_day",
         "hourly": "temperature_2m", "daily": "temperature_2m_max,temperature_2m_min,sunrise,sunset",
         "timezone": "auto", "timeformat": "unixtime", "forecast_days": "2", "wind_speed_unit": "ms"}
    return OPEN_METEO + "?" + urllib.parse.urlencode(q)


def parse_open_meteo(j, place=""):
    """Ответ Open-Meteo (timeformat=unixtime) -> событие weather. Температуры — °C, ветер — м/с, время — мс Unix."""
    cur, hourly, daily = j["current"], j.get("hourly") or {}, j.get("daily") or {}
    r1 = lambda v: None if v is None else round(float(v), 1)
    now = int(cur["time"])
    times, temps = hourly.get("time") or [], hourly.get("temperature_2m") or []
    i = next((k for k, t in enumerate(times) if t + 3600 > now), len(times))  # час, в котором сейчас
    out = {"temp": r1(cur["temperature_2m"]), "feels": r1(cur.get("apparent_temperature")),
           "code": wmo_kind(cur.get("weather_code")), "wind": r1(cur.get("wind_speed_10m")),
           "humidity": None if cur.get("relative_humidity_2m") is None else round(cur["relative_humidity_2m"]),
           "hi": r1((daily.get("temperature_2m_max") or [None])[0]), "lo": r1((daily.get("temperature_2m_min") or [None])[0]),
           "hours": [r1(t) for t in temps[i:i + 12]], "isDay": bool(cur.get("is_day")),
           "sunrise": int((daily.get("sunrise") or [0])[0]) * 1000 or None, "sunset": int((daily.get("sunset") or [0])[0]) * 1000 or None}
    out = {k: v for k, v in out.items() if v is not None}
    if place:
        out["place"] = place
    out["time"] = now * 1000
    return out


def fetch_json(url, timeout=15, limit=1 << 20):
    import urllib.request
    req = urllib.request.Request(url, headers={"User-Agent": "espdisp-web"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read(limit))


def weather_tick(state):
    with HUB.lock:
        co = parse_coords(HUB.config.get("coords"))
    if not co:
        raise Retry("не заданы координаты", "широта и долгота — в настройках сцены «Погода» (например, 55.75, 37.62)", 600)
    key = (round(co[0], 2), round(co[1], 2), co[2])
    age = time.time() - state.get("at", 0)
    if state.get("key") == key and age < WEATHER_EVERY:
        return WEATHER_EVERY - age
    try:
        data = parse_open_meteo(fetch_json(weather_url(co[0], co[1])), co[2])
    except (OSError, ValueError, KeyError, TypeError) as e:
        code = getattr(e, "code", None)
        raise Retry("Open-Meteo не ответил" + (f" (HTTP {code})" if code else ""), "нет интернета? повтор через 2 минуты")
    state["key"], state["at"] = key, time.time()
    HUB.push_feed("weather", data)
    HUB.set_status("weather", True)
    return WEATHER_EVERY


# Календарь: ICS по ссылке (http/https/webcal) или файл .ics. Разбор — минимальный: VEVENT, DTSTART/DTEND (UTC, TZID,
# «плавающее» местное время, весь день), DURATION, повторы RRULE FREQ=DAILY/WEEKLY(+BYDAY)/MONTHLY/YEARLY с INTERVAL,
# COUNT, UNTIL, EXDATE и перенесённые экземпляры (RECURRENCE-ID). Повторы сложнее (BYMONTHDAY, BYSETPOS, «второй
# вторник» и т. п.) пропускаются целиком. TZID — через zoneinfo; если zoneinfo его не знает (Windows без пакета tzdata,
# имена Outlook вроде «Russian Standard Time») — смещение STANDARD из VTIMEZONE файла (без перехода на летнее время),
# а без него — местное время.
CAL_EVERY, CAL_AHEAD_H, CAL_MAX, CAL_LIMIT = 10 * 60, 48, 100, 8 << 20
WEEKDAYS = ("MO", "TU", "WE", "TH", "FR", "SA", "SU")


def ics_lines(text):
    """Строки ICS со склеенными переносами (продолжение начинается с пробела или табуляции)."""
    out = []
    for raw in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if raw[:1] in (" ", "\t") and out:
            out[-1] += raw[1:]
        elif raw.strip():
            out.append(raw)
    return out


def ics_prop(line):
    """'DTSTART;TZID="Europe/Moscow":20261127T100000' -> ("DTSTART", {"TZID": "Europe/Moscow"}, "20261127T100000")."""
    quoted, cut = False, -1
    for i, ch in enumerate(line):
        if ch == '"':
            quoted = not quoted
        elif ch == ":" and not quoted:
            cut = i
            break
    if cut < 0:
        return None
    parts = re.findall(r'(?:[^;"]|"[^"]*")+', line[:cut])
    if not parts:
        return None
    params = {}
    for p in parts[1:]:
        k, _, v = p.partition("=")
        params[k.strip().upper()] = v.strip().strip('"')
    return parts[0].strip().upper(), params, line[cut + 1:]


def ics_text(v):
    """Снять экранирование TEXT: \\n -> перенос, \\, \\; \\\\ -> как есть."""
    return re.sub(r"\\([nN,;\\])", lambda m: "\n" if m.group(1) in "nN" else m.group(1), v or "").strip()


def ics_offset(v):
    """«+0300» / «-0530» -> datetime.timezone."""
    import datetime
    m = re.fullmatch(r"([+-])(\d{2})(\d{2})(\d{2})?", (v or "").strip())
    if not m:
        return None
    d = datetime.timedelta(hours=int(m.group(2)), minutes=int(m.group(3)), seconds=int(m.group(4) or 0))
    return datetime.timezone(d if m.group(1) == "+" else -d)


def ics_zone(tzid, fallback):
    """TZID -> tzinfo: zoneinfo, иначе смещение из VTIMEZONE файла (fallback), иначе None — местное время."""
    try:
        import zoneinfo
        return zoneinfo.ZoneInfo(tzid.strip().lstrip("/"))
    except Exception:  # нет zoneinfo (Python 3.8), нет tzdata (Windows), имя не из базы IANA
        return fallback.get(tzid)


def ics_time(value, params, zones):
    """Значение DTSTART/DTEND/RECURRENCE-ID/EXDATE -> (наивное время, tzinfo или None — местное, весь день). None — не разобралось."""
    import datetime
    v = (value or "").strip()
    try:
        if params.get("VALUE") == "DATE" or re.fullmatch(r"\d{8}", v):
            return datetime.datetime.strptime(v[:8], "%Y%m%d"), None, True
        m = re.fullmatch(r"(\d{8}T\d{4})(\d{2})?(Z)?", v)
        if not m:
            return None
        dt = datetime.datetime.strptime(m.group(1) + (m.group(2) or "00"), "%Y%m%dT%H%M%S")
    except ValueError:
        return None
    if m.group(3):
        return dt, datetime.timezone.utc, False
    return dt, ics_zone(params["TZID"], zones) if params.get("TZID") else None, False


def ics_ms(dt, tz):
    """Наивное время в поясе tz (None — местное) -> мс Unix."""
    return int((dt.replace(tzinfo=tz) if tz else dt).timestamp() * 1000)


def ics_duration(v):
    """DURATION «P1DT2H30M», «PT45M», «P1W» -> timedelta или None."""
    import datetime
    m = re.fullmatch(r"([+-])?P(?:(\d+)W)?(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?", (v or "").strip())
    if not m:
        return None
    w, d, h, mi, s = (int(x or 0) for x in m.groups()[1:])
    td = datetime.timedelta(weeks=w, days=d, hours=h, minutes=mi, seconds=s)
    return -td if m.group(1) == "-" else td


def rrule_starts(rule, start, tz, until_end, zones):
    """Начала повторов (мс) правила rule от наивного start в поясе tz, пока не дошли до until_end (мс). None — правило
    не поддерживается (серию пропустить). COUNT считает и экземпляры до окна, как требует RFC 5545."""
    import datetime
    r = {}
    for p in rule.upper().split(";"):
        k, _, v = p.partition("=")
        if k:
            r[k.strip()] = v.strip()
    freq = r.get("FREQ")
    days = [d for d in r.get("BYDAY", "").split(",") if d]
    if (set(r) - {"FREQ", "INTERVAL", "COUNT", "UNTIL", "BYDAY", "WKST"} or freq not in ("DAILY", "WEEKLY", "MONTHLY", "YEARLY")
            or (days and freq not in ("DAILY", "WEEKLY")) or any(d not in WEEKDAYS for d in days)):
        return None
    try:
        interval = max(1, int(r.get("INTERVAL") or 1))
        count = int(r["COUNT"]) if "COUNT" in r else None
    except ValueError:
        return None
    until = None
    if "UNTIL" in r:
        u = ics_time(r["UNTIL"], {}, zones)
        if not u:
            return None
        until = ics_ms(u[0] + datetime.timedelta(days=1), tz) - 1 if u[2] else ics_ms(u[0], u[1] if u[1] else tz)
    wd = sorted(WEEKDAYS.index(d) for d in days)

    def candidates():
        k = 0
        while True:
            if freq == "DAILY":
                d = start + datetime.timedelta(days=k * interval)
                if not wd or d.weekday() in wd:
                    yield d
            elif freq == "WEEKLY":
                week = start - datetime.timedelta(days=start.weekday()) + datetime.timedelta(weeks=k * interval)
                for x in wd or [start.weekday()]:
                    d = week + datetime.timedelta(days=x)
                    if d >= start:
                        yield d
            else:
                months = k * interval * (12 if freq == "YEARLY" else 1)
                y, mo = divmod(start.month - 1 + months, 12)
                try:
                    yield start.replace(year=start.year + y, month=mo + 1)
                except ValueError:  # 31-е в коротком месяце, 29 февраля — пропуск, как у календарей
                    pass
            k += 1

    out, n = [], 0
    for i, d in enumerate(candidates()):
        ms = ics_ms(d, tz)
        if i > 50000 or (until is not None and ms > until) or (count is not None and n >= count) or ms >= until_end:
            break
        n += 1
        out.append(ms)
    return out


def parse_ics(text, start_ms, end_ms, limit=CAL_MAX):
    """ICS -> события, пересекающие [start_ms, end_ms): [{start, end, title, where?, allDay?}] по времени начала."""
    import datetime
    comps, stack, zones, tzid = [], [], {}, None
    for line in ics_lines(text):
        p = ics_prop(line)
        if not p:
            continue
        name, params, value = p
        if name == "BEGIN":
            stack.append(value.strip().upper())
            if stack[-1] == "VEVENT":
                comps.append({})
            continue
        if name == "END":
            if stack:
                stack.pop()
            continue
        cur = stack[-1] if stack else ""
        if cur == "VEVENT" and comps:  # свойства VALARM внутри VEVENT сюда не попадают: там cur == "VALARM"
            comps[-1].setdefault(name, []).append((params, value))
        elif cur == "VTIMEZONE" and name == "TZID":
            tzid = value.strip()
        elif cur == "STANDARD" and name == "TZOFFSETTO" and tzid and tzid not in zones:
            off = ics_offset(value)
            if off:
                zones[tzid] = off
    first = lambda ev, k: (ev.get(k) or [({}, "")])[0]
    singles, series, moved = [], [], set()
    for ev in comps:
        if ics_text(first(ev, "STATUS")[1]).upper() == "CANCELLED":
            continue
        st = ics_time(first(ev, "DTSTART")[1], first(ev, "DTSTART")[0], zones)
        if not st:
            continue
        dt0, tz, all_day = st
        s0 = ics_ms(dt0, tz)
        en = ics_time(first(ev, "DTEND")[1], first(ev, "DTEND")[0], zones) if "DTEND" in ev else None
        dur = ics_duration(first(ev, "DURATION")[1]) if "DURATION" in ev else None
        if en:
            length = ics_ms(en[0], en[1]) - s0
        elif dur is not None:
            length = int(dur.total_seconds() * 1000)
        else:
            length = 86400000 if all_day else 0
        item = {"title": ics_text(first(ev, "SUMMARY")[1])[:200] or "(без названия)"}
        where = ics_text(first(ev, "LOCATION")[1])[:200]
        if where:
            item["where"] = where
        if all_day:
            item["allDay"] = True
        uid = first(ev, "UID")[1].strip()
        if "RECURRENCE-ID" in ev:
            rid = ics_time(first(ev, "RECURRENCE-ID")[1], first(ev, "RECURRENCE-ID")[0], zones)
            if rid:
                moved.add((uid, ics_ms(rid[0], rid[1] if rid[1] else tz)))
        if "RRULE" in ev and "RECURRENCE-ID" not in ev:
            starts = rrule_starts(first(ev, "RRULE")[1], dt0, tz, end_ms, zones)
            if starts is None:
                continue  # повтор сложнее поддерживаемого — серию пропускаем
            ex = set()
            for params, value in ev.get("EXDATE", []):
                for v in value.split(","):
                    t = ics_time(v, params, zones)
                    if t:
                        ex.add(ics_ms(t[0], t[1] if t[1] or t[2] else tz))
            series.append((uid, [s for s in starts if s not in ex], length, item))
        else:
            singles.append((s0, length, item))
    out = [dict(item, start=s, end=s + length) for s, length, item in singles]
    for uid, starts, length, item in series:
        out += [dict(item, start=s, end=s + length) for s in starts if (uid, s) not in moved]
    # пересекает окно; событие без длительности — если начало в окне
    out = [e for e in out if (e["end"] > start_ms and e["start"] < end_ms) or (e["start"] == e["end"] and start_ms <= e["start"] < end_ms)]
    out.sort(key=lambda e: (e["start"], e["end"], e["title"]))
    return [{k: e[k] for k in ("start", "end", "title", "where", "allDay") if k in e} for e in out[:limit]]


def load_ics(src):
    """Текст ICS по ссылке (http, https, webcal) или из файла (путь или file://). Ошибки — Retry с понятной причиной."""
    import urllib.error
    import urllib.request
    try:
        if re.match(r"(?i)(https?|webcal)://", src):
            url = re.sub(r"(?i)^webcal://", "https://", src)
            req = urllib.request.Request(url, headers={"User-Agent": "espdisp-web"})
            with urllib.request.urlopen(req, timeout=20) as r:
                data = r.read(CAL_LIMIT + 1)
        else:
            path = pathlib.Path(urllib.request.url2pathname(src[7:]) if src.lower().startswith("file://") else src).expanduser()
            with open(path, "rb") as f:
                data = f.read(CAL_LIMIT + 1)
    except urllib.error.HTTPError as e:
        raise Retry(f"календарь не загрузился: HTTP {e.code}", "проверьте ссылку ICS")
    except FileNotFoundError:
        raise Retry("нет файла календаря", "проверьте путь к файлу .ics")
    except PermissionError:
        raise Retry("нет доступа к файлу календаря", "")
    except (OSError, ValueError):
        raise Retry("календарь не загрузился: нет связи", "повтор через 2 минуты")
    if len(data) > CAL_LIMIT:
        raise Retry("календарь больше 8 МБ", "")
    text = data.decode("utf-8-sig", "replace")
    if "BEGIN:VCALENDAR" not in text.upper():
        raise Retry("это не календарь ICS", "нужна ссылка на файл .ics (iCal), а не на веб-страницу календаря")
    return text


def calendar_tick(state):
    import datetime
    with HUB.lock:
        src = (HUB.config.get("ics") or "").strip()
    if not src:
        state.pop("text", None)
        raise Retry("не задан календарь", "ссылка ICS или путь к файлу .ics — в редакторе сцены, блок «Данные с компьютера»", 600)
    age = time.time() - state.get("at", 0)
    if state.get("src") != src or age >= CAL_EVERY:
        state["text"] = load_ics(src)
        state["src"], state["at"], age = src, time.time(), 0
    day0 = datetime.datetime.now().replace(hour=0, minute=0, second=0, microsecond=0)
    HUB.push_feed("calendar", {"events": parse_ics(state["text"], int(day0.timestamp() * 1000),
                                                   now_ms() + CAL_AHEAD_H * 3600 * 1000)})
    HUB.set_status("calendar", True)
    return min(CAL_EVERY - age, 300)  # окно «сегодня + 48 ч» сдвигается и без перезагрузки


# Состояние (лента status): {onair?, mic?: on|muted|off, dnd?, timer?: {start, dur, label?, kind?}} — start в мс Unix,
# dur в мс. Задаётся через POST /api/state (хук оболочки, Stream Deck); само находится только то, что дёшево и надёжно:
# macOS — микрофон (CoreAudio: устройство ввода по умолчанию кем-то занято) и ручной режим «Не беспокоить»/фокус
# (~/Library/DoNotDisturb/DB/Assertions.json, нужен Full Disk Access; фокус по расписанию не виден);
# Windows — микрофон (кто-то сейчас пишет — по журналу доступа CapabilityAccessManager в реестре).
STATE_EVERY = 2
MIC_STATES = ("on", "muted", "off")


def parse_state(obj, now=None):
    """Тело POST /api/state -> (поля, reset). None у поля — убрать заданное. Ошибка — ValueError с пояснением.
    Таймер: dur в мс или sec/min для удобства; start по умолчанию — сейчас."""
    if not isinstance(obj, dict):
        raise ValueError("нужен объект JSON")
    extra = set(obj) - {"onair", "mic", "dnd", "timer", "reset"}
    if extra:
        raise ValueError("неизвестные поля: " + ", ".join(sorted(extra)))
    out = {}
    for k in ("onair", "dnd"):
        if k in obj:
            if obj[k] is not None and not isinstance(obj[k], bool):
                raise ValueError(f"{k}: true, false или null")
            out[k] = obj[k]
    if "mic" in obj:
        if obj["mic"] is not None and obj["mic"] not in MIC_STATES:
            raise ValueError("mic: on, muted, off или null")
        out["mic"] = obj["mic"]
    if "timer" in obj:
        t = obj["timer"]
        if t is not None:
            if not isinstance(t, dict) or set(t) - {"start", "dur", "sec", "min", "label", "kind"}:
                raise ValueError("timer: {start?, dur | sec | min, label?, kind?} или null")
            num = lambda v: isinstance(v, (int, float)) and not isinstance(v, bool)
            dur = t.get("dur") if num(t.get("dur")) else t["sec"] * 1000 if num(t.get("sec")) else t["min"] * 60000 if num(t.get("min")) else None
            if dur is None or not 0 < dur <= 7 * 86400000:
                raise ValueError("timer: длительность dur (мс), sec или min — больше нуля и не больше недели")
            if "start" in t and not num(t["start"]):
                raise ValueError("timer.start: мс Unix")
            timer = {"start": int(t.get("start") or now or now_ms()), "dur": int(dur)}
            for k, n in (("label", 80), ("kind", 20)):
                if t.get(k) is not None:
                    if not isinstance(t[k], str):
                        raise ValueError(f"timer.{k}: строка")
                    timer[k] = t[k][:n]
            t = timer
        out["timer"] = t
    return out, obj.get("reset") is True


def dnd_from_assertions(obj):
    """Assertions.json macOS -> включён ли фокус/«Не беспокоить» вручную (есть записи storeAssertionRecords)."""
    return any(d.get("storeAssertionRecords") for d in (obj or {}).get("data") or [] if isinstance(d, dict))


def mic_in_use(pairs):
    """[(LastUsedTimeStart, LastUsedTimeStop)] из журнала доступа Windows -> пишет ли кто-то микрофон сейчас."""
    return any(start and not stop for start, stop in pairs)


class MacState:
    def __init__(self):
        import ctypes

        class Addr(ctypes.Structure):
            _fields_ = [("sel", ctypes.c_uint32), ("scope", ctypes.c_uint32), ("elem", ctypes.c_uint32)]
        self.c, self.Addr = ctypes, Addr
        self.ca = ctypes.CDLL("/System/Library/Frameworks/CoreAudio.framework/CoreAudio")

    def _u32(self, obj, sel, scope="glob"):
        c = self.c
        a = self.Addr(*(struct.unpack(">I", x.encode())[0] for x in (sel, scope)), 0)
        if not self.ca.AudioObjectHasProperty(obj, c.byref(a)):
            return None
        v, size = c.c_uint32(), c.c_uint32(4)
        return v.value if self.ca.AudioObjectGetPropertyData(obj, c.byref(a), 0, None, c.byref(size), c.byref(v)) == 0 else None

    def mic(self):
        dev = self._u32(1, "dIn ")  # kAudioObjectSystemObject, kAudioHardwarePropertyDefaultInputDevice
        if not dev:
            return None
        running = self._u32(dev, "gone")  # kAudioDevicePropertyDeviceIsRunningSomewhere
        if running is None:
            return None
        return ("muted" if self._u32(dev, "mute", "inpt") else "on") if running else "off"

    @staticmethod
    def dnd():
        try:
            return dnd_from_assertions(json.loads((pathlib.Path.home() / "Library/DoNotDisturb/DB/Assertions.json").read_bytes()))
        except (OSError, ValueError, AttributeError):
            return None  # нет Full Disk Access или другая версия macOS — не знаем

    def read(self):
        return {"mic": self.mic(), "dnd": self.dnd()}


def win_mic():
    import winreg
    base = r"Software\Microsoft\Windows\CurrentVersion\CapabilityAccessManager\ConsentStore\microphone"
    pairs = []

    def scan(path):
        try:
            key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, path)
        except OSError:
            return
        with key:
            i = 0
            while True:
                try:
                    name = winreg.EnumKey(key, i)
                except OSError:
                    break
                i += 1
                if name == "NonPackaged":
                    scan(path + "\\" + name)
                    continue
                try:
                    with winreg.OpenKey(key, name) as k:
                        pairs.append((winreg.QueryValueEx(k, "LastUsedTimeStart")[0], winreg.QueryValueEx(k, "LastUsedTimeStop")[0]))
                except OSError:
                    pass
    scan(base)
    return "on" if mic_in_use(pairs) else "off"


def state_tick(state):
    HUB.set_status("status", True)  # POST /api/state работает всегда
    if sys.platform == "darwin":
        if "mac" not in state:
            try:
                state["mac"] = MacState()
            except OSError:
                state["mac"] = None
        auto = state["mac"].read() if state["mac"] else {"dnd": MacState.dnd()}
    elif sys.platform == "win32":
        try:
            auto = {"mic": win_mic()}
        except (ImportError, OSError):
            auto = {}
    else:
        return 3600
    HUB.set_state_auto({k: v for k, v in auto.items() if v is not None})
    return STATE_EVERY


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
    ticks = {"sensors": (sensors_tick, False), "weather": (weather_tick, True), "calendar": (calendar_tick, True),
             "status": (state_tick, True)}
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
        if url.path in ("/api/events", "/api/cover", "/api/icon", "/api/state"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            q = urllib.parse.parse_qs(url.query)
            if url.path == "/api/events":
                return self._events([f for v in q.get("want", []) for f in v.split(",")])
            if url.path == "/api/state":
                return self._json(200, HUB.get_state())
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

    def _post_json(self, page_only=False):
        """Тело POST /api/... (объект JSON) или None — тогда ответ с ошибкой уже отправлен.
        Только с этого компьютера (loopback) и с Content-Type: application/json: простую форму или fetch no-cors чужой
        сайт так не пошлёт, а на JSON браузер сначала спросит OPTIONS, которого тут нет. Host и Origin — как у /api/events
        (Origin, если есть, — только страница espdisp; curl и скрипты его не шлют). page_only — Origin обязателен."""
        if (self.client_address[0] not in ("127.0.0.1", "::1", "::ffff:127.0.0.1") or not self._local_only()
                or (page_only and not self._origin_ok())):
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
        if url.path in ("/api/notify", "/api/state", "/api/config"):
            obj = self._post_json(page_only=url.path == "/api/config")
            if obj is None:
                return None
            try:
                if url.path == "/api/notify":
                    note = parse_notify(obj, seq=next(NOTIFY_SEQ))
                    HUB.add_note(note)
                    return self._json(200, {"ok": True, "id": note["id"]})
                if url.path == "/api/state":
                    upd, reset = parse_state(obj)
                    return self._json(200, {"ok": True, "state": HUB.merge_state(upd, reset)})
                cfg = {k: obj[k] for k in ("coords", "ics") if k in obj}
                if any(not isinstance(v, str) or len(v) > 2000 for v in cfg.values()) or set(obj) - {"coords", "ics"}:
                    raise ValueError("ожидается {coords?: строка, ics?: строка}")
                HUB.set_config(**{k: v.strip() for k, v in cfg.items()})
                return self._json(200, {"ok": True})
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
