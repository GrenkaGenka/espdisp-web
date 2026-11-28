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
        "Mn9BLin8uz7e2nzr1P8D+xeUrQ=="
    ),
    "espd.js": (
        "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"
    ),
    "scenes.js": (
        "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"
        "3k6f1vPNgcYSJIYN2H2BNINnzrV9GeEE/KrAdCn4+Up3y2x83ADwtr17rWOKWpa7tSakhcPZHKfLXyq8iUT8H2c8Lh/9TOImPFdC"
        "GHix6yxUboguW4oe/Z3vnyAKibuyQzUbgkWiojvP7QQC5dMgZZyNXVSwWat4EarwEwfLcos3xC3k3uMP1CB9JCQEXfw5HTw+Jyzv"
        "D8xp9FQY3IDcA2cBJOYclUE56MnJGywv+oE52J6i4qYCa4NmNfKUBImKQJ3/HZKukqa7Fhfgl+LxlkriJ+4w9zRL6WeJMz58SODj"
        "trHLTj4g/gCSN9AT1ZwaA8aj31KUrM9sskAf1icJQWtxDR9IG+kmI6oxl2JpqaPhC2rrV6wk2zQmdQ9d0K7ubBGtc2OX6vJBUaqQ"
        "oopWccEk5FTWqD1duBIQNzpnm7cyvtn89Aw82bqEQukFlkCQKRgIhwz32tilsfscapgfGHnMWe7cy2jcPJ8uZFNZew9DjD3sKKDr"
        "SG9Mt2hxHMTuFv511BN96dKx3nlHGjZgeyBW223SHHE4HKFgcqFgGTQ78yXz9cAHEaWox+GvNBLjZ4/fbnmrRpSQ9yTgnj8rf3z7"
        "35pRQSOrbfTOw7goq/BdhxSBSeaOOXZ+SBo3ouhkAuIhO9L6VYl289jBWavWNYBUuPqd5xrNhueDeemv3njp0vlXXsTRKEyCIaPz"
        "E9+ablea5SZcLr+1NF0rl5d4uVKdKlfacrnSXqzq3ZXlmaa9u1Jfqk9IZAazJMQuTNRU9dzVi8+/jKomvmWKn9IKqp1ypzzDy0bV"
        "3F/k5dRStV4hXu232tO1enlFGrNSNy3jZafTbFerWu30Uq0dVOvV+sqVq9fPX5Vqy+1yrSwfVarlRrkul0vladuYpfJyeZqXtU6l"
        "Vm7bds3oGDSb1bI2Zqpdna5UR1V76cp3Ll28LtXW264zzU6tVpFqZ5r1RmVks1985bkXtdVT7UpbG7U8XZ/W6ldWZtrVZu7n8xjs"
        "81dfpl4YF2+8wMurFy9/x1288cKCFF9drEyVl2UkGmaEGrxcnJlq1tra0boRplI1WXfbdPSfF4FY8JaeiywVp/7H78ctARDUkKpM"
        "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"
        "Ge6WnlH2MjKnOh+VUT1KmcITupWGhyZXj9Lb9Hlss2HIsw57bOQWK+UyRHRk2Qy2pNRn7vzpszVAiAkTe6DAwFmU/nNg6M6uWPFB"
        "Nv6nz8Yj/EAcSDVfeXWjc2OgmXiRcdZ05/eZf8QzhhVOUNST2jVf62ys0uLSl/9oslO87mvI97sDAxOS/pD1t2ZfDrPGrOHgtna4"
        "LWZtrSwUjddhDdaQKlw2xNJkOi6N7jIn8FSGz+7Q6qKzzWzac+bVNdyoN5XUimV93bK8blL+mFVosSf3L1/jUVRmhDY4+Xoq898m"
        "kyvvVL7538dzuoMq0CK4s413kYes3SGHkNmqQwXxoJVtV1IzBpOM6ibdCzGnhwGHwDX4X1jqgyYN1tmgjl32g1i2coI+qu6cGGuz"
        "MRoGLzec14ADTMUDItigZpRI2yN5VDmXsBGSywiOO5239Sh4+dzb16+89cbrVx1wUBlbtShDADhkTYfsGv5HJvqBhRDfDx6PUgXq"
        "55/Mx/nfBy7/O0Ldw/fr/9tPXr9w1RD3IrSQMNnVzopCg0H96PWfXn/5r65euOLBaZ2i5JCAy9BKydxaia42zBZ//+x3z/62lOYx"
        "aspjg82fP/zvWYIdVNbfcK5xU5m9W4Ef9XmGHGTNXKdL5KBK1Wn4WHFinATE0BNswahiImf2F4pTPT+anCJQpyOxeBMAAObaV7uf"
        "lhu/732LnGQ1f1WyUEGqgKDTRdU0s6aruvuNQ0IBlCpwsBqlCjb7IqO4m+hqo5WDsDdP4wcNUBaQpzA/PnHkovVlD+Rmtw/rT89x"
        "d//D6+cvXLp+5bVzly+U0uyiAmh2BKg+9/Kln8bmF2REeIhlz1KcBewrh7ePypq/qc52Q/nSE4cupnXj3uemPuA8/DLj+JzPl1DS"
        "Liafxl16djkPcoQoyqI0IGyXEJY5V4BtcuRcgT1U7PUPwizWMLUDt8NcPpY/4ZSxexS5KeA6H8IkyPkuXL36xoW8qCHQNI8iKTGo"
        "sJx4p3dBK7QD6PI/jRWtDDjiviZgBIOUQmNEDG+smPrzL/6vVjEljzK15Nt/efZppedWYM9FIUAg/QOxHeGNZh5K21OCImmbRf6+"
        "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"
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
