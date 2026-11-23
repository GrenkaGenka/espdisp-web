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
        "R2GsvsswwVAzWc+OMTo0Ev8X4HMKag=="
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
