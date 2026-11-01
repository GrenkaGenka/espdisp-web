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
        "FYIx05gpz/8FN+bp5A=="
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
