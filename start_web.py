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
