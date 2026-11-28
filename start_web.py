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
    ),
    "espd.js": (
        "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"
    ),
    "scenes.js": (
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
