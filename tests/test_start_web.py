"""Чистые части start_web.py: разбор записей macOS, строк osascript, время macOS, обложка, шина событий,
ленты по заказу (сенсоры, погода, календарь, состояние) и защита POST /api/notify, /api/state, /api/config.

  python -m unittest discover -s tests
"""
import base64
import datetime
import http.client
import json
import pathlib
import plistlib
import queue
import struct
import subprocess
import sys
import threading
import types
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import start_web as sw  # импорт не запускает сервер: всё под main()


def plist(**req):
    return plistlib.dumps({"app": "x", "req": req}, fmt=plistlib.FMT_BINARY)


class MacNotifications(unittest.TestCase):
    def test_record(self):
        n = sw.mac_record(7, "com.apple.mobilesms", plist(titl="Анна", subt="чат", body="Привет!"), 800000000.0)
        self.assertEqual(n, {"id": "m7.800000000000", "appId": "com.apple.mobilesms", "app": "Сообщения", "title": "Анна",
                             "body": "чат\nПривет!", "time": (800000000 + 978307200) * 1000})

    def test_title_only_and_subtitle_as_title(self):
        self.assertEqual(sw.mac_record(1, "a.b.Foo", plist(titl="T"), 0)["body"], "")
        n = sw.mac_record(2, "a.b.Foo", plist(subt="S", body="B"), 0)
        self.assertEqual((n["title"], n["body"], n["app"]), ("S", "B", "Foo"))

    def test_garbage(self):
        self.assertIsNone(sw.mac_record(1, "x", b"not a plist", 0))
        self.assertIsNone(sw.mac_record(1, "x", plist(), 0))  # текста нет
        self.assertIsNone(sw.mac_record(1, "x", plistlib.dumps([1, 2], fmt=plistlib.FMT_BINARY), 0))
        self.assertIsNone(sw.mac_record(1, "x", None, 0))

    def test_no_app_no_date(self):
        n = sw.mac_record(3, None, plist(titl="T"), None, now=123)
        self.assertEqual((n["id"], n["appId"], n["app"], n["time"]), ("m3", "", "", 123))

    def test_poll_reused_rec_id(self):
        # Telegram убирает прочитанные уведомления: номера освобождаются, SQLite отдаёт их новым записям
        import sqlite3
        db = sqlite3.connect(":memory:")
        db.executescript("CREATE TABLE app(app_id INTEGER PRIMARY KEY, identifier TEXT);"
                         "CREATE TABLE record(rec_id INTEGER PRIMARY KEY, app_id INTEGER, data BLOB, delivered_date REAL);"
                         "INSERT INTO app VALUES (1, 'com.tdesktop.telegram');")
        add = lambda t, d: db.execute("INSERT INTO record(app_id, data, delivered_date) VALUES (1, ?, ?)", (plist(titl=t), d)).lastrowid
        for k in range(25):
            add(f"old{k}", 1000.0 + k)
        notes, seen = sw.mac_poll(db, None)
        self.assertEqual(len(notes), sw.SNAPSHOT_N)  # первый опрос: последние, «не новые»
        self.assertTrue(all(n["initial"] for n in notes))
        self.assertEqual(notes[-1]["title"], "old24")
        self.assertEqual(sw.mac_poll(db, seen), ([], seen))
        db.execute("DELETE FROM record WHERE rec_id > 20")  # прочитали — убраны из центра
        rid = add("new", 2000.0)
        self.assertEqual(rid, 21)  # номер уже был
        notes, seen = sw.mac_poll(db, seen)
        self.assertEqual([(n["title"], "initial" in n) for n in notes], [("new", False)])
        self.assertNotIn(notes[0]["id"], {f"m{k}.{(1000 + k - 1) * 1000}" for k in range(1, 26)})  # не совпадает со старым m21
        add("next", 2001.0)
        self.assertEqual([n["title"] for n in sw.mac_poll(db, seen)[0]], ["next"])

    def test_abs_time(self):
        self.assertEqual(sw.mac_abs_ms(0), 978307200000)
        self.assertEqual(sw.mac_abs_ms(1.5), 978307201500)

    def test_pick_db(self):
        def stat(p):
            if p == "denied":
                raise PermissionError()
            if p != "ok":
                raise FileNotFoundError()
        self.assertEqual(sw.mac_pick_db(["gone", "ok"], stat), ("ok", False))
        self.assertEqual(sw.mac_pick_db(["denied", "gone"], stat), (None, True))
        self.assertEqual(sw.mac_pick_db(["gone"], stat), (None, False))

    def test_app_name(self):
        self.assertEqual(sw.mac_app_name("com.apple.Mail"), "Почта")
        self.assertEqual(sw.mac_app_name("org.foo.Bar"), "Bar")
        self.assertEqual(sw.mac_app_name(None), "")
        self.assertEqual(sw.mac_app_name("com.tdesktop.Telegram"), "Telegram")
        self.assertEqual(sw.mac_app_name("com.anthropic.claudefordesktop"), "Claude")
        self.assertEqual(sw.mac_app_name("org.example.client.app"), "example")  # «app», «client» ничего не говорят
        self.assertEqual(sw.mac_app_name("app"), "app")

    def test_app_icon(self):
        png = b"\x89PNG\r\n\x1a\n" + b"x" * 20
        ok = lambda out: lambda *a, **k: types.SimpleNamespace(stdout=out)
        self.assertEqual(sw.mac_app_icon("com.x", ok(base64.b64encode(png) + b"\n")), png)
        self.assertEqual(sw.mac_app_icon("com.x", ok(b"")), b"")  # нет такого приложения
        self.assertEqual(sw.mac_app_icon("com.x", ok(b"%%%")), b"")  # мусор
        self.assertEqual(sw.mac_app_icon("com.x", ok(base64.b64encode(b"GIF89a"))), b"")  # не PNG

        def boom(*a, **k):
            raise subprocess.TimeoutExpired("osascript", 10)
        self.assertEqual(sw.mac_app_icon("com.x", boom), b"")

    def test_valid_app_id(self):
        for good in ("com.tdesktop.telegram", "Telegram.TelegramDesktop", "Microsoft.Office_8wekyb3d8bbwe!Outlook", "chrome.exe"):
            self.assertTrue(sw.valid_app_id(good), good)
        for bad in ("", None, "a b", "x;rm -rf", "../etc", "a" * 201, "a\nb"):
            self.assertFalse(sw.valid_app_id(bad), bad)


US = "\x1f"


class MacMedia(unittest.TestCase):
    def line(self, *f):
        return US.join(f) + "\n"

    def test_spotify_ms(self):
        m = sw.parse_mac_media("Spotify", self.line("playing", "Song", "Artist", "Album", "12.5", "215000", "https://i.scdn.co/a"), now=5)
        self.assertEqual(m, {"available": True, "app": "Spotify", "title": "Song", "artist": "Artist", "album": "Album",
                             "playing": True, "position": 12.5, "duration": 215.0, "at": 5, "artwork": "https://i.scdn.co/a"})

    def test_music_seconds_comma_locale(self):
        m = sw.parse_mac_media("Music", self.line("paused", "S", "A", "B", "12,5", "215,3", ""))
        self.assertEqual((m["playing"], m["position"], m["duration"], m["artwork"]), (False, 12.5, 215.3, ""))

    def test_chrome_seconds(self):
        m = sw.parse_mac_media("Google Chrome", self.line("playing", "Song", "Artist", "", "12.5", "215.3", "https://x/a.jpg"), now=1)
        self.assertEqual((m["title"], m["playing"], m["position"], m["duration"], m["artwork"]), ("Song", True, 12.5, 215.3, "https://x/a.jpg"))

    def test_not_https_artwork_dropped(self):
        m = sw.parse_mac_media("Spotify", self.line("playing", "S", "A", "B", "1", "1000", "file:///etc/passwd"))
        self.assertEqual(m["artwork"], "")

    def test_nothing(self):
        self.assertIsNone(sw.parse_mac_media("Spotify", ""))
        self.assertIsNone(sw.parse_mac_media("Spotify", "\n"))
        self.assertIsNone(sw.parse_mac_media("Spotify", self.line("playing", "S", "A")))
        self.assertIsNone(sw.parse_mac_media("Spotify", self.line("playing", "S", "A", "B", "x", "y")))
        self.assertIsNone(sw.parse_mac_media("Spotify", self.line("playing", "", "A", "B", "1", "2")))

    def test_script_has_no_launch(self):
        # tell application запускает приложение — скрипт гоняем только после pgrep; проверим, что команды заданы для обоих
        self.assertEqual(set(sw.MAC_PLAYERS), {"Spotify", "Music", "Google Chrome"})


class Covers(unittest.TestCase):
    def test_id(self):
        self.assertIsNone(sw.cover_id(b""))
        self.assertIsNone(sw.cover_id(None))
        a, b = sw.cover_id(b"abc"), sw.cover_id(b"abd")
        self.assertEqual(len(a), 12)
        self.assertNotEqual(a, b)
        self.assertEqual(a, sw.cover_id(b"abc"))

    def test_sniff(self):
        self.assertEqual(sw.sniff_image(b"\x89PNG\r\n\x1a\n...."), "image/png")
        self.assertEqual(sw.sniff_image(b"\xff\xd8\xff\xe0...."), "image/jpeg")
        self.assertEqual(sw.sniff_image(b"RIFF\x00\x00\x00\x00WEBPVP8 "), "image/webp")
        self.assertEqual(sw.sniff_image(b"GIF89a"), "image/gif")
        self.assertEqual(sw.sniff_image(b"BM6\x00"), "image/bmp")
        self.assertEqual(sw.sniff_image(b"<html>"), "application/octet-stream")
        self.assertEqual(sw.sniff_image(b""), "application/octet-stream")


class MediaChange(unittest.TestCase):
    def st(self, **kw):
        s = {"available": True, "app": "A", "title": "T", "artist": "R", "album": "L", "playing": True, "position": 10.0,
             "duration": 200.0, "at": 1000000, "coverId": "c"}
        s.update(kw)
        return s

    def test_first(self):
        self.assertTrue(sw.media_changed(None, self.st()))

    def test_same_flow_not_published(self):
        # прошло 30 с, позиция выросла на 30 с — всё идёт как идёт
        self.assertFalse(sw.media_changed(self.st(), self.st(position=40.0, at=1030000)))
        # небольшой дрейф
        self.assertFalse(sw.media_changed(self.st(), self.st(position=41.5, at=1030000)))

    def test_seek(self):
        self.assertTrue(sw.media_changed(self.st(), self.st(position=100.0, at=1030000)))
        self.assertTrue(sw.media_changed(self.st(), self.st(position=0.0, at=1030000)))

    def test_paused_position_fixed(self):
        p = self.st(playing=False)
        self.assertFalse(sw.media_changed(p, self.st(playing=False, at=1030000)))
        self.assertTrue(sw.media_changed(p, self.st(playing=False, position=14.0, at=1030000)))

    def test_fields(self):
        for kw in ({"title": "X"}, {"artist": "X"}, {"album": "X"}, {"playing": False}, {"coverId": None}, {"duration": 1.0},
                   {"available": False}, {"app": "B"}):
            self.assertTrue(sw.media_changed(self.st(), self.st(**kw)), kw)

    def test_clamped_to_duration(self):
        self.assertFalse(sw.media_changed(self.st(position=190.0), self.st(position=200.0, at=1100000)))


class WinNames(unittest.TestCase):
    def test_label(self):
        self.assertEqual(sw.win_app_label("SpotifyAB.SpotifyMusic_zpdnekdrzrea0!Spotify"), "Spotify")
        self.assertEqual(sw.win_app_label("chrome.exe"), "Chrome")
        self.assertEqual(sw.win_app_label("MSEdge.127.0.0.1_index.html.prof.Default"), "Edge")
        self.assertEqual(sw.win_app_label("Microsoft.ZuneMusic_8wekyb3d8bbwe!Microsoft.ZuneMusic"), "ZuneMusic")
        self.assertEqual(sw.win_app_label(""), "")

    def test_pick_session(self):
        PLAY, PAUSE = 4, 5

        class Ses:
            def __init__(self, name, status):
                self.name, self.status = name, status

            def get_playback_info(self):
                return type("Info", (), {"playback_status": self.status})()

        class Mgr:
            def __init__(self, cur, sessions):
                self.cur, self.sessions = cur, sessions

            def get_current_session(self):
                return self.cur

            def get_sessions(self):
                return self.sessions

        paused, playing = Ses("player", PAUSE), Ses("browser", PLAY)
        # текущая на паузе, музыка идёт в другом плеере — берём играющую
        self.assertIs(sw.win_pick_session(Mgr(paused, [paused, playing]), PLAY), playing)
        self.assertIs(sw.win_pick_session(Mgr(playing, [paused, playing]), PLAY), playing)
        # никто не играет — текущая; текущей нет — первая из списка; сессий нет — None
        self.assertIs(sw.win_pick_session(Mgr(paused, [paused]), PLAY), paused)
        self.assertIs(sw.win_pick_session(Mgr(None, [paused]), PLAY), paused)
        self.assertIsNone(sw.win_pick_session(Mgr(None, []), PLAY))


class HubTest(unittest.TestCase):
    def test_icons(self):
        h = sw.Hub()
        h.set_icon("a", b"png")
        h.set_icon("none", None)
        self.assertEqual(h.get_icon("a"), b"png")
        self.assertTrue(h.has_icon("none"))
        self.assertIsNone(h.get_icon("none"))  # известно, что значка нет: систему заново не спрашиваем
        for i in range(sw.ICONS_KEEP + 5):
            h.set_icon(f"x{i}", b"p")
        self.assertEqual(len(h.icons), sw.ICONS_KEEP)
        self.assertFalse(h.has_icon("a"))  # старые вытесняются

    def test_snapshot_and_events(self):
        h = sw.Hub()
        for i in range(30):
            h.add_note({"id": f"w{i}", "title": "t"})
        self.assertEqual(len(h.notes), 30)
        q, init = h.subscribe()
        names = [n for n, _ in init]
        self.assertEqual(names, ["status", "status", "media", "notify-snapshot"])
        self.assertTrue(all(d["starting"] for n, d in init[:2]))  # коллекторы ещё не ответили
        snap = init[-1][1]
        self.assertEqual(len(snap), sw.SNAPSHOT_N)
        self.assertTrue(all(n["initial"] for n in snap))
        self.assertEqual(snap[-1]["id"], "w29")
        self.assertNotIn("initial", h.notes[-1])  # хранимые не помечаются
        h.add_note({"id": "w30", "title": "t"})
        self.assertEqual(q.get_nowait()[0], "notify")

    def test_notes_capped(self):
        h = sw.Hub()
        for i in range(sw.NOTES_KEEP + 5):
            h.add_note({"id": f"w{i}"})
        self.assertEqual(len(h.notes), sw.NOTES_KEEP)
        self.assertEqual(h.notes[0]["id"], "w5")

    def test_status_dedup_and_media_reset(self):
        h = sw.Hub()
        h.set_status("media", True)
        self.assertNotIn("starting", h.status["media"])
        h.push_media(sw.blank_media())
        q, _ = h.subscribe()
        h.set_status("media", True)
        self.assertTrue(q.empty())
        h.set_status("media", False, "r", "hint")
        names = [q.get_nowait()[0] for _ in range(2)]
        self.assertEqual(names, ["status", "media"])
        self.assertFalse(h.media["available"])

    def test_cover_before_media(self):
        h = sw.Hub()
        cid = h.set_cover(b"\x89PNG\r\n\x1a\nxx")
        s = sw.blank_media()
        s["title"] = "x"
        h.push_media(s)
        self.assertEqual(h.media["coverId"], cid)
        self.assertEqual(h.get_cover(cid), b"\x89PNG\r\n\x1a\nxx")
        self.assertIsNone(h.get_cover("other"))
        self.assertIsNone(h.get_cover(None))
        h.set_cover(None)
        self.assertIsNone(h.get_cover(cid))

    def test_slow_client_dropped(self):
        h = sw.Hub()
        q, _ = h.subscribe()
        for i in range(400):
            h.add_note({"id": f"w{i}"})
        self.assertNotIn(q, h.clients)
        last = None
        while not q.empty():
            last = q.get_nowait()
        self.assertIsNone(last)  # метка «закрыть»: страница переподключится и получит снимок

    def test_sse_format(self):
        b = sw.sse_bytes("notify", {"a": "я\nб"})
        self.assertEqual(b, 'event: notify\ndata: {"a":"я\\nб"}\n\n'.encode())


class Platform(unittest.TestCase):
    def test_import_does_not_start_anything(self):
        self.assertFalse(sw._collectors_started)

    def test_pywinrt_hints(self):
        for src, pkgs in sw.PYWINRT.items():
            self.assertIn("winrt-runtime", pkgs)
        self.assertIn("winrt-Windows.Media.Control", sw.PYWINRT["media"])
        self.assertIn("winrt-Windows.UI.Notifications.Management", sw.PYWINRT["notify"])


class Sensors(unittest.TestCase):
    def test_cpu_pct(self):
        self.assertEqual(sw.cpu_pct((100, 1000), (150, 1100)), 50.0)
        self.assertIsNone(sw.cpu_pct((100, 1000), (100, 1000)))  # счётчики не сдвинулись
        self.assertEqual(sw.cpu_pct((0, 0), (0, 10)), 100.0)

    def test_net_delta_wrap_and_reset(self):
        prev, cur = {1: (2 ** 32 - 100, 50), 2: (500, 500)}, {1: (900, 150), 2: (100, 600), 3: (10 ** 9, 0)}
        self.assertEqual(sw.net_delta(prev, cur, 1 << 32), (1000 + (100 - 500) % (1 << 32), 200))
        self.assertEqual(sw.net_delta(prev, cur), (0, 200))  # без wrap уменьшение — пересозданный интерфейс; новый — пропуск

    def test_reading(self):
        a = {"t": 10.0, "cpu": (0, 0), "ram": 40, "net": {"en0": (0, 0)}}
        b = {"t": 12.0, "cpu": (25, 100), "ram": 41.26, "gpu": None, "cpuTemp": 55.55, "net": {"en0": (4_000_000, 1_000_000)}}
        self.assertEqual(sw.sensors_reading(a, b, now=7),
                         {"cpu": 75.0, "ram": 41.3, "cpuTemp": 55.5, "netDown": 2.0, "netUp": 0.5, "time": 7})
        self.assertEqual(sw.sensors_reading({"t": 1}, {"t": 2}, now=1), {"time": 1})  # чего нет — того и в ленте нет

    def test_linux_proc(self):
        self.assertEqual(sw.parse_proc_stat("cpu  10 1 5 100 4 1 1 0 3 0\ncpu0 1 1 1 1 1 1 1 1\n"), (104, 122))
        self.assertIsNone(sw.parse_proc_stat("intr 1"))
        self.assertEqual(sw.parse_meminfo("MemTotal: 1000 kB\nMemFree: 100 kB\nMemAvailable: 250 kB\n"), 75.0)
        dev = ("Inter-|   Receive |  Transmit\n face |bytes packets errs drop fifo frame compressed multicast|bytes\n"
               "    lo: 999 1 0 0 0 0 0 0 999 1 0 0 0 0 0 0\n  eth0: 1000 5 0 0 0 0 0 0 2000 6 0 0 0 0 0 0\n"
               "docker0: 7 1 0 0 0 0 0 0 7 1 0 0 0 0 0 0\n")
        self.assertEqual(sw.parse_net_dev(dev), {"eth0": (1000, 2000)})

    def test_mac_vm(self):
        v = [0] * 24
        v[3], v[13], v[19], v[22] = 100, 50, 25, 425  # wire, purgeable, compressor, internal
        self.assertEqual(sw.VM64.size, 152)  # = HOST_VM_INFO64_COUNT (38) * 4
        self.assertEqual(sw.mac_ram_pct(sw.VM64.pack(*v), 4096, 1000 * 4096), 50.0)

    def test_mac_iflist2(self):
        def msg(index, ift, flags, ib, ob, typ=sw.RTM_IFINFO2):
            m = bytearray(160)
            struct.pack_into("<HBB", m, 0, len(m), 7, typ)
            struct.pack_into("<i", m, 8, flags)
            struct.pack_into("<H", m, 12, index)
            m[32] = ift
            struct.pack_into("<QQ", m, 32 + 64, ib, ob)
            return bytes(m)
        buf = (msg(1, 0x18, 0x8049, 9, 9) + msg(14, 6, 0x8863, 100, 200) + msg(20, 1, 0x8051, 7, 7)
               + msg(5, 6, 0x8862, 3, 3) + msg(16, 6, 0x8863, 1, 2, typ=0x0E))
        self.assertEqual(sw.parse_iflist2(buf), {14: (100, 200)})  # без петли, туннелей, выключенных и чужих сообщений

    def test_ioreg_gpu(self):
        out = '| "PerformanceStatistics" = {"Tiler Utilization %"=28,"Device Utilization %"=29}\n x "Device Utilization %"=7'
        self.assertEqual(sw.parse_ioreg_gpu(out), 29)
        self.assertIsNone(sw.parse_ioreg_gpu("ничего"))

    def test_win_if_table2(self):
        def row(luid, typ, flags, oper, rx, tx):
            r = bytearray(sw.IF_ROW2)
            struct.pack_into("<Q", r, 0, luid)
            struct.pack_into("<I", r, 1128, typ)
            r[1152] = flags
            struct.pack_into("<I", r, 1156, oper)
            struct.pack_into("<Q", r, 1208, rx)
            struct.pack_into("<Q", r, 1280, tx)
            return bytes(r)
        rows = [row(1, 71, 1, 1, 10, 20), row(2, 71, 3, 1, 10, 20), row(3, 24, 1, 1, 5, 5), row(4, 6, 1, 2, 5, 5),
                row(5, 6, 0, 1, 5, 5), row(6, 6, 1, 1, 2 ** 40, 7)]
        raw = struct.pack("<II", len(rows), 0) + b"".join(rows)
        self.assertEqual(sw.parse_if_table2(raw), {1: (10, 20), 6: (2 ** 40, 7)})  # без фильтров, петли, выключенных


class Weather(unittest.TestCase):
    def test_wmo(self):
        cases = {0: "clear", 1: "clear", 2: "partly", 3: "cloudy", 45: "fog", 48: "fog", 51: "rain", 61: "rain", 66: "rain",
                 80: "rain", 82: "rain", 71: "snow", 77: "snow", 85: "snow", 86: "snow", 95: "storm", 99: "storm",
                 None: "cloudy", "x": "cloudy", 4: "cloudy"}
        for code, kind in cases.items():
            self.assertEqual(sw.wmo_kind(code), kind, code)

    def test_coords(self):
        self.assertEqual(sw.parse_coords("55.75, 37.62"), (55.75, 37.62, ""))
        self.assertEqual(sw.parse_coords(" -33.9 18.4 Кейптаун "), (-33.9, 18.4, "Кейптаун"))
        self.assertEqual(sw.parse_coords("55.75,37.62, Москва"), (55.75, 37.62, "Москва"))
        for bad in ("", None, "55.75", "91, 10", "10, 181", "Москва"):
            self.assertIsNone(sw.parse_coords(bad), bad)

    def test_url_sends_only_coords(self):
        u = sw.weather_url(55.75123, 37.61777)
        self.assertTrue(u.startswith("https://api.open-meteo.com/v1/forecast?"))
        q = dict(x.split("=", 1) for x in u.split("?", 1)[1].split("&"))
        self.assertEqual((q["latitude"], q["longitude"]), ("55.75", "37.62"))  # округлено: ~1 км

    def test_parse(self):
        t0 = 1_800_000_000
        j = {"current": {"time": t0 + 1800, "temperature_2m": -2.46, "apparent_temperature": -7.2, "relative_humidity_2m": 80.4,
                         "weather_code": 63, "wind_speed_10m": 3.45, "is_day": 0},
             "hourly": {"time": [t0 - 3600 + 3600 * k for k in range(30)], "temperature_2m": [float(k) for k in range(30)]},
             "daily": {"time": [t0 - 40000], "temperature_2m_max": [1.04], "temperature_2m_min": [-4.1],
                       "sunrise": [t0 - 20000], "sunset": [t0 + 9000]}}
        self.assertEqual(sw.parse_open_meteo(j, "Дом"),
                         {"temp": -2.5, "feels": -7.2, "code": "rain", "wind": 3.5, "humidity": 80, "hi": 1.0, "lo": -4.1,
                          "hours": [float(k) for k in range(1, 13)], "isDay": False, "sunrise": (t0 - 20000) * 1000,
                          "sunset": (t0 + 9000) * 1000, "place": "Дом", "time": (t0 + 1800) * 1000})
        del j["daily"], j["current"]["apparent_temperature"]
        w = sw.parse_open_meteo(j)
        for k in ("feels", "place", "sunrise", "hi"):
            self.assertNotIn(k, w)

    def test_no_coords(self):
        hub, sw.HUB = sw.HUB, sw.Hub()
        try:
            with self.assertRaises(sw.Retry):
                sw.weather_tick({})
        finally:
            sw.HUB = hub


def ms(*a, tz=datetime.timezone.utc):
    return int(datetime.datetime(*a, tzinfo=tz).timestamp() * 1000)


def local_ms(*a):
    return int(datetime.datetime(*a).timestamp() * 1000)


ICS = "\r\n".join([
    "BEGIN:VCALENDAR", "VERSION:2.0",
    "BEGIN:VTIMEZONE", "TZID:Custom Zone", "BEGIN:STANDARD", "DTSTART:19700101T000000", "TZOFFSETTO:+0300",
    "TZOFFSETFROM:+0300", "END:STANDARD", "END:VTIMEZONE",
    "BEGIN:VEVENT", "UID:a", "DTSTART:20261127T070000Z", "DTEND:20261127T080000Z",
    "SUMMARY:Планёрка\\, команда", "LOCATION:Переговорная \\;1", " 2", "BEGIN:VALARM", "SUMMARY:напоминание",
    "TRIGGER:-PT10M", "END:VALARM", "END:VEVENT",
    "BEGIN:VEVENT", "UID:b", "DTSTART;TZID=Custom Zone:20261127T120000", "DURATION:PT30M", "SUMMARY:Обед", "END:VEVENT",
    "BEGIN:VEVENT", "UID:c", "DTSTART;VALUE=DATE:20261128", "DTEND;VALUE=DATE:20261129", "SUMMARY:День рождения", "END:VEVENT",
    "BEGIN:VEVENT", "UID:d", "DTSTART:20261127T150000Z", "DTEND:20261127T160000Z", "STATUS:CANCELLED", "SUMMARY:Отменено",
    "END:VEVENT",
    "BEGIN:VEVENT", "UID:e", "DTSTART:20261201T090000Z", "SUMMARY:Не в окне", "END:VEVENT",
    "END:VCALENDAR", ""])


class Calendar(unittest.TestCase):
    def test_basic(self):
        ev = sw.parse_ics(ICS, ms(2026, 11, 26, 12), ms(2026, 11, 30))
        self.assertEqual([e["title"] for e in ev], ["Планёрка, команда", "Обед", "День рождения"])
        self.assertEqual(ev[0], {"start": ms(2026, 11, 27, 7), "end": ms(2026, 11, 27, 8), "title": "Планёрка, команда",
                                 "where": "Переговорная ;12"})  # VALARM не мешает, перенос строки склеен
        self.assertEqual((ev[1]["start"], ev[1]["end"]), (ms(2026, 11, 27, 9), ms(2026, 11, 27, 9, 30)))  # +0300 из VTIMEZONE
        self.assertEqual(ev[2], {"start": local_ms(2026, 11, 28), "end": local_ms(2026, 11, 29), "title": "День рождения",
                                 "allDay": True})

    def test_tzid(self):
        try:
            import zoneinfo
            zoneinfo.ZoneInfo("Europe/Berlin")
        except Exception:
            self.skipTest("нет zoneinfo/tzdata")
        text = "BEGIN:VCALENDAR\nBEGIN:VEVENT\nDTSTART;TZID=Europe/Berlin:20260701T100000\nSUMMARY:x\nEND:VEVENT\nEND:VCALENDAR"
        self.assertEqual(sw.parse_ics(text, ms(2026, 6, 1), ms(2026, 8, 1))[0]["start"], ms(2026, 7, 1, 8))  # летнее +2

    def test_weekly_byday_count_exdate_override(self):
        text = "\n".join([
            "BEGIN:VCALENDAR", "BEGIN:VEVENT", "UID:w", "DTSTART:20261102T090000Z", "DTEND:20261102T091500Z",
            "RRULE:FREQ=WEEKLY;BYDAY=MO,WE,FR;COUNT=12", "EXDATE:20261125T090000Z", "SUMMARY:Стендап", "END:VEVENT",
            "BEGIN:VEVENT", "UID:w", "RECURRENCE-ID:20261127T090000Z", "DTSTART:20261127T110000Z", "DTEND:20261127T111500Z",
            "SUMMARY:Стендап (перенесён)", "END:VEVENT", "END:VCALENDAR"])
        ev = sw.parse_ics(text, ms(2026, 11, 20), ms(2026, 12, 10))
        # 12 повторов: 2, 4, 6, 9, 11, 13, 16, 18, 20, 23, 25, 27 ноября; 25-е вычеркнуто, 27-е перенесено на 11:00
        self.assertEqual([(e["start"], e["title"]) for e in ev],
                         [(ms(2026, 11, 20, 9), "Стендап"), (ms(2026, 11, 23, 9), "Стендап"),
                          (ms(2026, 11, 27, 11), "Стендап (перенесён)")])
        self.assertEqual(ev[0]["end"] - ev[0]["start"], 15 * 60000)

    def test_daily_until_monthly_unsupported(self):
        text = "\n".join([
            "BEGIN:VCALENDAR", "BEGIN:VEVENT", "UID:d", "DTSTART:20200101T060000Z", "RRULE:FREQ=DAILY;INTERVAL=2",
            "SUMMARY:Через день", "END:VEVENT",
            "BEGIN:VEVENT", "UID:u", "DTSTART:20261120T060000Z", "RRULE:FREQ=DAILY;UNTIL=20261127T060000Z",
            "SUMMARY:До 27-го", "END:VEVENT",
            "BEGIN:VEVENT", "UID:m", "DTSTART:20260131T120000Z", "RRULE:FREQ=MONTHLY", "SUMMARY:31-е", "END:VEVENT",
            "BEGIN:VEVENT", "UID:x", "DTSTART:20261101T120000Z", "RRULE:FREQ=MONTHLY;BYDAY=2TU", "SUMMARY:Сложный", "END:VEVENT",
            "END:VCALENDAR"])
        ev = sw.parse_ics(text, ms(2026, 11, 26), ms(2026, 12, 2))
        day = lambda e: datetime.datetime.fromtimestamp(e["start"] / 1000, datetime.timezone.utc).date()
        first, window = datetime.date(2020, 1, 1), [datetime.date(2026, 11, 26) + datetime.timedelta(days=k) for k in range(6)]
        self.assertEqual([day(e) for e in ev if e["title"] == "Через день"], [d for d in window if (d - first).days % 2 == 0])
        self.assertEqual([day(e) for e in ev if e["title"] == "До 27-го"], window[:2])  # UNTIL включительно
        titles = {e["title"] for e in ev}
        self.assertNotIn("31-е", titles)  # 31 ноября нет — пропуск
        self.assertNotIn("Сложный", titles)  # «второй вторник» не поддерживается — серия пропущена

    def test_parts(self):
        self.assertEqual(sw.ics_prop('DTSTART;TZID="A:B";X=1:2026'), ("DTSTART", {"TZID": "A:B", "X": "1"}, "2026"))
        self.assertIsNone(sw.ics_prop("без двоеточия"))
        self.assertEqual(sw.ics_text("a\\nb\\, c\\;d\\\\"), "a\nb, c;d\\")
        self.assertEqual(sw.ics_lines("A:1\r\n 2\r\n\tB\r\nC:3"), ["A:12B", "C:3"])
        self.assertEqual(sw.ics_duration("P1DT2H"), datetime.timedelta(days=1, hours=2))
        self.assertEqual(sw.ics_duration("PT45M"), datetime.timedelta(minutes=45))
        self.assertIsNone(sw.ics_duration("час"))
        self.assertEqual(sw.ics_offset("-0530").utcoffset(None), -datetime.timedelta(hours=5, minutes=30))

    def test_load_file(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            f = pathlib.Path(d) / "c.ics"
            f.write_text(ICS, encoding="utf-8")
            self.assertIn("Обед", sw.load_ics(str(f)))
            self.assertIn("Обед", sw.load_ics(f.as_uri()))
            (pathlib.Path(d) / "x.ics").write_text("<html>", encoding="utf-8")
            with self.assertRaises(sw.Retry):
                sw.load_ics(str(pathlib.Path(d) / "x.ics"))  # не ICS
            with self.assertRaises(sw.Retry):
                sw.load_ics(str(pathlib.Path(d) / "нет.ics"))


class StateAndNotify(unittest.TestCase):
    def test_parse_state(self):
        upd, reset = sw.parse_state({"onair": True, "mic": "muted", "dnd": None,
                                     "timer": {"min": 25, "label": "Фокус", "kind": "pomodoro"}}, now=1000)
        self.assertEqual(upd, {"onair": True, "dnd": None, "mic": "muted",
                               "timer": {"start": 1000, "dur": 1500000, "label": "Фокус", "kind": "pomodoro"}})
        self.assertFalse(reset)
        self.assertEqual(sw.parse_state({"timer": {"start": 5, "dur": 60000}})[0]["timer"], {"start": 5, "dur": 60000})
        self.assertEqual(sw.parse_state({"timer": {"sec": 90}}, now=1)[0]["timer"]["dur"], 90000)
        self.assertEqual(sw.parse_state({"reset": True}), ({}, True))
        for bad in ([], {"onair": "да"}, {"mic": "loud"}, {"x": 1}, {"timer": {"min": 0}}, {"timer": {"min": True}},
                    {"timer": {"dur": 1000, "y": 1}}, {"timer": 5}, {"timer": {"min": 1, "label": 5}}):
            with self.assertRaises(ValueError, msg=bad):
                sw.parse_state(bad)

    def test_merge_state(self):
        h = sw.Hub()
        q, init = h.subscribe(["status"])
        self.assertIn(("state", {}), init)
        h.set_state_auto({"mic": "on", "dnd": False})
        self.assertEqual(q.get_nowait(), ("state", {"mic": "on", "dnd": False}))
        h.merge_state({"mic": "muted", "onair": True})  # заданное важнее найденного
        self.assertEqual(q.get_nowait()[1], {"mic": "muted", "dnd": False, "onair": True})
        h.set_state_auto({"mic": "off", "dnd": False})
        self.assertEqual(h.get_state()["mic"], "muted")
        h.merge_state({"mic": None})  # убрать заданное — снова найденное
        self.assertEqual(h.get_state(), {"mic": "off", "dnd": False, "onair": True})
        h.merge_state({}, reset=True)
        self.assertEqual(h.get_state(), {"mic": "off", "dnd": False})

    def test_auto_helpers(self):
        self.assertTrue(sw.dnd_from_assertions({"data": [{"storeAssertionRecords": [{"assertionDetails": {}}]}]}))
        self.assertFalse(sw.dnd_from_assertions({"data": [{"storeAssertionRecords": []}]}))
        self.assertFalse(sw.dnd_from_assertions({}))
        self.assertTrue(sw.mic_in_use([(0, 0), (133000, 0)]))
        self.assertFalse(sw.mic_in_use([(133000, 134000), (0, 0)]))

    def test_parse_notify(self):
        n = sw.parse_notify({"title": " Сборка ", "body": "готово за 3 мин", "app": "CI", "important": True}, now=42, seq=3)
        self.assertEqual(n, {"id": "l42.3", "appId": sw.LOCAL_APP, "app": "CI", "title": "Сборка", "body": "готово за 3 мин",
                             "time": 42, "local": True, "important": True})
        n = sw.parse_notify({"body": "только текст"}, now=1)
        self.assertEqual((n["title"], n["body"], n["app"]), ("только текст", "", "Скрипт"))
        self.assertNotIn("important", n)
        for bad in ({}, {"title": ""}, {"title": 5}, {"title": "x", "important": "да"}, {"title": "x", "url": "y"}, [1]):
            with self.assertRaises(ValueError, msg=bad):
                sw.parse_notify(bad)

    def test_local_icon_not_asked(self):
        self.assertIsNone(sw.Hub().get_icon(sw.LOCAL_APP))


class Feeds(unittest.TestCase):
    def test_only_to_subscribers(self):
        h = sw.Hub()
        plain, init = h.subscribe()
        self.assertEqual([n for n, _ in init], ["status", "status", "media", "notify-snapshot"])
        q, init = h.subscribe(["sensors", "weather", "nonsense"])
        self.assertEqual([(n, d["source"]) for n, d in init[4:]], [("status", "sensors"), ("status", "weather")])
        self.assertTrue(h.wants("sensors"))
        self.assertFalse(h.wants("calendar"))
        h.push_feed("sensors", {"cpu": 1, "time": 1})
        h.push_feed("sensors", {"cpu": 1, "time": 1})  # то же — не повторяется
        h.push_feed("calendar", {"events": []})
        h.set_status("weather", True)
        self.assertEqual([q.get_nowait()[0] for _ in range(2)], ["sensors", "status"])
        self.assertTrue(q.empty())
        self.assertTrue(plain.empty())  # не заказывал — ничего
        q2, init = h.subscribe(["sensors", "calendar"])
        self.assertIn(("sensors", {"cpu": 1, "time": 1}), init)  # последнее значение — сразу
        self.assertIn(("calendar", {"events": []}), init)
        h.unsubscribe(q)
        h.unsubscribe(q2)
        self.assertFalse(h.wants("sensors"))

    def test_wait_change(self):
        h = sw.Hub()
        g = h.gen
        threading.Timer(0.05, lambda: h.set_config(coords="1, 2")).start()
        self.assertNotEqual(h.wait_change(g, 5), g)
        self.assertEqual(h.config["coords"], "1, 2")


class PostApi(unittest.TestCase):
    """POST /api/notify, /api/state, /api/config: только loopback, только JSON, Host/Origin — как у /api/events."""

    @classmethod
    def setUpClass(cls):
        cls.hub, sw.HUB = sw.HUB, sw.Hub()
        cls.srv = sw.Server(("127.0.0.1", 0), sw.Handler)
        cls.port = cls.srv.server_address[1]
        threading.Thread(target=cls.srv.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.srv.shutdown()
        cls.srv.server_close()
        sw.HUB = cls.hub

    def request(self, method, path, body=None, ctype="application/json", **headers):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=5)
        data = body if body is None or isinstance(body, bytes) else json.dumps(body).encode()
        c.request(method, path, data, dict({"Content-Type": ctype} if ctype else {}, **headers))
        r = c.getresponse()
        out = r.status, r.read()
        c.close()
        return out

    def post(self, path, body, ctype="application/json", **headers):
        return self.request("POST", path, body, ctype, **headers)

    def test_notify(self):
        q, _ = sw.HUB.subscribe()
        code, body = self.post("/api/notify", {"title": "Готово", "body": "make: 0"})
        self.assertEqual(code, 200)
        name, note = q.get(timeout=2)
        self.assertEqual((name, note["title"], note["appId"], note["local"]), ("notify", "Готово", sw.LOCAL_APP, True))
        self.assertEqual(json.loads(body)["id"], note["id"])
        sw.HUB.unsubscribe(q)

    def test_state(self):
        code, body = self.post("/api/state", {"onair": True})
        self.assertEqual((code, json.loads(body)["state"]["onair"]), (200, True))
        self.assertEqual(self.post("/api/state", {"onair": "yes"})[0], 400)
        code, body = self.request("GET", "/api/state", ctype=None)
        self.assertEqual((code, json.loads(body)["onair"]), (200, True))

    def test_rejects(self):
        page = f"http://localhost:{self.port}"
        self.assertEqual(self.post("/api/notify", b"title=x", "application/x-www-form-urlencoded")[0], 415)  # форма
        self.assertEqual(self.post("/api/notify", b'{"title":"x"}', "text/plain")[0], 415)  # fetch no-cors
        self.assertEqual(self.post("/api/notify", b'{"title":"x"}', None)[0], 415)
        self.assertEqual(self.post("/api/notify", {"title": "x"}, Origin="https://evil.example")[0], 403)
        self.assertEqual(self.post("/api/notify", {"title": "x"}, **{"Sec-Fetch-Site": "cross-site"})[0], 403)
        self.assertEqual(self.post("/api/notify", {"title": "x"}, Host="evil.example")[0], 403)  # DNS rebinding
        self.assertEqual(self.post("/api/notify", b"[1]")[0], 400)
        self.assertEqual(self.post("/api/notify", b"{oops")[0], 400)
        self.assertEqual(self.post("/api/notify", b"x" * (65 << 10))[0], 413)
        self.assertEqual(self.post("/api/notify", {"title": "x"}, Origin=page)[0], 200)  # сама страница — можно

    def test_config_page_only(self):
        page = f"http://127.0.0.1:{self.port}"
        self.assertEqual(self.post("/api/config", {"coords": "1, 2"})[0], 403)  # без Origin (curl) — нельзя
        self.assertEqual(self.post("/api/config", {"coords": "1, 2"}, Origin="https://evil.example")[0], 403)
        self.assertEqual(self.post("/api/config", {"coords": 5}, Origin=page)[0], 400)
        self.assertEqual(self.post("/api/config", {"coords": "55.75, 37.62", "ics": "~/c.ics"}, Origin=page)[0], 200)
        self.assertEqual(sw.HUB.config, {"coords": "55.75, 37.62", "ics": "~/c.ics"})

    def test_unknown(self):
        self.assertEqual(self.post("/api/other", {})[0], 404)


class Duplicates(unittest.TestCase):
    def test_is_duplicate(self):
        yes = ['"C:\\Python313\\python.exe" start_web.py --chromium',
               'C:\\venv\\Scripts\\pythonw.exe "D:\\esp\\esp3\\start_web.py"',
               "/usr/bin/python3 /Users/me/espdisp-web/start_web.py --no-open",
               "/Library/Frameworks/Python.framework/Versions/3.12/Resources/Python.app/Contents/MacOS/Python start_web.py"]
        no = ["python -m unittest discover -s tests",          # тесты импортируют модуль, а не запускают файл
              "python my_start_web.py", "python start_web.py.bak", "notepad start_web.py",
              "code D:\\espdisp-web\\start_web.py", ""]
        for cmd in yes:
            self.assertTrue(sw.is_duplicate(cmd, "start_web.py"), cmd)
        for cmd in no:
            self.assertFalse(sw.is_duplicate(cmd, "start_web.py"), cmd)
        self.assertTrue(sw.is_duplicate("python copy_web.py", "copy_web.py"))

    def test_parse_process_list(self):
        text = "5744\t\"C:\\Python313\\python.exe\" start_web.py --chromium\r\n\r\n  812 /usr/bin/python3 x.py\nmusor\n99\t\n"
        self.assertEqual(sw.parse_process_list(text),
                         [(5744, '"C:\\Python313\\python.exe" start_web.py --chromium'), (812, "/usr/bin/python3 x.py")])


if __name__ == "__main__":
    unittest.main()
