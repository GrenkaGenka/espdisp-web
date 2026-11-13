"""Чистые части start_web.py: разбор записей macOS, строк osascript, время macOS, обложка, шина событий.

  python -m unittest discover -s tests
"""
import base64
import pathlib
import plistlib
import queue
import subprocess
import sys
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
