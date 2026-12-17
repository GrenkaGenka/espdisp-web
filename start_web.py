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
        "eNq8vel2G9eZKPpfT1GGnayCBYIAJ8ughiPLkiVPUotOq/uqdawiUCQggii4ChTJMMjS0ImdY1/rKN33uldupzN0n5wfWb0WLYsW"
        "JUrUWvILkK/gJ7nftKcaQCpOH3dHBAq79vjtbx6Ov9KKmoP1fui1B8vdk0eO4x+vG/QWT5TilRI+CIMW/FkOB4HXbAdxEg5OlFYG"
        "C2PHSupxL1gOT5RudsLVfhQPSl4z6g3CHjRb7bQG7ROt8GanGY7Rl4rX6XUGnaA7ljSDbniijp0MOoNueDJM+q1O0ve+v/XP3v6d"
        "/Vt7m3vP9m/v7ezf2//l3vb+PW/v2d6mt/cQPt/ee763s7e19/j4OL975HgyWMe/nteIo2jgbcAnzxsbm19seK8uzCy8sfDmLHzt"
        "B72wi0/oP3wyCNcG8KDerC9MTOGD5ZVB2IInM1Mz829M45NupxfCg9abrVY4OSsdB80mLBHfhN7DeWwXLeHX4I2FyTfw62oQ9+DB"
        "/OT0m7UaPgjjGL43FyYmJkLsZgj/+2/LYasTeH4/DhfCOBlrRt0ohr1ph8swZiuIl8qyFlmXWlO9Xp+sv2GvqR7UWxOT1prCmfAY"
        "z0yt6c0gqAfz1pommpP1yYDXpP6z1jbVPNbibaK1TS7Mvzlds9YWTgaTU3WztoVj0/Up2OihrO51mO98tDaWdH7a6cGs56O4FcZj"
        "8IjbzEetdWiyHMSLHegPup4PmkuLcbTSg+neDGIfV1ue9Whb1BNcXtma80KEk61P9dfG69WpaS9ZTwbh8thKp+KV5sLFKPR+cqFU"
        "8ZKgl4wlYdxZ4MGvtjtwoL1rMAGEu26w3vB6US/0XuksIxwHvYHMcmUwiHrQjAfq9NrQCfzWD1otWtYb/TUaflYtMA5anZWk4c2Y"
        "ZzBBaJVE3U5LloFHUHa2Prt4Otv89XvNlTjBh/2oA9cttuda7ccd2FTc22yffLplPVmnb/2jPH2VronpuQFbFcx3wxZ0HfWDZmcA"
        "u1adNrNphQvBStfZuSqsdIkggTcidcy459Zm1lKr1TPCZY+1wmYUB4MOzMSDt8MYd3GWTgahLLSOByfQWIiaK8nYzU7SgUnjnFcG"
        "DPoTqdPQw0iLsWhhAVAdNeS+qjDhVYSCbrgGpykP+ZkGIPxxlv4dW42DfsPDf2e9Rfx4DHsKup3F3lgHABTgA4fEk1MXAOAF1z88"
        "Aj2Pv+7tfwY48Pnek73Nhkf48BFgvy3AiJ97e9uAI/d2K97+p/gXcOP+3b1vAUPCxweAH7f2voG2mxXGprf3dvdvY7v9e9Bke28L"
        "33/x570/wLPN/Vv7d17seK+P43IGUR+W04+SDu9xMug0l9Zh86M+Hc1Pxzqw67D+6cK7qi85nP1yEdjz5uFo1U6PUMAaEwh4YWKq"
        "hjulsYIXrAwiC0KO4XWjq3XQtudutjoL6YMmMh8HvZbccIGj+hv4Kz1YDTuLbQCFN2o1NfFgPskeO/VM8KLnOnkwBkgjDQKTQlRg"
        "4YvoZhgvdKPVMTgO3iJ7F2u1H9mTvRpHQG7h47VD38SZkWjN2ZmZWvraEslx0Zv5L7VvxcdEZ7Dahp/GEsA2Ic6RjzZvZVeDuBMA"
        "iu+GTRj8xCBeCa+NRoEZLFdtEZGVTaSjaMsaj+XsxDRucrZ/OVi9zE6PUMp8N2ouzQoC4c1WY1ajpdyZRkt4V7gJEt3cRviDaQak"
        "OLcVPC87+5a3W7J+ItrtoBWt4v3D/6tXpwEcrI2iuxuv9LLXoPg469bFHuuGCwMFuNRjMggGK4m6hQ5oWb/zTjmwpjZJGsg+OU3M"
        "Fkkj3iWnjdogQb63icV8ADwn4VAL/1bwx+f0RP2893RvF1ErIdlbDY2WH+x/vvc187L4ddvga+RlkYvdhO9bno9Yfu+JdykOkY8e"
        "vxRHi3GwDB3A/wPGxnF3YZDtvSdAFbawx/1flBlpLwcvjULrE4L/vIkpjQThCIH42ee5GHdas/QvMB3L8AzuIWzZynIPTna504Mh"
        "/VrFqy/EZfV1sgYjV7wpnEBZHftEhvLBKcQDc67NpQIi2urEAJ5Einhgp0sYUy1ZAclyBPJFFBcTsRm9YMV7Wxv3Js4eOG5rMwpW"
        "D2smcMofDziUJrASjGXH6tQyS1q51fCAySBl8q2VTs/wHAm1WuP/kFOTr87mDt0BqkSAvKPqg2LbxxRrwOvQvxYzs38BOXQAN/fc"
        "edj2RIqIE/0lznEAJD5ZiGJgSVb6/TBuBgng3244APRExIX6r9amwuVDkTJzt2o8xwKspSdWZXhKT4bpQHoetVR/UxkCK1KAPcZk"
        "avETf73F6+UiQwArnjp4xZONhU6cDMaa7U63lQMu2BSGSv6qoDvloLScS1Wv6ysug4++4DRN3DkXw04xgqVf2yB/pWmJ2rbMcdi7"
        "oPnPbjBPdyaFAW+sAOZaWB8TfQqgDOSBxubDwWoY9g5gb3OkCs9jao9KmP7K4CrqfU70Vpbnw/ia8wxhxn3SD5JkFS6metroRQOf"
        "frqmUFGRdIxHMpPHOx2GNT60OuCA5RmebmJSSKM+y5nazVV+33oPLsxiaL1Wn9QHbrWiiVitpqZsjnFixsFdNZYNXg79TedLA7QN"
        "ilVxmQ+R5JK46ZCbOAT47twM3d5ereG1TY05pXCsWkgdSY6FAA/D8GWAV/0wVLO72WmFUYpxIakFH6ihpyZuti1OWlhot48qyOrO"
        "WoG9hWs8gLWqQ3eOBb9o5QUsXzQoY+FNmGKiWXPe20fIaSGft3/HQ0Zs//7+nYrH7BzygMAi7n+x/6UHv9wCGfwbOIot6wheTehm"
        "581NqUyacZQAs92x96baB0bwcHujvjGLV7hT1Z9G0XLBTAw2igWZ42ct609YQIyMoyF3gtmoOYk4GmKqE/bYgF0H6wZHvnps/s2J"
        "N5u2nEwMqSFYBFI5MCM9aZWcjU7r+oa+yqS2sxwshmNxiHoiGqXfWcNbELY0YExOpLEBb3Pmjhjgz7ss6V1PM94OazqakzLMF4kq"
        "idY74g/j9eqMt9IZg64iIgYV70zUg2MMkoqnH6ZEZgClMRaa7XHoELUKgbUmQW99FdB3aKGWbVEcfUqKoyd72yDb/N8ghJBIQwLN"
        "7f1fwiV4tv85C0K7qKGHn0hJj6r6XRBr9H04PLWPw34YDHzcv7GFTrdbUQS/PkUSBhL9cpbcGb2TIdA0rgYZG75QBk1rlmpFmqUi"
        "WWQiB/onC7kjazIsgTfbYXPJVleMUsvmCOYw51QjM06yHHS7h+ZNshxnqqdq1MuVvXOW6rzWD1aSsEgkJxYqDFpm6QeoDuW4Uidd"
        "ePyvwkTm4CaFVThAGws50yg6raVOz4IdWzd2aCApZtOm0ojUuvvWwLztfy24oI6bQe9mkNjszUQOizaZh9uy7AP3C4OEGSbS4rtm"
        "8jGt9XKV1lagV50p1J5ne8ieVy7Zkt0m3QdwRrYlCjewlnOvp5WuBNuPUEXx76M1UdxmhCJKjdOMWqG9K646MYdF4EUI442LSRHw"
        "PHZ8yuHwigxSloa/8H465Gr6EOQqPSwgi1gUk0CTut2RdEpt0sudOaAFfOt0v/9+JxkIo6WP+c2aTRyNklJo4nMick/2dva/BLq4"
        "JSYVpnGt8GbyUgYhdVrHjJTGnYwgWFliY14bifJp4b1wcD5KBhmRyFH8H9P7BAx870JvIfLmAd4r3qurnYUO49Mi8E+9hRDvvDfq"
        "WqTehavgvDrytph2xUpkbJIj6maeWwIv/8bwaGFMzY67CE7wSbQIKLmYtRugoTn1q21q4Sc59wt2o9VqWVQwxfpyz8nKsth/M1bi"
        "7L78F+nLcqbzKn77MFgOf5gerKDjuZXlH9avY5igC1DIsOB4V6M+ug/kzMHxJ7Dny4qe+RHI3Gg2J6u0tUMLnEYc64Ec3mS+xi7P"
        "uJZrtDPYkP0mBEzM47Db7fSTTpI/ZRihl76VBZtuvZ7aYukkZ3tfhfZpSekwpMfB+xMTeXjf7EbuHo8UtQSta6N+td8BXt+1FiyA"
        "UApiEHBl6G5g29jrtTxu65BcJ6ti54P4h7snuPLRRFoj9Wp9un6s3jLWVOV4ZKYwr47+Joo88Le3sgwyebPhDYL5lW4Q44PEeUNR"
        "P2ekicmJNybC7Egub/zqZDBVmwqy3f1X+MW82m/etL1CbL1ZbdalFjkan0G00mxD93x4DNDaScVCH31Xy6xduTK8jWu+n9ASbe6J"
        "DY8cHxfPuePj4umHTlni9weQ2oQLk5woAZUpoXfd8VbnpnrW6dEjeEj3Up6SK0VJefNB9/CbNOsF+l20QJc8stzj5y4wYSWPxGFC"
        "kSdKe7+3/V1kIOhD4EK/WfI6LfoAt7tX8lrBIBiDbydKTfrOEjbsEbwAw/ap1cm93+VycMc7anqtaMAdYy9vw5eTx8c78D8e/eDJ"
        "zMVNey4Jfk1PBduc3PsXV7/yEkOEA2eIcJAzBDw8uffbvU0cZP8WLPoxqnDcQY6Pw7nIR+t045We2XU6YByYrecl1Ui+noTJb+Xx"
        "xbv2+ZvVYE/zg97lFTwxcSg7abyR0vODWRHs8QcG1DA+eeTIcTR9wxNr2my3zcAq2ZhL1ir1hpIOjneVocMCQ5jW/LoFXTmd4eYw"
        "6lW/cocnNdk43p5AgGNL/ybMfsL6zZ45yCMG6JD/BaibL9xa6Gn+JKvcyMmAnAK2yZkAW+M+ej+Zewt11jt729rXYP8u+hSghxg0"
        "3dZ7m50OWsesVfCPJx3W4Hh7kq4SjgPrmkz96h72JXYNlj1iPAyA82vlIAFT+8KZ+fe3/pS+DdlZIlYsnTzTjiNgKmWpZ1uLoedf"
        "Cee9OaAxQbdc9fZ+A9jka8IlX/B+ob8c7cs2Oczh0ZCjBT5jnznlgwyb+kt21tgidb97FLDj0PQe7ujm3tO9zWqKeTpz8YMxvSp9"
        "CJ+TXYGuPLyDZ8GKU/YKoZv6DY3+FH9HlStOMGdSPOE2iHNj9B5+3937VqM0QcPV1EFbt+oQx3ulM3auk3PAeA54uiBQErg6h+IR"
        "XTlRskScmmBe1Ao/0ZthwyOdeXYi1oGjjFtSo6Lsjqh55BtxtFo6mTqV4yTpqW5QGi55wCE1w3bUBdRyoqT2DbjyoKu2uf7mRLU+"
        "c6xarx6bgvX1AUGQ8vZEaSHoJnB5kV9sRst9kDZg5dHCQoqm/U80EsFKb1uQkJ2bdW9gcu9EObfmdxkY/CL/rmS6O9dB6oxkBz2O"
        "6NLBR8DUaOIquG+j95evoMFw6KK/C1++ZWj+ev9zvtoPyGN177GH4KlP3HiwwkV8Qj5Oz9Gehohs/9astGPU4Nydh/Dlvlw+vGCE"
        "7ODmFixfI9nekpDNxWgQMd3MIZHe97/8NcO9NbDeHkAov0N3LZra52wWvAuQjKiZcMQjj+4h+nQBxkHjCKyblnIL9hn+Tc2S3KE+"
        "Xg3nq33g0sl7d9ejDp6xs9gWL/oJoJHP8aT2HuMGHXit01/xRn9FaAXm4NH8nuEciS5N5hOC9P1J4/U4mg8NGfcoIANgHTYItuMJ"
        "ggAO85D29oF3+fSV6ZlpPO13L519B7fuEe0IYmCEQly4+No9ZT83Pl1cLiz/7v6vMO4D9/LB/j1otN1A5H5/nO/Urnf6zHsVj9hG"
        "BKaHaUe7infpwofvVPAJ7ML+vRRolYq3J3szDFfUxz24uDIYhQER+xFsGJDYUlN3Ziz7IjvFE/aYgudNmajVz6dhR2YNjXpIm7/J"
        "qyfiQb6I+NNTvC9C8fACuRxaCmTgR2ZuHFbsAC5qTnO7KSaKfmDtwUsxTykemYFmV/wqhdbt3yvmrNASxXODT0QzZOKo+45QKOqn"
        "EPXhRsyQntS18ZBRLeWDjDJKHQQy6eNJSVuLdDtzGlmXFIY6E/SaeD7qcv6a4OQZIi0Epmdp9FchXMz+JASoFFLwGGEKL5p7p+DS"
        "/Bv8fSrbUkCLUjM63e931/MoGzExI/uyodDhQ5pB/61oLcO02ogsnysxxwJdCOed2dIM5iNw1jvq8rHiDAIb/CU68D7BvUKKvX+3"
        "YuF1ZiuMPR3W/wd77TYLnEX1iMz/DbjaHTm9L9IsWgaLm3XG4SLcOl6q4N8vNKLOXfthoC6zRafjMCjco1177gJUaiq2j0GGK1Au"
        "2eqGbiFeJ7HoKTlMW245WQnDHfX7//hjAdPjLuTcSte6Pn800YlwULeYeeLuZQs9corYIZcJmD1OI7PJIw/2N9IPAM0OcziaCSk+"
        "ZNR4p/jJ46xyNlQZ57qLc0Z+Re+ydaH3P5/lrb2jOTXjyMHyJsYO5bNMe/9sh2cK2XJo0osdwhd4y9FrBKkQhXem+TaxtxCwRoMz"
        "QT/DKEOjqE/E42bQXYHV1aHnHVrNQwyd2v9HpG7c5MB3J7PvevVjtRebh+4BpRsR9IjJP/zYE+k3R4+MRBn3BiCHDjfvwE/u/R62"
        "91tEpSM2djlqhQdv60IHWGT4Rw5foEHJDqybABjF6IRDLxk9erDTbpd7fUSRbig2COojNPk1M9M81qH7TgZxOGi2Syflg47fIHi9"
        "p8jeD9ve3xieFnlPS6Bc6AOzQTbEEjufllAnjNCJxoYTpZlaSQMdEfjMKLmyeUrc+jcXeT4lqf+ZCjl5yMhHWEUALDyd3TRyxGuc"
        "4nRe7DQ83iSlS3oK8ttn1NoKg1EMMqNVvMgWLkEVk8Ylzub5331V5/N+TpEst7VGJvWk4n331QS0/FO54s21OwsDFcf4gPC3qEpQ"
        "7cJKEsCpswiafLS3kKiqH7bVgIyFnoqsoYDsETLI7La5wy23eX0KEJ0lV5zlEG7fwQ5hbyUKCE/kM9ImfU1c/QNCj89I8CXZZQe2"
        "2mDSFFGophBoRUYntPCZ1upoiWpTxOZNkjxxXTAeSxDc/5G/lix8MGI30nG+EJrl18hnBzk2zajjg7SIoEniH3Aye88O4HI8cnAq"
        "mQHm6PvJkZcqo+zM04fJNH6N4n5WG3YgJbaxxx8JEjcdZEyT/QgD/4m1GoGDLLpuXowvI3ur6DygB4C2bTwpYSAoKnj/F9pfs4GQ"
        "zkrGLfJofkLS90MlNVrBaXwdAClsKX1LyiuUAuLocDRPe4dXSIohApP9X7A8/sT2lH6sp7O3lWN1zm5PfKi9cQDsUhAHy0mumjBX"
        "t3Ww9jAlzOAgl0MywBxWvhKZnLUdsnVa03GXsDniCVb0fkliwdfEs90erezLmdnZNU7Koab2B+jlF1qJTNMrPM2KnCNi9O28ZaBS"
        "7x9RG7WHXN1/EgIXTuYlpnhh2Z0iqmC+IRh5pKaYs4PG7xhRtp4Hwdy/oMBw4DwMzaZpnOt0Q0W5F+gzWn37gxOl6o0k6lUCEFk7"
        "TUo+MI4P8hBVkb40X4WaC3ikQ4n6l1e6YVI0hBYS9JVlMsBqdVY8PmJNYZ5gWICvnKHPEQZ7yUuj9/J9MmaNnPw/Ewg+E/VCrph3"
        "8LyN0Qw/zYk5MneCOWyUfvHDCGNVztMzmTRxeE+Y3GYsK6JzTu+zkEV5zh9J3Qt4N1+FlKOx/sGU+t9xTFLCPyVqLdqxAup8SDxo"
        "9ovO192q3+ImobqIzfVa4a1ZQiAvmxLIzHskwdO4qcR/ZWaMvE9KB8Uo8hnxW8R5wUBPGIGSahhlt8xeEhq4B/1jHqEvLXuBPhiF"
        "iCsFsdkqh4aNbpjEpXMUObqcvU20Esg6CVc+JBUaMWmoF0L5+7awd3dnXcbcji/PXZINeWw+3EYYQ/pBRgLSPTVYhvqcEDuGJeVu"
        "NCyQevlWGqmlCSg/JOnhoccKAea8d8U+AUvRJ0mUAjZCVi37a+FvVmA/Y8kkF+5BHPmdWpo2CCt9IMob7sG82BHD7sve0ryx/8/f"
        "uNGXa45Y4ZNqQzI8meabNivmOhFdvMucFhoK3LeAihuAg637f1h/lWX37JA3R0XEkpQZLAuanKuAbskhZM1KZoI4Qh4YpE/e893A"
        "PMugYYANGQi6Wg9cdozMa40M35MHj/+pVg9D4lEfZm5lMg+6hhjfzbZTFmg1QpTjiwRn9wux+tEWaqufMOAwwG+dfctM3YECwnAK"
        "W9ryLWzbZ3h3GClamlEyqz2lq8qXi07+a7ZsPqeLj5P6wvPZSlWuKLTzXCg6voByaPVQ7NCBEmM4CDrdxHij9YTq46eMzl/cRU/u"
        "/YlO/o7KlgTiidGAK1dkrcd2f5pbWTa/jKsejxzEPeGr5w7UwqJK2jHeKxLDN0trHm4zjP6C0S68xIpkx8PKZmNx9Is9xcOSb8I8"
        "bs7L6pgsY8Fo6xRIE6jgQKyTUibTI7on3xJiTEk6hpxWjPLvKf+oyDRA+b+y4KmeuNqXLEYU3AZdbgluYzmLSK0SUN3XYJD/zYiA"
        "GdFfMsjglTX2X0BnNUX2J6any4oy/o/9+2hy2GZN2DYho3tycZ+aqVf/SgYVPN7Tjh0CB/pWWKM0YWLPsNtkFTE7j1+M7JkJ79wk"
        "g0n2pYONJDi50VIw4uj7WkzZEtWlr9CK4o2/JvQCI5dHyL1ZhMEY4ocZrsNBgeE6HKSc//4SM/YhNGhFFuyMOimFUFAQfCbHv0Mq"
        "yVueUoJmlIdWBk3HsgRX4d/TVzbV2NLC5usDXFUksS3bCKFEEnc5p1JuABW50KW822ikLeI/t5jIf07QcQsxo+MksktgbfBPSnYg"
        "f5FdgrBficyhMQBCvHMyR4o0UOgQNlr9pNR7B5m3UsatrAvYX2zX+qFWrb/UpvVDLFoH72ie4VWnhU3THWLMlEMnBawbo+xtNokZ"
        "TkrIwe/2fpO5kNq5jDH5F3iFnMFmLSCy7UvfMCVgmBVXriLjtlgNzAAA4OTc5SmJkZyCCKIfoCUGmiz0E5WAQvNcaAN3bCh726WT"
        "7ENfaDs4UqxqDbph6RCg8ZRc0m7LlpLgjyLkSwDnA4ypVXd509mKQ/ZSp14mflAfE9TH1Mv0cRg08Js8u8xxZikN0/aJ4tco5YwY"
        "C6dqYi18c1pbC2dgy4Hk8ks3SydnaugCrnnUH3p3GuwIiuja+DLY869oadpyjWNuB0g84s8tDfe+yDcEnehusEUCoeWXZ7lzpu1X"
        "3CXTlW+su0qXRbvDs8kTfkPhA1XR8P0RObltApbfFPueZdVQHIfwm3Bd4dj/J/4Gk71Dl1Y0IKkJHSnQGgetoD/IcNueJHQ4xJEw"
        "9/zYk0uOVBthpKHZ0Bwm2jGU3vP8qQb8H7u4qz6UO7yImO5qtjRNxqAkz7YFmGF1Fg9GXE/oXB+ytdebQNssjDvRqJWZI7irTMH3"
        "eLRbtJ3PmCVgL2DCSbua+zSMtiiAmQmFF2Al/8GafH715/Xa97f+qT7t/cgjy+8O38qK2jTtf6Pw21PC36yGYbzoTx2rfffV5ESN"
        "fSXh797T/dvIXioBkX0ulXxLHOct8Z+Qns1WF0HDjampqcOJXikgsBWL4kd8h32ZvmUNAPLPIGhoBWVudvTUVbZFflqdj9LkQ5L+"
        "SS8H7b6hAzE3ES8S74Hx0kW4A8j5nDUBZJ/eYV5Nyapa1Zbi/ZB7N0sTrl/nsoT5pKdYuLOkFHu3Hy6+xF0b4ZlptG3I0ZEm++RB"
        "zXN5uhzDaKFMChjRStGcm0EAL3EOxa4UGPjxcDaz2OuI45+QQqwFkrY2Eo9k/l0N/94ua18LPA+4wwN15Ep4Vpoj1HvZeqgty0Rs"
        "h9awn2hR/6zGZz3VLnviGy4wIxswSXlAKOOR4tseYOTC3f1/ZFHKECufPu8K4nqs/NJvExlCVZxym7M0e4KmYI1bGT0G3krDbGzj"
        "fUydGl58MXyo2KDnRG+fOArB3xECZWMtcIges2TKMYX1FbflgBnFw6ufssL0uZBkS13rv/izot24Gd/f+hNpLW2Vr+hCs3GUpBPP"
        "96N/sVMtcjAfKUpz+ApZ6Vx1H0nWBfr3Imn6MKFtB/ly5FDyLbI7FFlZlAGFPaVlt7QpJdd2wbh1U+JpvlGII2X6ybNoHXzrWDum"
        "tXA5Pg5G0W0bOA9h0rQwd3TzkOrIw0UZSZ+omy1w5B7dibEWAyiNshbn4P/fa9WUMrgpBuvA7Rb+1LLZwOb59DuCyFaOGg4vVy5U"
        "v9hRadaejTAEcjRiOR2MyL5LhMMILWKzCvNet8UHCKnJbYqN3KzYWhNNjIzHXaVQrC1XnGiT58Zigm6dOkrqIXHoYntENpDmAvOn"
        "+8LBBhzg8rJBXTr8Gj6RS8NKPxtrrf3aWMUJA38qtuXtgltsG/XSW/tbou7oCWkHc4mDrMSKEb91af1Kp3f5I8+HP61oNSkX1mgQ"
        "gf8HBG9mscqIME4rIdJhL0UaRSh+wrU4pXAeG/PzMJ4iVTk+UEL/3K5IVNzWVmmggn+wfNXpKCnuIo0sAW+lj4+mQ0wXasroDuV6"
        "JcAYf1QUv6CJI1PlbMcDK5RLRSADzwA0/ZbI1K4mFNlnkXpphkLyj8/HaaT9UdgNKW3822GyhPnGCzczD3MYxS4HqDDeEigVBwNh"
        "lbaJo7nTwJnrQTnORRm1OHJgW7i4p3zsR9JWyrw7BvjpZezsovN7AJ2h0aDqGZu5CrQxU0R9lWaWK4xGC06RtRCfwYrukwnnJSIt"
        "D8nVeJhYKsXLZGNOi7iY4nCm3IAznRuLVbNu+DBDl04Q8FzF9P/g2DMc9XK4EIdJ2071gN7rHHN8qHgx7OVStIqu9Dlxphz6a+ti"
        "JRafLQZqmQzkvL+GhD4lUUtIp5IYnpB/xK9zbLRC8TRtMxYruKVWXDfCrWOr5S5wIYUBbX8FVpVPJLVzc83AybPxWwkf3rbSQBTE"
        "jltKYeyJYyfZ9OUGTFKfJBwalz7uG+bjKltLJ3OTVuhAb/hVq1wtLWt23aJl/Rc+CBnO5j5p8UmnpThQTFhFatVu2FsctE+UJidy"
        "Y/azkf2jY0Ew1PkWY/j08JfgWNTwKqWcM4WZqfQUeuHqmG560MBpb6nimcy1yT/8UKz4gRAV3AwzsZt2JpccH2MvJ3HGoZIW4IDn"
        "oniR8t3oIVC8VKkFFOiMCKk7RERNmuaYIENDugUxEqOxpcbWa7UVQWkib2kQPvzbuXLF6Ae+tc1F6uEjywX6CblfH0m5AEoyEtJV"
        "fkZdPBE3beXMh7Jop9fsrrRCpEdxOEiq7VkXSCysqSQ5DsS3+C0xhpFj313mUZE82t0wPkWzPepUSEN2Tx+LyyrnIuxbJOVu62FZ"
        "7cQb/4j1Jg3LZSqrdCCmRYc/OSifzsMnue2JheI9sRF+jVwoKbS2SAUHglce1ma5y10JadNkS7Yt17KXohKzqtLQQ3IK/ZWy5OUp"
        "VnSeC2eV28bOaFJ5uJsOi8q7MEqYdPzjGH6fZEEH+DLlVsO082tUC2sp+Dbb5lHSKWeP/ADTf269z+cq90zDO445cE/21wdtwApj"
        "yyqvjTc2hrlvPCddy/Fxalw9JIeWl2MKPwVAOUKFIyR3eypNwO/sQOMjBzuC5GYzcHgqzF0lKSXCm657msUIppIb6NwGKdWY1YrS"
        "5ut2Z+mbsCccmM6ieVFgOhrPfoXOO89ELlVFrYBBdcWQVJj/pQ46yxyU9enQAfIFOaHyFUVA7W3lfhocuPwENqRPepbEAlB2R0wJ"
        "tJ5wgk54nZpZHUgObVopqijFJQjAj37Ib9mKg4UBVvmydgW/FL/sBqL/X1G0rF/9KX1RnDBLRzukxyB01HBC5K1ze5n4ez21nFB5"
        "90rlOzTHzYyFJX35Dr4zv3XNKvlXBj4U3xjrCOgFLk0MHGCtJBU0TpQmpkiF6J5AgRJyZYDZ604W7gDVbijpnHkJcb1Fe3B8nJAN"
        "5rZj9JN2eGVxkXOiStRKtKhuu/F3/X+NDsEIftDy/YBVOllv1uMAfaoVtoCvNAvlTXd8nFPsOTn2OImp4Cn5bPzhnJbzQWwniUzF"
        "LTeUO0O/U5SJYt4RMA+QP+270qeUDSPyLmTfkCwpdjqTzRHNL+Zhtn8S/uIB5j40rxoCYwFiv3nThTdn64Qt/aMVjC0S6K44mjqq"
        "2C1Azy8dnf2SEdn4zyTaghqsVNI+Moo/SXuIc8HD++TPyerNbeEN4FxeMljbe/HoZcO16RU7SFsIytHx7z/7Nb/ueFCNs887rAlY"
        "E3xZBALxg1eK2oekAfuGUWbd6695vglS54e1MrxOC+VfFO9qgvMV33pgYDvO4ywm4uXuvzEARr8kTcN9a5iVRJmCTJJm3OkPRPZb"
        "jlor5N3FVa691z2ARuSfvIU4WvZK1XH8Ur2RlGadJmSET3Qj/srNjjSjHjBhr3knPL/TKnsnTnqtqLmyHPYGVRDbznZD/PjW+oUW"
        "/jwrzZn+nvBe84UAg1CExZLoCRJU+I51fOg74mz9Jnw5M1iDH+ADDnAGS0ytDfzSRAsbHQE52qOJn/B6K1g5hgpQqy+YFSJY1l/j"
        "lV6v01uE7yTqz9LbgwDlTWkz63nj497GUgdT55ZWkvnSUGuqOa3jAxpuVrchvV6F0jJyUzsx3FO+CY6ZgAZtBv1EDUkPOEmPmYX6"
        "D2ezVlmvrFbalaVh5q5S8IhxtNBpGxiaxNhr5VPbZg8kwo6zNFZ+cgJrTleC3sCdF8zJQUd24VOGaCPQqXw5cg+ekkEqKwzDchjF"
        "3M1khNM+jJUc21lFWSklzU3ZmvjcT2HapZK7mSm0qXMrlFa/+6pdqmj7eMpt4DkfJAnBdO9kDBquF66eizHT/QkPC/vMWsMpW8P+"
        "fZSeJAJrl3bMHIR9giQxiqC/w8K3HXqHgVg4JNZPSga54MJzZTFT1Nt/i3eOp0jx0x9gqcQ5uhsfxUFz6VIcNcMkiWI4HcaaBjJI"
        "b0exD8xFn+QtXsDeLnPeaBeOgeMIL/bmopW4GeqbRhNzorh2RYR8QN6krEdJZa5zXea3TUjark47qUTx/fuu/992OqmbVkGy05WW"
        "nWnSwLh+hIw1wUsFv55dG5i50+S3JZueJUZts51f3IE/I/c0bddA2isaAmvdMLcB7niVXQpoSrcR+EFav60c2RA4yrOp2DyDVbLj"
        "7W3RMj75IEBMOVOreJ+sBN3OYJ2+8QI+4aN3HPkBK7CB2PjOoN+H90lFRWnrO/AU/T4FjLMAZiDZWSujukE3C6cMqkR9TqNnZedm"
        "+DcyZSGfL/58KH9NTGLjrgBX+lw5QGm9mvKGFt8UlWxFJaRVMcX7d2nOpG84wfN7+8LcpfdP//3c1do1AYWHbnCH7TCUCZPAczSK"
        "ooNCKCTlVjKI4lChIpoEJ/bttE5WXz+CU3BDAnWxQm0ebVgOCJ5PBLys00MXxnz6TC/RrvaVfVeV1kel78iGkeZkLRV1HDk0iSZx"
        "WyI2jzCaoqBNxermxW06uY4MvwmXmcDSuNToaBFjCdwkDztCHmQH5FAS46RoBTOryyVWKrwUJLqXG5YXdHFM7hGF518yLJddvYoG"
        "cE6J2VfyBrtn3Ph2DxWiWmUURzWzsvcQ5i7sHUUhp1+3eYRRE1R0g7Dfp3x6ZYVb54jTKwFrGoa9kmEisslIXFaCiSRTBQvtbhXk"
        "slIDuPHCGuw7rTzfGwMSZpveAzlXYf8KP7oSLGHEmyZ146+/Lg6c6DrIFnLYfM6HEWGZHsXR8OjMXOXk3nT4kZQjkQ4iHqePcPoA"
        "03+iie9IUnEGMZdDQKbBFq2IA7nNmnXbS9Xg8SoWtFpY6bFqRi/Yx9LJ9o4wd2NvyKmqz8Vp9dvdaNFfTha5UjDz8IrRR71DmTh0"
        "hMTrr20A4+S9DZyMX64OovdRnxt+1FkOgTMBLt0vDz3vtQ3oa3gdC7OE3Spy/me4xqx3lHrAvob/0FMNAAKibvejiJC3+nqeVD7Y"
        "gudAGpKy09kJmpSgd9c7A0DyvkJMRhTQ5A8O4J7ytZVTlrh4UrEJFRLahKezdWRobXU4YM80H2dT8ZrdhHgQe/cSkZLYgw12O0lN"
        "Hb/hU1ImfMh86HVuDvsHXfL+QR+qwkXZbduKBqYhnCVswpj+T0GoVOdoFLqCYoh/fuB/XgbJFzvWGIRB/9UpbGxnxaCI+ky/HjMJ"
        "v01H5Btu+pkKiiWmcDbDvFlhuynb3w6p+jGhq3imkWlLRFKsZwLbdrVarWrR95OVMF6fI/t1FJ/udv3SVQo7hbbXSuVrStKc/zBa"
        "1TjEQEE7Wv0omPd7cB4VbwH6TBT6YUAwL0ILPMsFZNVlNl60QFNStblFbkZZclBFxzgAsio08E6cMB1An1V4fnoAV21+BW5giYwd"
        "bIEPW8AEyyWMeuWyegE6uYDVilAa73mnvJrX8Mbq/OtrPonn6Q5VgZJSuVwVX4IT3itRj1/qLHgwgPfjH/OiyzAGffBpyCHelMKF"
        "DqpRr9llvOSTHkJto7Nq6gnbLoXrrWgVh/dDar7B8qCj9al456PlcPxsr6VILhoSqY6GBp1dMS16V05fGDt9+cJpa9c7uOkwxSpV"
        "dbq44A8A3/XUQ/YDmLXa34CfNrzTcRytXuYyQh3vqFev8KP3qU5Wxxvz6vC0x5NreMDen0XVQ49+GF4Nq7C2a2ZHb9BJr8AMFgCp"
        "tcogkw1WYtnykKpNA8i+HS4EK92BL6erNw8mevWG9yOvd83exgrhfj4WxBG8czpWhO/St8g/O/iCfS0bxTlk0y5QfK3JAP28Oqv9"
        "Ou2cCUS6UuaNdHYPfS+DVussrha9WYBqxYADEWYAvhUUaDwbIM2osjYI8GOUgIAN11i7ml4r0fJxh18J7E3FJ4HeLJhtWQoIsgyc"
        "+g3fUJttfsEB4KchqrRoBFSLYUGTktfpwa292VkMALOUGfYN2SiRhfgZu7TR/t6l2LxndlGUrHMDR42NY/WU8qxlfFUxqsJ0wzaV"
        "sBIerxwIiKrtUq5q3yzhCpBuCL0i4eWE3K88YXEzpzSGBJfR/fraikIUrv+ZEgg4sYCVPIAEDZjdIlZU85fkag+o8BefkUeW4jmY"
        "VrAYIpK6MAiXseXPfkbqoaHXDDB1rG7PD4cV3mnsteLddDp2ekxUj9jK6o66gNuSoqeWL4RFAWXzUHv5PqkGFFbz8dGpKmob6V6z"
        "whGw73U+MeKBlqqI2IfXASEjRJBmFDf/9wXMZWbj01ljvDOnL801lAmf/Wy3U7o2kqJ/QS/eVlKiDimpNwCLOWllLLMED/rdVxNl"
        "QwQx4976maCf+E3hflhF2pzVN3R+enoayccrfrMa9pofBMmS92OWj3G6H8PP5VkFddrV5QHJoxyXc8eDNg0MeVN5YhBlpLOBaGlH"
        "HM1Q5ID3DDSa0LpNuf80tVfgeESY6iRvRUHcgqc+3FnkianFKa/kTM3TitCnPIaZm5mOElFoXthLzjRKePKjup6Z5kss8wOY1ROc"
        "p32D35YRbt/m+oG+YKrOT7HYBWw4GVGBQ62yBbWcYkPiiOgz/AEuSPMi8LVKroB4kFX4RhkVmeJYL0fyapVdAfXr6uBRxXg04p4q"
        "3tXVite+hhckhuOvl+la+KZ7fnjKu5qZ9DXYpavqCz6m36+pso9RirEG+WLVO3nCa9O5pXIrqB23Eh+Uhq9txPjCBL7AaRCoWWkI"
        "13R1+N1Xr220mRn3qNLfkA4EpJ6LvG7fgK997YB6jo7uV749ou4vEiln4cphCD611e49FtDoWjRf7/8PSqRH+TNgkjGwEoPLpPHW"
        "c3yiHchSNixrKle+++q8ykHjaMpykInniyR+B6dtktKXK3k2M4s9Y98kmmdaE48wit9RWiVRVd0A/UAxgUpXlic0m6irh7b6vnCf"
        "MzoerTLLuH89pSgYEQtZq/C/NEbNkW5o3WiqcBNAbDkZGEl5MBL1ppJJ+BjlLWGc9ZkaQMnEsXJKKSCIAO8eX080yNH9gc1epUKW"
        "crHgOzG5+IR81nUzulCvex8Eg3Z1OVjzgUTQ54VuFMU+Bm2Pmx9ppHJ52F/Lk0qLlbCHzFaTkj4pj+H+P7KDYDoa1ncUweUG6+IO"
        "mYQHvctJPbmtEjArr9Ecrnhz/xcvdmYtrqk4gY6dL4cCTQmQR+fKMbRd3VJ99x+RxsOKDXns+ITtAMh+KsH4z929Sqe1M2tk53zO"
        "YHfQefifkCL1gBzoldw46IxVoOxmL8rJrOAccEOY1pSq/RMAxyrhZ/xAGSC0EgBbvReigUV4zuvm5dc26E+nNYSPS4jwlU3hCjDT"
        "xDOX0JRO1z1dTMYB6w6IeVYgd8bD2hQzTLukHrDdqcsdDhTZR5s+3m7bAiIlhY1R3+P9Qi7CL9lNQGCQpSuJgRIplTUTIL8anu4T"
        "5PGOcnfAmvuyr37pkxIrHqQZtIKmQFunaqgvgM/HT3hvIkcFHxvc7ycy5ifWgJ/M0pObGYUfNRaLmbGWfWKGTJrwPWdinDGnrBYo"
        "X/WA8BrygaUSThN1RFYbYW+uVROQvnw/IsCJ1KvEPSLjAl00lP6FFkbvW7sRtPKnxklK9NTka1USJ8A7gcgQKD9Qz9QERlM/1Etm"
        "lBtT+aNQ8gs9CH+zxsDX1BivvEKjYBsYRP3Cg8SYQO7MoKuossMGCQSiO6FvxG4UCUgnLcSIOl8VmGuXZ23VNQpiYq3bHZGFTNP9"
        "bVeAEUucg023nHR6DgY5FO+hKPzv7OglN1VZMU/hI9ZG0mNn1E9TQUqOrmr4WLyYi6C3jeu3SrOM/c3yJ6dKHzE6gkstK5OLPlJy"
        "g6VTaaVQyLkonoOzKxAn8IxbeG1agCLoFilkIvIAylHXR1B+1GNo4vbahj0y6rr9Vnk4S0r5Z1myq1zc816Dz+Vh/l5SaOp1pUQz"
        "eLSlcODQA3koZPjlxRk6gEsEnkh2g+QDtSHD62rRDt0obD1rNsgm22ZzCl5U4v+meE9kM4E8U0kyLMDamj28OVvrUAt39rqoe907"
        "bxuVzPMUcOEPFUAlASpMSGPw4x/nQxz8poEOPwvcMZhZxIo8mMtZSTAPmBqwplZ1HgXp4axbipkhEH4MVhi10vtzZy9fOP3+x2+d"
        "/snbJFM+IzxAfAzeNKnGwCKRdtXeMmE+JE5e1/2Oe/VwZoimk69ZOGEW/ienL380pnzPVOy+xS9h2hClN7T6vj6sXveOEhz5tKOn"
        "vOuea+vZv2+7eOVgMeEgDQQCqOmdZ8gzmz80iVqUXPIg69wKHDTptUoWBv29TsD3bW6hHCvmxvPPXT79wVmQMYLFpJxRaeVxzKYn"
        "W2JGJtJGPUApKh6ZlrY8NzbLiNLiOctFV7YdNdsREIQcKfzAbU7L5Zrde0BIr2rxkpJuZCurGn4mXoIgexRk9MNU66452KbM1v1b"
        "lSt3SuS7U8JToOCmfxKRUP3Wtvkr7BfNN0TXURv7yvh/V8E+tX+oXq2NTV37h/nxKrq68QVe6MTLq0EcKrn9Vg4cMLVKH8m2V6tO"
        "m7EnJxQzStOAr4A3fDORV3i8PC3j3JnT75/9ePLjCZs/RfUrGQVLRduKuvTi5IXy69TIXwvTJ5aupbRxpFDLMp6uiTCxtGpMPqIC"
        "tEfdtObiJgrlSZnuceqHNv0gaI9242pyTZGlyNj+EoMM6V6a7cQTeMU+Ejnju97cR2+8cexNyo6Gieb4MjwTvT/2bhkjfBASPBIR"
        "XhEAIz2/f8C4ABCaCCGptvZO2UTlClytXTtlBoSuD2jKKy/niQqlWklpNvb+wKkY05gshbw4q10+gSeNe105U3E1MpDWJ1R26E9J"
        "ncxuVrsVb1IhXAeq/EOkOXViR8tHrNvM/u/KcuG6MBzNbADsXY0FAbK6jDghEImAArBmqNPzM20+OP13CH6zbG0BAnEYjalKW2Z8"
        "wpJGqnAHr/cZq0ecRLOzlAWdfANQH4j6NqpA8DkzQtuFiSYeqPRJJlhi20ktZifzFmdWVSxxVzx11I5jwTPSTiDYs7EIMG5CVscL"
        "ItAFy/OdECOZTllHBOcDsFQWN6bfOFkcbZcoTZMfpAjL0zw9zXbFSvh936nCqAKeBbRyCMwZCozxmxXvSsU7j6dJ8ENsc2JbW8XQ"
        "vrxIJgW05i0Hi+HbwSDwaxW0jeP7jqkDu38n7rR8eIkMrmYM6rDaX7E6gUbUTc1iNw7jiNpIqYa3sCoLeeizQwvps4udcMV97kG6"
        "WkBKDWuEZr5eA3GtSov6p1AczfWv9fEiYt3KsrKnoBKk4k3V+BOCBvuneLZeBH7RuMqRX42T22ZKpQ+r2hWMI7fozMUPz114Rznk"
        "ITWtZLLxiLc9XDjKrLdLJqyHKjGnZTCMepfR4BO2lMhpWxBnU1EKRq/vevHTjebsmyh+xMHqXNg1Ggd28i+L4LnrxrMBGx5iuM18"
        "qNqJJMOt3b1AkUsZqEhuKBD6aJNRXbiSzL9FsoNx2SQFb1o+EKHDpOjSXtuOzYX4R3UaclwkKvvGwdOO+3UVJpvGh/GJUoI8VS6E"
        "aP+6K4EX0eBMO0rCnhNO425FvpdnccBIRvI0E95N6z8F/bieqke0hRJNk8ikwQ3AVOzlisefsOJwWXl37+Yk/ywuhUwKe1UCIze1"
        "m1VWpmKvhMLoAedSRold3okjR4Jkvdf0NJCjxx6wFO93eku+wYjipJLyCdBaEo6AGgR9ek0jgisJfZeXMWCpgqCq/LvE3h6sBh32"
        "Q6jK4L6tx+AhmGMpgkQtLqXJRo56wXeEVXjpzKWJem3C0xlUN716ZVqLuOVZK1mFDctWbAg65BLgKE0Zkf60aqyhF5ISwlk0Vv2r"
        "XEIMU3AbaB6Ple+28erWwV4sQj6l5e4U5ELRMYJGmfc0j8q6AqeasQmhyk8dkXKWQhH3jkz65TBE2ZIWUOGg3B4RpObCgX9VISkl"
        "3mGjiv0RGju2s+py0Pd9iRukNuVr5WuWQwBiEfSiq816s17n6FHjClAE1uzjRM8wMo9gusLTvdq5pqDbE8+dUVBu4Vz1+qw3H4fB"
        "0iwJBnxL0LcHncc26CqSvx7aJegNcfEre4M2lqcNZ5kWIES9tqH6HHJy64dIBcIqSEoJ8B7DFATvf2newCGuIW2QWSjXAabFNpUp"
        "ygGnfHwQ+6rE0nedKvBk/XsAvJrOEse2aTuXXY5vPsVTfUre0V8qmqlpAKrWCFmDhEXitPbQwF90u3L+oSx0Fi9Le9MnnaZF6NEg"
        "4JLch6mSST47SJFTlV8elhtKJaV0CcOKetKPI6wFah7ka63I10UeaZJe8ZTuzPOum3TCeDq67dpbKwsLYZwM+Zxe22Alw3KwdilY"
        "70YBKfRqE1PoDX+uswacTQ1EauDP7zNfsdIH7jV8iwLNta+IpHvJS79rQGrbk2hLLsPLB015howr4XWDCBoHbMCLR567q9crXila"
        "KmnnxjNwp3x8AtuScyqbymstx6vNckb0bd+28nXlcIMIugRD2nlnrqcPlefoHKv1KH9dvMsZJjA1UwwKVlgJZ322h6oAX/vH8lNJ"
        "hOcDS44Ywxd3U9ycK/CzzwHJ+vqXszTW6ptdwY2jrtVDKWvLyDjV5iW3GpleSW1yWfl2WxkF3dgBdg9V3tpp7mUlCT8ibsMfiOPq"
        "IOrzxpq7foqdbfmxFb1NjtsqNpvCNyy313zK9/2tP7kuqwYW6VnFG/Eie4oTkeDJObwX414b+5u+wzgu8UnkumtsluyDnjW0YZhz"
        "pzWHxx7/CHA4D4A45TRMWYC045LjT0SaBMxw+I3kS0i5RSt59g8CLk9EeW8nozWBuOmQq4Koj5Qwr3al2U0qXjsMgAlYZodgN6xl"
        "HhWwyk27CUR2EEryAL80z4cx74AadAjUOK2h/P6re3CpcRwnyuUC5hgpV+Ow3w2a4Zl2p9uKw54/L5NBywarKvHr0LYvOF7OJsSA"
        "IdsotghQ6HZkBDUyOttGWmUX0nZUh22mOC6m4hx2ezDXrBjBs0kfkEwCAKOURpZwa5hZ5pDG3/3o9Duef2Zy/MxMxfvbC297k7XJ"
        "08hQK+b7c2w9hgw5cgdn5y5NToxduXzx4gcN5srXKt6Z85NTNYsrvNnJMIUuv7fQDQYf2DwfbFdZcXzcR1+Tfu3nXmXndzi/T1bC"
        "ZICn4W94gMUHQD4bNCpzktDb34a9VhRf4P6hlfXIG5bL3lCwmGSJ6PM3HtAgqA3Pyvkg7wzt+24ZoOU8Xf7NsgFrJFWAEMivHpGG"
        "CnMZ5SNuZ0ajvkh+sePBnRzURVh9y3E2ByDvhYPzEQXCac8V7epRUjnW2tRiVtqfgx1yLgVfhwV4TM7EhL+46TtRTkNBqES9sjOo"
        "DuLOsl/WXchv2QgOieSxYjgIZVIYDGNMSqFSIp27mgvNhNA4+san6JS9AgtFYaIiVq9BL4xRMHoxGeiHlCSVkTb8nMJNlK9Wjksd"
        "qIo3RwkLiQ7TvGSQwVSGGh1x/aAZcBdCZCpK40G/Mw4n1YxuhkiDUL5ptkMA4140RudZ0vBPqtS4Gi0p6QQv7Nk4jmL/Ok3pFhsH"
        "UlIgADlcR4JoDeM8mw2vFd7sNMOkwvEQcF/U9OLqjSTqqdiinL2RN0VeEk4OuT87ueyu3jZWttmvDKlmZ6qKPDajqVRvRB0gzHDN"
        "OMrjVAn4RxmlAaP8Tp2G8sy1xnyZfkWzrfPfDjklte2FL67P31ppck9xsKPEtT/Q3jbbTmiMI1tZWYxJbWk8g7bsqo7XM671LbQE"
        "ytal3epHkmDiSEpaep6vduDyxuc/+uB9JLvHMVcX/G8+Pnk8WQ66XczNRX+vmzecoEii6mkoINYezx1dGojNZya9Ve30iSrjh8IO"
        "acA8X42WK9y1LH6/lfKYwW7TeGrDy8WPNBcHieETRCmzWkUBNxmkUyA//nzZ8vPPEJKcK3HdRhc5EV0uuakqLs6U0HSTshZRiFPX"
        "i7h1e2WI+C0LjHx190WFairjDC3VoKxCCmtlTNLIKeVPqmkPNxtFjYU0/rVIMVs4fkPhZSo9GjBSz6hMxva4Kj4uPhipHGZppTnm"
        "sTF+0NDaz3dvFn01c4lcW0KlD9tkI2uaMzqVQxeJDtARuuGNTByVKAX0kTihH//YS0eW2ZIt7m0prRp0pRr0t3QksuK2vE0UH2oJ"
        "aCztoeMFidgBFqXQgc9G2s0IcCPmRI4S6ogAgd9RVl91mqIbTd2c/APcdtzYacUFknlWKj9g5xjY4O9hDtacqkgh6dBVPNCkmIuG"
        "c0cO2hIvXyEQAArGUCFA8IoCAnKBoU6rkhk40RBUto2xwlOr35QmruQ6h0mqpXzZ2NIGxKFlccjj06wGtPq0xrjjHffqNUdvbAv0"
        "rrYhX8oXZwTOdDE8klb5WqY9ZdfNdS3OICQZLemGYd+v12o10SgMjQOE5KTLhro8ytXvpSNYMNmN+Btx1ZXf7N0fZ92/yv625Wj/"
        "PJ8sHYzHCI1iqnJTtlNVnlMFAl2rWsW7dOHDd0TekOTnVpJx5Tywy1wWFRR5JKa625y1hHwcjrDJjd2wn3BKc8mFJpdU/H1M/iE0"
        "yyZhEDfb43EIoNlZ7I1NoPmadRQUE8Nh+iZMmGxvrBmpMY+2SSUoNz3yI/Fcr2dVwz6ViU4nWXrAs6Y8Q1ve6TPvGc8H48/opsKa"
        "tTObmZ15Lnx3XqI347puBVCzyx8MSYtwSopnUpEbwOHnhBZxBRWTMuspBd3kOhRBey4Y4lRQzjqIP22kUrttjwqoo2wbyj3yl5zE"
        "mDnuKgH+pYsMVW9fOP2O91aQhHgzpUALn4cVSdUw3evRKfUA2qqr3IeNi6TCS36m/+KcYFVJM9lbvIKXOJPAQ9mkurb02A56LfLN"
        "6VY/5s/VecCy0IjQpHqIXGd/aaAxOiNoeFLFHJ7GJwr3pazncKpKTfpsNxC6pB3Ns2/TTgCltV4SQYriVWcIt1VbnWBReez3gzgJ"
        "34YH7kDS6jSpUsIY6+VhJt1qL1r1tYGKV0bLkowRGsl1jVfNf+YBXQbC6MLb8XAWUJcbB4Vu5kMaXUAk2cpPgTLai8OSVV6NovzI"
        "j+sxB2So6pTZfEkXeiAmdFqUzIhV3Vb3Ttip+LYzSMXRvJOQlEHn0uWLb539+NyFt5GsrS0AtZhlhR8FlFxoGUe2XZViSF1z7f63"
        "Kcn7eR1uaysboXVZncHf+vuPzs7B8BiU+TpZpWa1tVwH05FkSoncPsXL0jBFC35eq0x+f+ufapVp6L6SyTAhiG2TEKV915T6FfYl"
        "zNEg4X6FQqoz3IH1o+Z71QYjQ8Pkn7lM/M7RRBYzow9Dxe+In3OQXNaJYyWFrHYQ4q9ly7KRo9GHRdHkLq5kQwtK5viUQsjIUGkG"
        "B6YMs6UMYxcpbw5xPNOK5bF5jImashH80soYZp+8qfarwV2SOLIjGiexQwpgyXPEqeMnrhXm18uzqVqSCCScpcMhaDu6COaWXaZU"
        "eaR+a3Q+ql6l+GqQBGSpnXD7NK9L2wqn4xtTVeFOU54sS42bz1Yh54YtVVRKRuocNYTTKRdL56uI1DPFEx5uKmmpdojKyqDbVRCS"
        "wSDKUSyXpBfgUclbLInO0Gzg61PQXlYkxbAYq6783nY5Rfs1hTXAVFBroGKjbm2+uO/YQ2gx80CILqPbI9KXnCA7L4uALYWnpL7c"
        "kETS1YVOtzuHQel49V4FzFqatX+6jMIF+5Hq+PaKFduuSRx2biEGLU0TeimzxkVNJAcjDK1gQMWJOmgayC+IdFc3hPBWvLDXrHhr"
        "FW+94mGAxfAaOeZaPGhDc/yEbYkrXegnDkuf4uGJjuVh0bdW4mTg0xwY7OnaD4B6nW4uyRL4Ni6wAUgZf0CCwHtJNiEy8iDyml8f"
        "UHBEzbw2qOXyDwUyHU1Epc+ypTtOlZSPmQBXyqcy/JfReZeUIKS8sXZJjtkxYr6xTtH4VzvXKrhcJEaGQB/1OmXvx0il4T/RvqJ1"
        "CqR4f6GjODPak2p/JWn7epqwk9ii4k2iNCgNeauOOr4wSdhrEdBz835VwwTF2vSrbfyH4KOGn9bwn3UdzsA9AUVd7iQhwGfXp9nY"
        "4cRwppwC0T7jKpvbfD8QKw+sqh0kflDF/MXCidgxMBHZSeHd1Jv8giQk1BwpwOfHF9+zXk9CDLg2uSHCscmKB31gh8KqnjI/V6tV"
        "+oWsgHoc1E40snBV9sYA4srkXoOStwkhpDGjpVQ3MF34JWqFP0ly35lbWSYbRrMKAuhKM/T9RGWIgsPzbrL3uOZ5GVZ7DQeOAass"
        "NXBo9bUbJQO3CczaWn2FgQMT5zfZ92VpPmkIxLDjEPzBH/HaW12rpzDfD+A5Tlvvpyxm3H6KGeYYGNEk1jBtcCNUZyq0mmvJP1Al"
        "HFDUdzNxW4qwh3aFdNYJsdv4tpOliUnfz+sqJZguTG78La20Kg8skqmy0+XiNOISLPnsisSoKSR/Xn1X6YHQL0s9Mz5acFBLclnE"
        "+8nCanOI9oswGwq3Fz58p+GpeBvJ0oJLlvw8crOJ7D7jgtESk4h7waIxcvRLwOExI8tOvUCvOSeUktOE+7hNNcvucNC2nmY8GGj8"
        "nIdupx0cq5JeLgqa/0mnNzh2Oo6Ddf9qbW1qGoB9bRoQTwduq2wA48PyNQeRLkYD6UFwke/HltSrB0JLdDjAPLBAdn3m+2NRtFbM"
        "ZWSTvpbI/b5lCu4rUEZsAzNXX1EAroY3w3jdR1eQG/TKvGp19cY1zK/nNbthEKvxkeLH4tyFSeHEqOOsrPDEvTQavwT3WblIICxU"
        "cFyLXeHmsFNlPCQmGJmeEZlp7J5RSnj0ZoIeE34AOINxGryDBimGQlboNTxTGhxZwwcqvd6XnuSW31YVZDD7tvJodPxGKyZPGSsd"
        "lee3MnfrQExh8zk78Ys/q1p6KGWg/7wjodK95rTKqlQrR15Q5NQTA8dth2BUTITYeSexEF3kcc+fAEn2CjID5sbGwWoWrK9AO+j7"
        "dW+ikCOB9ww/gvR6giCHfWIQHP0Ovj8zPTU1Of3GTL3snTx50qvPWLwC9gE8BTS+CT96x+QBOfvSQ24pjmccZXqZpquXPGMtebIm"
        "X+JopdfybSl+3JpuevWXAjYd0MqrWPHF3/C4aYPHG8K9/riCbA771wiKaeDbxJY2mKCf/fDMxwxZwKdSltL1hkfbELfL3o88/zwA"
        "IWwrrA+5xAYGYcEY8GRoz+myK9sxJ6omqkGYddMFogVA9je6zCQFcqDyF92iJQjbCbUzmUtf/BlAnNSiKruwViB/iuG8Ko09pnJ+"
        "immaCsK5KjqyfoeQsh5GwnX1WpsCexcXFjh3uUTBUQhbxdMhbnbRG3TyWCVJJQCuEP2jeoMu7DSiKMFLgm9jShOzKJZ9IBOA1t6B"
        "hxgPmI6Vw8bIs56JulE8h7oM+LX0an1hZiFEb7y8BtVpbBJOBpNT9fwmdWwwuTD/5nSNmepFR/7CF2blmSV46UnlXbwZ17zjdni9"
        "nXT91zYI6KbeQKCbnKkNvTdqPwJJerIGoEc/1Sfxp+na8EdlkcIXq/PhYqd3Ce4PSpmL1SBu8hV+g9rClPjN6Tp+BfQypTqjYSam"
        "aOZvlNVyfI2gF1MiJ1z9ErWKWP1Tr/fXvGQ9GYTLYyudkrNujLyrT8zC3+PeefyDiGaqLH1+RCBR4P2tq2bW6hOTU9MzGEB9+q0z"
        "b589BxAEs10vp4MpFwuDKSlo0jTf8G70w8UKQL9x+AE0AOzy5cV5CqCszpOju4qzPGrnZGK+Slsisasq8rDvizaaf85xUbojCmEV"
        "Y0ko4LWNVAdDb+9+6vohSdHkyyJe160tuNHPkgHs2Q7xf7e/+Bch3xv9PNz7bh6ey8fCODBi4QwGvtFPI2DcFAv91ixEex7xrEag"
        "ln4opfx52lAhIpIdCIv/VLQakVgFk4T3gVVAmFLIoX3HOPl2A9Le6p090w2W+2HL0NnzeFWzt32Sbzu97xJaAH96yqRzYno6DZgg"
        "Et3Ih0zuzYXNYzULIDPncdXa7BR0zN8ov9zmX9N7T8aYwoLTxWaoBrtQ3CdKRGaJb8nl2zGPPGNjIAtWtq1ElDEti1M8ILoh17w+"
        "TfkS+DWxBJ0Uwaeco4aua3a9pVQMqbdACtWPrdjj4RF9rkvoqOYzJ+vPZ4Jk5snqPzFVg57qEtiuAXAloRx9a/zyGifrwRQR1WOU"
        "jrdSIGGWlEu46gnFc6enaAnGXatiIvzrOjXw6TPveRffA7SEP4x52Mp4l2uFABauWBo2lGX9tY3LVZDlM1E/qMvz8cceua4tzfsW"
        "H8dN4N0r9GPcHjqaPnyNBH7dax1febp/+7UN3BT/cnmITo0A5PCprIKXrqP/nWDWd6sLffd1UifiDyNm+66ZrUF8MtlPXtv4JD3N"
        "d0dP8109zXfT0yT/A1g5iDtan3Gdvl+1niHbfS3TOwcTSV4C4++6WRrqFEgtihKgqpLkh7npAab3aGEtRPrAfIXnw6AviyMQ4AJU"
        "0qaLPjHJ4K1u1FyyGmlKRGmcVhbem5cYLxXP1PBy7iRlFIbJsEn7mco5JKXlKC0UzdXuHmZBqE123x+Nd8oSfJ5yPklXUku5kc8P"
        "enMYj2KZ6l7zdTXorAUv6odSG06cxaGD08CgpntQ5Y/ze7hElWhND1T/Nds0CVXSYsQqOSZDazbJSrwQUMW60jywHgk5kLuRHrAz"
        "Z9gAd4bLWnTDuGHbVHSQDJdmlix7IExwvv3C8MwRKVRN9hE2sXxqmdFU7ezxVFHtI6YSoHSrinJJhygMpbzg9u9WcbvOoU/nW2E7"
        "uNkB5K+DsCX68xFbeaiqfE4ZIacOV8WUtkKpii7RbWUUY6itWjqUpt5RPIHMNlMZhFVS50tui0wT385coZXKgxy3uGUsf/i2uJMv"
        "6px9VBXRV9ooKnbYAJ6CKx2CBIVf4GHQbXiTzDU0QBxBzkzSws0xCDU8BUtDFaMYrLQ60JlUlOrHIXAgZ1biGCSxj4J5/UMSdhfe"
        "YuDTfZXCNfLAw7qE/GxutTNotjs94HRK4p5XUgNJ7fqP1vuh9JDktKpWq7614UDQN+wDGJYrjpZLIqd1g1PVNKT4GG9A/sBjzXbQ"
        "WwxLbiEE0RZTvh0nUbbrlmHhNZ1X5KkkLBOFJsMsSNHKKAxC0E8S44gp5mcVQcU+EHxNdIi9FIqjXu3kuhw1RVV/ckos0uv2PeMw"
        "7h2W6bXMsUt1Ue6IJPaAVvdAK2Att2iuv+mP9m62jau55mBtR/ytKStqG2STgU7iY6c3lSTZFsMzqxp8q1IV5Zbzq3IJelWPOacm"
        "JlW+dF0NDipeianwDlkWs4IHro/usOUx8wyd9hGgUmVgVQANTflPEiU2hrblIOpy/l18Oa8aE/x+CvEK1VbFkKJTp7yr11BBiIWI"
        "wl4rNNGCmCKdPEe4GICqV5xgRS9TlZTmNmsKk4onA+EorCpzcf5G2Bw4k2I44xaUkVRHIrOifKjcQ/6RnJxUnXHnMDcbHr+qasJs"
        "cU7+hypbNftqbuvUF9sm5ac4QWZFxW3yG7ojGTnuCN3jKgNu2V43g49vyhGXjVPCfQbLRjbBz7abuN8t/CsOBhxbmVcVULtmUu1T"
        "Sz/91Fh7YhZuec/xwKnOrjp1rBeqMxOkhiAnEzpb9MG2IJ+CiqS8h8aBWFcCIRJZQP8ASC+bghN89vTvFR3/Yj08b0e98yQMdPop"
        "h0SBTCpxMnBLSpFDtXBkju++XXxbO6YIK8Q+9TlIxkqy4l7xFKFGF5U06iG+FktG6AB3Ycm1wfGJUw1BEQHecLgJO1Ssb1MlycCU"
        "wMahhnUitjc/sXic2dPycrfCcKyc7HKoUpw0VbL0GUcnAD91j/x6d50cS7wUBbIOFdvKg95U4eTNI3Yxard2sh3eoIVYYGN16Umq"
        "RvASmDYnuKKQJqrYORodKN8acOsUCFRmzjBTSzo23jbs2GN8qOR+uI7I6WLNmZLT4i1ZRLO/PGi1JR1TmJorTiVTg3pXD7KrHOI8"
        "X4kGORch5VR9WJguK3cqqXhNPtxb2hNWQ2olAygHQYhZ7uFWV8rxxFLkzjiT5hXV1fGO4h6gXe/Zm45Yrobjt5MSap29k2Gk3rAO"
        "LLq4MuivjPLSktipNUB4BjjnIpAntRmaDMKrSFjJRSfxCZFy8olM5VsuigJjivBi7UMu85auepcqJexbRYitVMJSDicbsCEm17u0"
        "YQRhT5VOvawT3jlgjBctdl3cVBRM6SDgMUFi4gsnsS659eHzy45mkMuLP4tZIx1y4Nx0ELh9WuNzQodwdGEvAdZhvJyKmUmTlBF3"
        "8ZB3jx1TXApg0wZTzzqrg6ElbLNksW1jHiXAOESjSjEoXxWjuwIZxm/SIrGoo0BhOWdZLNdv6Rpisg+zaREo95QsoWpbVZUhKmlg"
        "1Dq8I5bDsKR8TKNpk/DMrem+mVZifK5rnDt7Uc4P+9OkR3JF31YFyuUyVkZS7ark7VVOhFSZiTQU1X6UDD5gOQ1ZySb7B49haC/J"
        "ts8lS1x296jYkIZXebF6IwGKSAEDLJiki3h7KnOhyraZ2zGtoB12u6jW4IA9/IBs6ND7GXU6tLIrFvWBaZdlKnMh1mWpVRg7DuL1"
        "j/TXc0GnKz6fUgR6baD8VMJVD1OClNVPZ//uo4/fO/v3iCnJloI9x02RAEr1Um4yGydPSgGwNw4QyDVz5pRbyoO07QykWdUJ0AUc"
        "/Sox5KZCNUstkVFU/q7fU5hY7LUYYZHrPnqUd3VWqTZwyygsGj0/8TUVgZqGM38DtTqc3RY3EeREoNJ9+AXEWXyZ4oGGnKoBZ12N"
        "4s5ip2dCpV2Pqw1F+mgGrRBOPMTiP8j6JzBYiFbZAh06Ko5wqElNJFmzLLPOBriKTiMvbJmzGZPcIeo/EJFCmTw9Ti2If8eNOFWV"
        "jeDAVlhLKZtIeJnCV5WBG8dcrsbkMK7WjrHr9OxU1V+GhaX2hH5yY+C5Fx2AVWJBqKTjR/OAtZGSvIHUvbYBnSghMU8qfLFzneeD"
        "CjBxUUP4Ya3GslBcHRVmTymGyQdJSEWKWKuAs0srMnjif4kuo3jklR7aQ8IWD61TzggOKKsKQWxlFIUHtcSplDOM2DSBGAUL2/cR"
        "dwQT9244tapkkAqXr8ZRtGWOWFR8w/H+03jNqd7DkZNPMvIFEnGeJ4Zo7Rbh4bGTGWRWFV2TVnRS/M1nSJWBy7NCOR6RP5JLrCmY"
        "AtAHs3cotqE0CX39qZyn9zIQssGIgUDMUXC1+rHO0XKpsxZ2L+MNQzCs56WlOZSSHU4kdjXsrlKcKNgjyrr+RLkAkr/hfcLj22LY"
        "3tJM2jdUk+4zptmqEkYmcVlam78c9Fo4v3X8wqwQzYr5UQAH4IsAD2V+udBq0G4tB2vnjEFgpmayEMIvpGZp2J4gzPlLgYzXcWPL"
        "1AfrXvKaSsEMbqvKEBtdvEta8xXKWptJlNhxDfOcAPf81CR4E9QwaM7PKKIPkorzs3G4Ue6iurah0r7Wy0nGE9e6iw6/YZEu0wls"
        "ckL4T4rsOVzArkkY7QgRGVsAp8s82Bawt001Dp1rq2PcVKIAa9MwKBKY2mwmn6x4sS3wzuViUlLtFsnDKBg7JSN1nHS2swKVDfHB"
        "u8rpdpvUMq51UIrGKOz9YqcIt8gBKFf7Imxq4AzRSg4deEXoABXvyJKBNB03qbEUNwY0jjNgmWzuWFYM043ohnJl4nI5XdA9rhKH"
        "w+SoB5SOZuI8Jb1nK/u807sZLYVOJpW8303SqwJ+4Bk5PD911TfiZPUpEyBxgHUTNWLCLsM3UCoplVIBeQaV5128jPBcFUplwvaI"
        "JS9vRK4aGw79tEjIlS92tInJzoVIoPZ4/46VjatUsPz825imuWkTnPLqTW2evWvFwpGxd6dH2ioZ/GuZGy3EZlePUceNPEwGkxZh"
        "THlpmMEc+/f2v2QkmuV9pEqFn05PWXgpSP6zrwQNqqHfLquUK/l5IoLG2rZRqAKwY41Tp/ZMChhxhD8BLKcnYl+qlA1KQJrz1h/E"
        "EbP547pO/wqIw60iqcc6mP8UbOOgNWQ2fYfddEah3X/NR2kjt5IcfDnC174EDJrSVrwstCrn3jwE4Fz4hqntl9It5ql38hVBqQLC"
        "Byj07cK/jONQSvwqn3vI1Wz9FdRwQI7/tzLgGIZaZQ5RtkvHlm+FHReoP1QVAa1a3LZUi6iMxVLHl8+efvuDs+UqVXZKwZ9OLSa2"
        "Uc3f0rr27zENds2ins9MKEEiCWGX4ghY6iSKK7JR42dbi2G5oZ1wnSQ7u/IPJ8UwfEBKm0HKrOPEJaN04kniVTJoEr+L2GMe7Z3o"
        "lWpMxgBW4xRIy97Dd1W6QxckSaUndgHEZgIlP6+PyLiS4iyyKnau+cLZMIkjD4MW+qY0MVKqm2PuVgVZuaFll+wGWGHOygzFD1KO"
        "sqXCg7Cck9yguViN5KcGRg1YUW8glrFleYj5i4MW5hlDFMVv+ypSmGT12dl0TscNT7zsW8Cz2Bk56W3qMLU1MB621WKCjq6jcqwR"
        "2my4BoJKcpjeLXHu4SwO25myAW7+ou29x2nd/a5E6yAoknsbV3rbYVunk0rfmQIGSZnadR4I9QQfVO5TLyI3YUCmMq9J1Kh1FqXC"
        "K0DHTVfFPe3mvJVB0p1MZhrimFE4ht+cN4klD9NWCVQikcdNHFnPx5cdO4XBQw3ZP1XN9ArHv7bTz1lGhT1p8FtpfwJ6JeNPwAl2"
        "VWExTgFhOMCctFq+U0RqO4WYK5pGVDJak4qmFHb88TNTd5PjrTCJrXLgwIxB4lLCBrWtnNQ/e08rLG5p+8IuwbVDI5gUpHN1j6xk"
        "JNbmLUKV9xWptHajkv1ZZDZVxYoDpJ9J7gf67CYjcuDOLsGHXjUCFpilgXIlo7t08tPqKnmGwIc2ZyVB8Fe5lLVPDmbMwbbqQzsr"
        "gy10YrqVr6iX2OV9oaO8cAlMc26kgPbpXmeZVLmc7UBdJVOQgdNBBn3MxaxyOYsgSWNbHLZx9cn4RyCzDcsbAlOpPYqE8TxEhS/D"
        "X2Z9pTUT4/QER5hJ1acPlGIOtqlg6BYRx1/keXRsmMQfcHTDqrfEPAq7T5Lf1hNTk1EyyxuGyInZ9XyMIV168egK12mFT+fLDUoD"
        "Z98arRxgDouZNBhXUWxRPAirx16TUtGQ00I9scsKorX6u6/qSrYxC/4iswVY8g7dqmoqX/4DtggS+dhUN0Z8wqicIRrHRHGJtbIN"
        "1qO6MqesKH84vPpMrcweu+fzG4oCDlpOHNMmqibGLWH7m2hBgY3jcFgdDIbPdDRYu4PZIPS78Pt7FmXIu48676QVtay7o1s3zmvD"
        "q4uXT76fx9wmRCdUxvLL7AfoA3fIEfExR72vYZ63GP7It+P87Sj8u8rP1rnFuvp2nL9hi7Yt7lCe8vf8JoBkE2BSGLFUtb0UNMIV"
        "WKI6VFxY8o4kNZBOyqoKoNRAZXj2LLbgl+wslrkYheiNQByVqGrT2taD876TnQMjtiw9LB01zMwb83DbJygOks4AHpTLFNqVbb4O"
        "v7bt5pi9o43N5dJKZgo7l+ngHFCvt+Ng0V/DiDH431od/sL/FuIwLMbeOPm1OpXEwLHxJZkiwMK6+WFd/9C285esQQN4fczDUVtI"
        "Btbx23pNIVMcHdE8Ai5A7XGv7jI6azoMEqBzjaaN22I/xcWs1+Ug6Gkwn/itNTkJ82Td1Q6vIhAeQxBs86dTmfNZyxzBOseTW09W"
        "y8ScWE/aSPOwgO7QiTHTIWZ606x39O22F2DfRHsZ9o2sePWK7J618YeBSbPBLbqxGNO2VoMpwz9jCEq4y6119dM6/rSOP7UPhOi1"
        "QwHy+mHhdzm6GVLQNmCaVmsN/1kfDbJ6dtVqNa7kzpFREnVn5goYqmi2jKBgZHvWgK+w7Ic73Z9G0bKebic2GQJtIJcZxiLTZDwO"
        "LOqY0oqkst5q9If5LRRiFI3tlhUf28STNniY0Edz3bMwLz6bdcA0ri7ByeO/R3ElnrMtsU0qTJEgi4Tq+AbhgXm+rFIhBLz3mKj/"
        "YweJ7z02B5giAHwSSzbMW9ZStyR9inzHaAu1yQaHiFj1r5OfNiyiITXsyE+oYs9vU/lyiq+3SXmMLMyV7746X3hevludtCysfw47"
        "ZXNHWtVlO97ZUefGX4o9m2z6tptP3fSqq5bodFiQG8knuSKC4cfjSuqaWin/42KOX+PPvwyIl5cUBXhZRkdCmBVGEhMoK3UpkTx0"
        "DZgRyZW3ZJMj+BmAcwkuRAoJz2aQsPFc2DDEi/tY1US27f7QVkTWTuf9f5avENeEbAjEFyLCscBqSTx5d+WxkwQ0P4ekb4s5ucKu"
        "WAs8mcU3LFNnKllbcuEBdIPmf8IGXL0M3BOrFQWP0Kaidh9361SOkEsynC5n/WAUispXk28X+Illwyo/P6Kj58Qg8+7cxQ85u7Kf"
        "qrhU5TVIbZkexbTOMnjjcq7GmNoPLhX+s4r/tK9JNqsPV5bnw7jaSc51ep1BSNZMfdBorLGC8SyiaKRb++Lra17SuXUUVJQsOs50"
        "CAOuZW9hPkPvv5Ela21YwT/rQ+/7X/4axWi+bVyBhS/aEAVCbLQ0pH9J21DnkPx6Q1xzTNUeHRt90IB+FhNWPH2CT8mY9JpfWo5a"
        "oUpJMnyxg4lg1C36vX34krgKxXJHoN3bFjXmHVI8PTMmggcU7EoKL8mEh7TrLml3uFbAc66lXfUSlRqILA1kT/k6y3bgFjYpMVDF"
        "8yMAgWhdObSSjuNXTpSbkdOCTm9ALE8TYAXuCbxILwN2XkUPFxAzOAcN5sPJHr/LjkaM3tcAUybMhUaM3Nf5ySrh+1X+0qYv6PCS"
        "UC9uCpwYc3HUKvh/1enpcsk0sZIA4RRBNkj9gEO21fxRZiFkmO1gnVKltt33cQWr9FsTce4aM9Tq9WQQR0uhmiQDt05ehMCoMh1h"
        "n91OLyQdKKYgmdVv62HqPNU67ssY4m6c7ITF4beTvFQyjPnpVF73atUZxcERhGDytC1OmH2XSksDaDIMqgILtmbTdjTHwo5omuEU"
        "gHn5iNwgxqtt3Lz1a+gCePUqqp6uVbyravvosxyF/Zy+XyvbO97GPW4nTL7a6/YXhBI7BymHv50owCqeQhXXsxjguhw/w/L1mVoN"
        "MAJ+G9qJla5bWRpXKa/WchgkK3FIWZRo9LLoiODcAITobKnTo96MNU+Sl3Gt8D9qPOWdRGA8RcBISTunUCiTJlMHXIA3yiUXSCsw"
        "BIy+ijMozxYdmDw1kweAh9Gm8W34i/O2mPB/Ra+k/S/GCRvtEMMq2X0YrzQ8KwLUED8rQMjBM5UUyqp6g2gubqILGfDzpKscHlKz"
        "SSiLd/b86Q/ffv/sx5f+DjFSbdZkGKVUgVxDj2N9Hgp1vUd2QzYs7Jh5b1dsTlmKoVhT2duWbfn3zJsWU7RLWZlRo99veBtBr9mG"
        "C2JqdEvF+F2VQxEvGwXw6Pn4RBQY4z8g3l9FMDdX4gQdPcTggYQet7Crc+ObJR9+E60yXnEvjE+TpNuvYL+5xF3x8Pa9X4CjW1D3"
        "HvEw3u+6/IXvdflex3tuvAW1GgQVi2OeSPELSCtIdkdVIi4PeBir6To3JXBdp6Zt3bQsVF+z0rz/DWaquX8flVYLa2Uehdhn7o1/"
        "WOcf2uiIzhvewCkhlwHDAW7vrSbhWBwmwGcSfu+Fyar+Ppx1a/Pwbv3X3adttldYfES6+AzieQVbmQvIEfR/6SWkwPJLYXxpzS9n"
        "NPSsCsgJMhULFCdWsC8c222dLlwIDQaDoNnWdfyaNys89woGZGEWDPxHZiTpxzFxVcwpaB3Zs0/K7tBRraOeXu2FVqynOGQE1TIC"
        "ZPY5AM4p6EO0hAwJQjii7sUFrck3+Op18lBUGwi8u2SgupkT6tCPOlicNFXANJ1vfOBjrluUFhbDgZPPvp+KvdZ5JLPX/uKCdhaQ"
        "vWuSOpVhnO39FX2zmlX+xMrnhvcKUuJhmvtmA4NYF7AzVAOqrvo4ZTYX82OV70QZsmFHEqxFRlugYiDDquzJhZYOFhm9edj5AZtX"
        "vGP0DPeDHIxhQkhYq4wh7G1c5Gz21laeUq1OnfJ82QjVCjejRPNCVNKMoyRpBx0sK+hEhuhcguRfD5Oo8mGgQs+2B9BPfB4o89lf"
        "102Kd/lBqevDaoLWsPfC9XL62KgdTg8G0opbHp+6A4RJ31TP5nu6L7ff7KT7er59d6rW7MxB9IAeYWAG/D3c0a/0SxXPMgxrjDDq"
        "3dV2GHbzASbvisUuwAB8xiF2+Ha4EKx0dVuct61VDjEiaBD8vXfcU5noxup8AYfokd8PkqSjb4WKiWILMuFzjplmtxmVB0fna3mW"
        "CXbkks62H2LYnWsGXdfujwtkHw1Y5lsoX3R6i2e6mAP2slTas8hsTEaSWBjhU0YPQ4q5WBtRPww+TCvYtZVeeUCyBkIKsbtOkJIZ"
        "4pSXNq/j5QECVFJqPZ45VYHH46xiQCSItYlfioALznED3yAMdMLaCysXYLSms5O9Fa3BrEZsCXQgqKEbLkhZ2Zg/j2FP9BEkjOuz"
        "VtNB1Fct8SM3hE/UTjpdFbFRNpNfF5szSc30cdbJEYxNUmmARTQg/3pLbNYjVKx+qa2rDqDtrugTHXfSaFunXqZeizoGTnCCwBgd"
        "2i4TJrs4n4TxTbh1Ag/lasRPfGvj0UMISTpP4/1o8aNsTTWTuy1WgZS2RksZBgk/MutHRkBiBTGtNCplCZaXiCI7dr9UtVmld6t4"
        "jkMIKeoAVAE6OgvrTvoZK6Hjwd4txn8lHRBh1m+pMGU7MhGZHIZzCA8VOLOpWk3nwvL2vkXtEycGVvl5VHkGW2XA1Zo4iIwkEzjY"
        "FKuWoKCZYrdQ1Z66co4KPKzCXYXVIJ+0RGelnvw9PgE8YpLbKrjUh1/RmfxU51VMroAgmFMAd75L+f9Klfz8f+KCS/iWxTa07rii"
        "4uMRXjy+5BHjtALf/8cfVYoFg6ipCKW2ebGjsXNk+NqLHcqRn+Wp4V1dFO/FTpnxu3A2lF+H8Rd/xmL0/eZNedS8iQBJNeUuK305"
        "16Lt/20nRI3HhpdQTtqIE9RGnKG21Qfer44n0L8cLHCeV4SbRHvgSLiILpVueRKTN1zDozRdn+FStwGsnpEpbZs0oGIks8iEnb3R"
        "iKXK0d6gc05fmJstUXlni5L2u6+mpKm2E6K3UTa6amKq9t1XmCYWO3hzBr68idnER9nvKuyav22FmaScreBreYTtwhyGWDFOif2b"
        "vyFSUhbok6z+Fuuq2MImtBVswnIwmjKWVsFqPBjta7XdabXCnl0RDKBDV+u2EtoStVLMFNEHnVdTQUO+Zx6+qtxT8bOUNDQqCCsj"
        "VNDvd9etgnz2HB36TW7bqYFwFrlLU7iVimbwCOayy6anJuUs8PDBrkKFtSmQdbS4o01iGa44oZ3NdlG783Zcp5o6/swUGMPdmmRq"
        "xWfCD9DDNgoqpiE2m7UbYRO7SAQyDPhzLsNQAKZ8CW1bL1dI5O/NthsfZGEEu7rkpk6+oaM6uGz6lk61llJq4EVk9JRjLzTTtY2t"
        "TbwVOFPa63G2uyJSQ1AmvT4t43UvKfOliSj/M1kLaF3qF4IqgxqNcQThYZineOVicbmWiqZS1XYwf/7cchQNMEHn36wE3c4AJ1Bq"
        "w1mZ4o7QErkCyravfLNhp4ndNTNRK6mYmTuGvBRT11ckM8fSY4FkfUqAUJem7OTx6JqvcG5Tih/oo+5G+AGfqL1vk3va3ypu6Jh8"
        "jsiBij8nXCHE5gZyXli3XtCZSa3/pDCoZhdihc8M5rUYDDPAONw+6RWvOu4G3ppBMH+h1wrX2LmgnytPZviMjRTRZWkUt/ZiXg5k"
        "Gz1y2gZqe4Yw4AHtVeAhvlCQ9Tg7m+yACOEtoAjLmF4mu8KlcD2roRqJvjlbh/IaL51FYZ0yXuSIz7nzsfNF2B0lzaAfHqonlQLW"
        "6UptxY9/7FGvVcpGlVzpDNp+6XQcR6ulstJlF0n6QicoU4hSYqCEj853dbvJVfKDW79GKIU6fx+kxIZ3dazFSnR6dplD/6/az37S"
        "b5CGfaylnrwN+8/PWte84VWa/DUezByv1uVo+OcZSErZvF24WjoKx1o6gf+Mla5VJTdwwpuu98KMoXUcegzreMYwMfkY6jrqKgbF"
        "cNnaL56NIN9IfPEDt9qlU8ieHDL+Pc8NXWUuwx/uURVSYOZIs8Vo1EmU9sCrz2Q81YG73tEV3sk3g8v8MDkiLywZS1cI2ttUATWD"
        "sM/FeUJV29JoPuCkEhJOME4dOO4EziBB/I0OQ4B8W/C31TaabGjGBPgsme1O0AtIJfAlpEf4IlJ6fLmj3JwoeFD7Faa8+Pzvvpqs"
        "wI7MUNoPYWUpgoqJqQnF5lg8lnQyoVkeubZ904CeJtXWaPczScnHTZ9KUycjargWsPc54YxV70ewdIKTGnv0wve2+U6+Xvw7uXm1"
        "rYfHsQQIZtZrd4D6+qveSXz6ujchrsHYWr69QqP6ZddHuecUysITsDzOiLNGH6qeU0Gs1XZatblVWtHu27CAVUh+9rP8Kk69VRyg"
        "bKkWmxaz1yPeqmmzej1i9Zqa0eutzpoG+LOrRG4O1vIKRKkJD9YOwY1wO8OLJLFTZVZpf2Qpovgk8G3OekwkCXJr7FmHM27LVDtH"
        "j6aMaBteqnvlu2bCYj2SLCVO1yTBl7wuyHCmDU1scQMQieKlsstgkmHqdoEbmwRjSf5iug/SlRu+KC6ploxPsbI4nGUOFm/Op+gK"
        "xAWUszW6yg0pW4aOeO9c+smYjMdFXTiUBkvu/YI6fEY2wU0qu7ONzSu0T5vZANycaFvWFlOCHLuYwIiAW1JuuKU5GRlS0U8smYHD"
        "6HyRntStJERarpLigbZEaR1WGTpZ48YxT8oDa6EzkATLVD0UcXkjk9sSZq7Lj2cDSrlqoVAR2ynL889dPv3BWewfwaxsFwrN1Ikj"
        "4LAKHyn7v0wKj/eISVxfn2m8qbIAf//Zr6dqgGmnpgCnWXVNKT5+7tIFTuLLkEPF4/Z/pVwHdQTfQQWyG1T5GlkNArNvMJyfDoBj"
        "ue855Rsrlu/0LqeNIKdtdP+2EgDoMXmZd6mu3Y6qWpNOx4rjn8HIKJN/kSm5yn9swuI914uaie6XTjZFiq4yXtpUC+BTVoJhqLrK"
        "GyCG8zKnV/z/TC5oO43IgZvn+SilVVQykoe0dTtmwpZjXzknAhQmLps/ayellcyVElmIS9HFyWm6CwDtow4sVeWyoC66ZEj/Fft0"
        "4S19jLd4/3aFBkB7m8pxsquCHCVZuc5ozlUJsQMf38FEjZICk2L06NyfcNSfOnzNj1GiWOS8HtK/3zAW3PVUnC6mLkgtjor+qlPl"
        "6+aAPSMIBc8KR2j4Ug/U/tnfabmUVVIthPghzX1Z5eGBwJgh3L6QcgrVDDtdYA4xlM+E8OFD/yZWlppBt5H6zKyuquDoO1mhq4Hv"
        "AeM8DlreUhkQMCW4qqAmB6FTLzN6+6LhRnQmFI87NJUaUi4bNIpvjzvx3xOlbalXVT1hjIfD2IWimAF0qbdzW6Bj4Lf2neCLjxeM"
        "0SgwQsFigvGYh8NChNphSgklBcrcSU4hhQdDjDfN/sWf+1H/xY5EXWhVrON4m6N0LrjYGR9zEOVjViXqMEXNatBO5PEGlWwkrDIN"
        "0MYrGqri1ekIfBAvfp+XMEnfK0qlbsphW4cgijS5a7vKeIALLTtqMBIzKOYVvQ4w0pXsV/S4hR4v0cpAm+nKXNM6p4Wy3iVG+Ucg"
        "Bgwp/rW41Cv6mcWnnlestqL4RSVMJVkpswLUy8sXMx2OUFsaE7fo02GyG+kCfKwsbDdYiWa586ALOFtPbGdwFWSSSFQLinIcy4IC"
        "HRtuUaxjY22FwylVICX+xTZXKiTpYIFBNCD2U6lEeGSUn+HClFzBxdF2XkEN5yqeI/xV/HdrNa/ssSQRZNVneZbHL2rVllbcH+lO"
        "r6DPx2qZ6qXN8mqoYi8KrvTMqipl+C9FziUUnYplfHDmJ8zo+oBn+2uYcuEum0x2lZclAzzcmEdEs57h5aikmTkij4xRb6mX7iMa"
        "pNtxL123Ei//3u+o6Xdf4Y00d03XcDBX7hs7nOM5jft5jt/bA6WUfmxSfGJIF8rUtCrJ5nPXYmxoa4hLIaX2Z7At90lI1o4ITlwR"
        "wArTJJBSUSadd4KLzptfHVHSh06O8/WEF47jncSIF7qfdOMJgX88d+b0+2c/nvx4oqwBkdW0eNzzctysh8XDnm+rJ3Bx5vnazMul"
        "sdRJNvyiCtKuE7JKRT1PegRjV0xVbLKg8EMA5vOzeMGOnqAXxuBH1snzDUMDBwu6EoclPZBKhPsf967M4sWkHlC3jzYK7qFtWUTw"
        "f4h+8jT59k951YdXDydBG+Wg0QNlNPoFGiE9jBHAW1WSkVvkRkUuXohuWoxpEMs4L6vozi2i41tF7K7JKGfFsojyzU8DrVA1dRe1"
        "HzRmmNqVEj5aVNhlDqVimCJXcHPqex2xK0EguPaiQTiHX07RDlyK+it9HzdEjgGgma2bjkNBTnVVxUI1vOvAToy/tpEMr9uo3mQ7"
        "oUtwSn/kwCH+uG4+SrAYfZZ4MWRbSkPuWuFx7g0WotlOuBM4ljxi5haNePCh7ARA06tq2jzVQ67RKE3saglSnddTHmIk/d8T7UEq"
        "/cifpK12TLfStlHKNETBIgP7dm0KOeMKygwVO9+8qzugUMInxG8q6ZuE0MfK8Mcif7ZSDA/+qUo2ImqOLdZ8qGqCBTGHX7B8olKd"
        "ueVTTGYfzk2STjGErtUjtSrbzgowBue21IbXvZO4W5zPDJfwb5I07wFlJdpi3dYuqUVMTIMvIWXPudwqEElhD52aVRZXWdYZL91t"
        "Rp2HdwW4rjAuOCCdN4Vq9SLFX+bE9G62euVLo92WKLuuuJvoTFqmLoHKBfLI5JPF4xEQbTiVS70c+FKz4tLNKmEar8QvVcflefVG"
        "Qgwk5hZvoPdta6UbUvJ5rk/Qa15oORUIes1sBQLVV9STfMW4CxucxH8o5jR5kQI18Ydqp4XJ4PEj5iKWXyUfvGpAJjaUIY3O7/I7"
        "b532Vr/7qm0OpoqOHG+tA7mw4teNBADb9klRAbNNT6pIcNUMBRBbnm/2h3C2vqUbUre9Avx1J0zwFIccOgBA9idpxNOV1Joc6mKH"
        "vxKMvtixY84fK+jCiU014P+YbzKT47XOem4eounpaQQKqRqAvTE++obvkmh+6SJJnZltSmVE3myUkwirZdnynlXru4+eHIkSsD+p"
        "mH0mLj2Zmppi3v8GfALev9kOMa+x7RiiKjIgHM0eqpKDAoVswQZGYEr0w5WrLX5Iel5Ciw17O0QXMHL1VgEn4bjN0SPfiEbYd2IA"
        "RjU7+s2tGoHz1Jukdk1tFjz8oNNreH/z8Qf/f3vv3hzXdeWH/s9PcdilpE6bzSZI0a+GKFyKBCOOKZKXoMI4DK7Q6D4gWmh0N083"
        "ALIwfUukxpZT8oxKrqk45WTs68xk5g9XKhBNWCAJglWaL0B+BX+Su557r73P6QZIKbk3VfGMTfR57LMfa6+9nr91+SrPWi25Ay2C"
        "NoXn9rDeGb6HFbVhRFgbgEZGKCvqp7/NTS6aOhBkWPk98tpSpsXE0nClYj/x4ViOJKbZv0UWeWo4VhHuMiCbLfriAtUrJ+DxNyOB"
        "8uWfMu3EdRteSZsJlDRksVxJw8/af/ClF4ts08C+CuAksuUqxbAdOLhwD5e8PjTZd/T8+TzvbHL5v8kHwXbA8mFXR9NXH61mGLQ7"
        "m6grWIoic0zlXRApfncGVxGmJ2vmrdVTedbOhp07vZNnzs7Aj0E/Hw1PzZw+ydHf623gYnedKW3HoRvsYm60ME32EKCEYMEzAnBo"
        "DyRpwTOwf+mF89cXcAU+GjTvd/vNdtVWZJZz00czmmMV3RgWaHAfOzqZNddcFCVJXbyt6rjxFNjWWu/3g5WlqMSa80kEY3a1dcWZ"
        "i0KO2I9TGuoBY9Ggg9f5tuVcIeDZx1p6d9qonxJI8WNuhg6j6qyeWFypNypbfVqyk53Y6GU4Pem56ANb1B8ynVrrpV20ulAqTRpQ"
        "3tszfL66k0sLQD4vqfAYGNvFnGrzK+AA/LvA+fENpYWid8LMgLXm4r56xFxXHOM2yhcTY8rOpr+AEzi9W6P7ltGgGYxqR6CwL7Uh"
        "3qewauxsLVmhnLZedqmXajU5YwFD3YSMYPDRe97BTr/vR7/Z4X7L/WaH/Ptq9hrccyhgoV2qs465NqStghxEyupFEHVirTnRg4Gi"
        "Mm9Cl1N4UwoTrRiLYH2wYVqBZ9jXLE8M7okJH84UfT9xh04r7w/olPdN35I5NZaKbd9Ssds8VzWZI/l3S/5drbqKQMZ9baWLe/Xl"
        "jZWVLI9fpFOUYASBnVwXbqLsm0Urth6hEM/OAx9RUe6Bfbnv65C98IwUqBVYqdP7eGZOtrA8A/UAc+tubPQuYO5Mp4W2seI+4bpa"
        "6sdosA3+222LSUQv/UjvllL9lqf6VUP102mOwBsmb42Ahr8DoiynBG3H0YPIUi67qzjtDRWc90jrLFPYAwaWfvMHHheqevyS8mIN"
        "q32AKqrmiP1cnHTwHpFDfbjRUy1R5gFhoHEaklM0dddWyEdPkQfYlS/8QUepMiBXokkRH62/4/v2bvWYJsb2sgtNEKED3UrK5joH"
        "C6YljxrhGf6E8/VXGs7tQdT9kE8Jnx8/9jSFH5vvjfL7WI7MpxC4PtRXm0OuVKaGQ0o5CweeSpUYUtT8qyq5gVJJnZK3eI7Skchj"
        "nhD8m3foTVp1PyeXMH6OuglyU9Dv+oocXr8NRh05GElh5CiRk4ok40PTklaSIrRZtTh3VGrD0hAIsv4cdIUXws3KgyHvTYs5Os2P"
        "2a9mq3XaBnu3mIfHO7c19ag4dE+2Jm9Hh3SN3bncg+eGVHNv9pjpbT9fZx2P+gy/mDEYxIM2VTnjfty8dnX+o+vnb5z/YCE8+brN"
        "ZbLuSrQsbMXmKJvvZvgrrRD6BubiDAfN3pTn8DY+1ukNpjzVwaHgY9M+uawxXvDtupatb/NffIPrwdeR5d6BteoNjJ0kb/ao1N46"
        "KnZtdDKQvkd/N9FOPUKlpF3Hf13VKGii3u9R71x8H+pXuGzbye02Rac2khP4HLnR3Js4blzjDFQa6kgFEZ6WzQjkZrsuQCb4hge5"
        "X9f7cFeu+jWXD5NXgxpfrsGajhUNnXbYf/ORFRSy8sRp2eYkpFNvR+pCUT15z3SVDymXLaJ+l1eRJ3sHnKB/K1VQ9xnfnpvB0I4y"
        "Y/0Tsa2I0Y8T1+RkpqAwd/5aG4m3vnv2r72Oq3f40B+J0KG+FKbE6IY431zJWOCStbLxOV/bGPPf9c9Gggn2K+QAoT+kimO9v5nl"
        "3SbGTlOV0YbcpfVEfjJBnA9EEqkeIlW8GM/bn39qy33Taacv/pHA5q2/hAhHnPPPWWIKIgL9XNGIbtKAKFZ0rdPjOTs+YSbMEXO5"
        "ndqHLqOJAN5HvAG5Dr8ukzWnkUgLabW+fGfKSsiL+JGbOs08z/9AUuQ+px0WJl3JUKLKSim+WG0Pm/qP4T5AiTGQZhgjT6n0sI/4"
        "pS2N7SAGVLDYCMGmmuGCvznj2yWQHe+03fmFh1wxkXxEgmhwapvmrjbXs0LOzBKO5q1t7EO0IJ4LVRjBKqCGHjQ2Tr75OnHXYaH5"
        "6hJ7m+Sr5ynhww0i+pB58FrP2zRxFMC8Y7CftVrINAn2Rw4OGA5aiFPPaUmc8twdmry9tjhLV9qdIdYowe8cpw8ly/G8vLWNj49h"
        "ePWNXmcEY7IJa6t4IrW9kGZOYvTOjrI8TUWGUoaPbu52vZ2t2DVZ2FgvLAn1iFYAqcsGLh7gSsi3692sd4cQD/TCOoiw8lFcLT6b"
        "YJde6W8hdAlWPhknOCzukBlatf5xvwO6CJx0VQc0OYmzedwf4tYcMRWUXMJYwU4bIYXEOFOIR8O2fMRZXPSdWH7EqkKRj0cM9D30"
        "4jT88JkhTq1CGihUMglLqcCmIbG/oNXgmVq0L5WE1amR7E+RrbPg+TL2TvXHqmM56D5d1UOmykSG/SUVxdTPtoGe4SxOmXxWoUP0"
        "JrTEfQqqDdrhHsaRzQwIsDLCHlzq8Zy97n/IADj1TDw2DpAUiE32p/PJiazQqE9beWeUhfpTjf3ZoXYD2hNc64sQ+Hr6FWlXnre7"
        "BoRMb3fai66/MIrjhgEWaobiizdXN9aXh6Lm8Y8yeAWWWLgcMgo3tl3y5290uu2FNQQfqVJpa0frUuZ+j9b3b8g7HKEsSIjF1+QN"
        "JnttGdYCmt+CPs5Qmp/n+4VEv8NXE0Ww6JQ44lmHaztklCJ/UOG5NGTeuMY6wFTpZQ0dobHOdQ/PGWI2IV3cI7JoTCQ1uD+qTqMa"
        "rv1SlO0R8TU+VlW8kVAuI2YIRGzxfKZq2/AZSwgxceKwgN27daNjGJaNbpcoTn1QwcpObEkfxesU21yy+NqInNgreX99Xk7tkmPU"
        "HGd8YtX4+FwkWO1AREKEBsLoCbGJNzo84QMiIamSGL/aG/Xv3OmakUZAK7aRWlL8rCvKPYMqLja+POrd2OiVjD/NN3qgkN5BEZqq"
        "jqN5GHM7CfTMMb+NQRtU5/c2RvCloQcncs0a4WWQ95exQUx5T7udHiGKp4JVhEVqcVpd1jS0cB1eyCa3gU3M1ZvdzmY2G301lFH8"
        "SCovf09E+4ImgX5QFFYlboAgka7yMWxep9cGeWe9md/Xd4DFHfJR0thowNiD3zk3tfqE4pSPHYnkFr9elA3yzTNX9zGaO2le/dlY"
        "4RKDfoK6zM/CL7gZwFZpTghcRQ5iKpYZl1Inecsffkwb2268CosRyy1OLOCfEd34UtJ/x/1mweSFHQwZc1V9LBfHGiUKelgqNZTP"
        "hKAZ/8gNQMEv4j5aKUjknCuMzsEOEfEKXPGIHYKGM6mzYZ0+tYKolDRr5bkoIei5AzCL6ndGE2YQbqjo4RWBAdZMdq7D8XKfA6We"
        "ihGjUCeOaoLa7zymqEOO2993eRVfS8bqM5Enn0aZZVx1FYHYDsKw+7x1U8vOMk3PIWekUnxUvBFm//bM4hxrCVx22UnwFjN9qIrG"
        "u8nZH0kYYn0IfC1D4+jZH1bHf/7kHzHccEinSFhj1hU+UybW4guT4dWWbN1VrqPrZxkUGDgFoQMe7YujHt1viXx8+Stbjrdm4D1i"
        "C1OIFWTU+Vef1yumTEHoYSoaDNLQFMBRDtE+57iGyJNwVNNcDQ/8FyLKPy0+QAlaexFee5k3LNqusErXNkagL4clDVq5ZC5ERjNy"
        "1JF0zbWiBQcJCSZGvuODlXHvaslxeE8BvqI9yqmkKv2Q/FkLZNFHke7g9rMA1HkTCXzEnzv/tt9fDwwo/i7JStfzbNPehzHJbUx0"
        "Xx+M7gdv45DxkDRDZoqO7TSmHWRo0W1/F7q4kLfCV7lpnibxoMZ1qX1VYGYcfyRKfySFIALAr9LyY/zl8/ChUBDg64LQYS0kfrxh"
        "MUN3WJdalvT8XJIsPlVUcUuzfls0Jcl1I/MuheeyNBdQUAmPWBJUxsRVaIVNVfGicN5CCvXnD9LmBOAoBQWcVYiOABuP1b75dgek"
        "xoURHG2p9fQMuht5k86GXg0EZ9AIVrItdF307kfaUBPdkMm/IBj3Zff3jOHDTak2gXodaXqnEXoLHaINuPfuOUYWaCIMwVmSApex"
        "QNQZyrYA3n36LMa6wefhcfw+M2uJa5vOVhoRyBuxmfg5f8pa0IWdRAqNvMCEFQ7BwajAA0el8JdG5Piy6Fp5VA55DFkq9ms/SDQN"
        "uVq4ymaeLaAm3rQhKU2KSLmNgW4Nw++QEBuhOXRMtgLRWRaufXjjwrw3+3EU2nE4N4EcEGDrsEf1SYJKQfjNPCNEtQurMAggsDRW"
        "R4eojja73dDnN9X9RgIXufw2pj03XG9SBRdqdhm1oPMjUNDgdeDjeb+LTrhK3mx3+pMeauad5knRCeHhBcKiTId10ej5RKm6lw12"
        "UfQMUOsM4dHqo+hmxaxlMhzgwz6zSGcQs2kt52JrHww5Yk0VIrivMaCtEuTtcGMF64PWqy62dNzxpUog3O3YIsBGsNKAIHpBZNcd"
        "KsSzS7rCn3/9RSzTVmbN160SZb4dtDtobgwZ1Lnfk5fHdnjihvHBBn0sjaK+GYZzGfQHt1azHC1wZRPYrzMyzxZ8b4sErshU/erz"
        "konltBm1tfBa18ldX7ZGpVNRmAQao/1SsSWWWMkMxKIsWsGZNafhDSButapUzN8vd4JfwBIrVfZxIF2Kr3dIJxZtMEfdRQMIgpAt"
        "0AQQnemTsOmlGV8X2zKpI+FdqUX4IYlKz4gpu2THoiRAQVocdowClufTuxP4dJA5th0AQ50OEKD0FyNJnTxtAKNOng6AoRjZ3Jr3"
        "ygGt1GRIQEbAT4O5gVM7v6/4bue7XWV3jV5/lDaUHVQr1UW2KS3TdFmGEnyDnFTD2+JPAN50bUW8x1UsXwj/xTtMMFU4pv2vRQFM"
        "9mvsHXATupsu3cZunOy0z1XQCzeuLC5V5zzypa9MHiG0Fgo9HtGzWYfz3vsMohACClSPDfO7swWUjQBfQoFInZylsA0O2ir2Jnwv"
        "kVDWHeqwpuY9o/C8T0VLst8LxL1CpGwBakXtPE8ZYUAdMlPVoGjVjMjQXyu6LZ19yJ/pwz7W/9YTXZ6Hf1BJ0vPJkXx/zdK8qlkJ"
        "n2klFkh4osKRXxO9CFo0YWWUzM1xTJv2EP9hQ/cCNm1ScqWZ0Ahe1d9ZRMbj2M/BHKfgHC8LVsE86EO85dOHxiIdDuXDTmpSVF6f"
        "NMuq5/m3JhPu7MQQjQlprJR1xMXGFavXYuVEXXcjEusigZ7gpkx1IBhA/wUaHOF/JZKVkGAOXBTklyUjqhWgKXgtyBFJNhEu9EnJ"
        "LI4y0ASMak3KXvSVCdEg1YRi4S7iLWe0CzNmHVJyn8wMTI1VPbOpUTXvMYkN7/dadNiJgXAly9pXoDtpZT1rd5qV6CJw+c7Kfb5q"
        "rRmzJW7LY8YkaqGbCjplGP/BEfqfcmrEI9FFqwErDXOIHwTQHDzL8bIirxW7InyLMyii8EaeMa064l3dYi4Nyoj0B0NVuuv4w0S2"
        "GyiHxCcwJyVMQvxW2zJEj2ohO72MxqOwo5LY4FmXRUHmTN77u4H65upImYzYXSn/Zvpcl2FGAxTXOIfnEeb8VLNwmcHAUV8JGr7B"
        "65n1TCcA6jY5ggT+TcXuEk5MxngHUWQZDOqxYJALAlKYEYV4NMX8D/+xEiovMaqXbw+qy8k2+WqZaX3Czgi4o2EXynAUiCy2bTLf"
        "Y6LC3WIsu7YGMVrBEUrjkd8gSaAbvfq0bFsIIzEn9VbTbQEXrDuRyn08780cAZtSeNvIgQNCGscW5+Y8/U3eB5LE51OhIvqOdsBB"
        "sGtq08ifwFD7g6rZ27wD3DZnNBzoPlFGL8hqLohSNNsmTSu0LhqrS4HIOcqFIkceOVDSg4YGjtCyldLrt2DgJaRdOB5Cp1jBwJw6"
        "SuP07Sqv3x7z6klur/AAFRA1jmdHkLCHSjzqrRKvjzNl+/QX6zvca5RbspFtxAtFoKfsYPTn/aym3YWORl43gm2Brrksjin4CkEy"
        "NMo6j8kG+IKk8C8ke+Li5YXrV87/dIE17k5LTqJqI7l85fKPz/7oByruCTgDZdVwNjCK9TbBh5IWizk+tWTh5g9/+KMfU0MoJOP/"
        "tFbto8g5/tZ3Drv7wAeg8VFKqLCac1w+4DTyCotMJRB9GJt8zGQ8E8SClxMFNIu9KSGPe/UzTVTx88C0ssO0oh4+STziu1It0dzh"
        "OvGGHFneePlckwjDNXA2hePHsTpxtEIMJ2A4/DVTXKGJOyjxlQ/sOeBEjODdqs2g5W1mS4TF39FzM+g35lYEfZRQFMKWb24hykGq"
        "j84Vs8EoWMJfxYiJZAyHZa/Z7RI6felYqXvm1GN5VCVTsZ/BX3HPuIyB0Oikk/I3FhoxdtJo0PqXtJlTYQfnL/wE8Q0QNMABUYWx"
        "BVE+7K6CIxJjqQWQIs+sR+iREz6FwWDS62OtkR7jGOCB5JL4fA7dHqI+iQPa5LEeqD9agEDrnrfYLZ6kwhWqNlBJXHg0ZG9wolOI"
        "hSDCa/gF7RMcmHIWETNMlm4hV/jlE+56SbLu4VNC8KM7LNI7UeRRQnnV+b2PODdumLAaiBrTaRMyDxRxq9Nr97d8bE+BhOaSM0mj"
        "CGeGCFlnOOFyDj70nnznL/8SgZurbuNe6rSlsg1rhbT9LrcjQM6Swxu5yiOybj9npIF9gsJAvNyI8xCiDUJpitz1SUm4qguK2BME"
        "RWJiUsBZsvmPaajwlONm2tFA8DHegqNE1DApIsX8zaQ04dsr757UDkFuCUJykZr2HE3yK7xD98hDRfA2XNX0TxJo5NPm5ezXVDWt"
        "N/qUJhHnOT1j5pY3CeXXlu95swoehl4MdaWMgLt/OOVbuIFgj04EprW5vAS7hVoKnN13g3irAgS2ePUcI5mGMyD5QraeEU3QXQQu"
        "Pj2TcDJTtP3d+/WEgSxLQKLLUb6MhBbXsX2SpGtZNqAgOJA97grrw5e4jvMLKaQsFizHg9geRNA1PJk4+YhJRQBOaWvUrbM4y0gS"
        "iBnBCSLlB3Jw9uGxfPeDJvrJ7jpEtxNvpZW7FgQS4SlGF0bim0ZOAg2MFrIe8pKTp7Mf6+Vmq8WK0flWC10+oxuEpTTIckxfw6Ie"
        "9V5/y9reoVM3i6myypVOvoukRFWCBUlBgpJ2yiopoDDG+TPZmax6zGPmv+YpbUH8KBiQIxeNvy4boVN+Y5hWJDkNRV5Ykq+9a2QK"
        "SDR6fbaaeU99nfKllKWVPIOZ6VH1RbKR8VUCSEkRgRxLffR7o05vI1Njl4XCh7nu9NtUOHxmJqpmiAsLrEaXNsDz79GhU7pSUqC0"
        "j/CEtKLvcut+QpjqzCM1JAU6jW4GgwRirRpKQ9q9K0qOcxlZHt6QfRIkdgis7B7bQoqbZzfeNgdo68T97/Ri/knA8lrVNaTdWaVd"
        "GJP4Oo85S+pvYnBOYi/7UpCDoS8kH4LYNxediE+I2ckI9GSz+FJ4mVfYGD3MsBFPps68RFiCuAxui76jiyWkZPFtiKKw+nj4DkrB"
        "MB/1Thu2z4kSsoBncWIKlIiz83eo5aJ14t/jHz8XBFFNWgH6a5hpUevlQw4TMYciGUhduukkDm1TFR+r60kMIFybw+OoR6RsJkg2"
        "zcnk9IRpcg+UTFQ8B2zmBq5BKO+wHv7HcQeA2O/d6GNcT9s/KhvFGApd1TqXfzIzeY/6GM0A67k+nI2waoG+CJzaQrI2rNxyhLPb"
        "fHFLAY0FbHlVf/vyra77+WHd304YmG0diCTrtT4YUjYGL0gJggYzkqAFwS2SM+XDTm/0I1jE5v0UGw6eHJ2ezvCkJR+nGoOZOPbH"
        "tmGdwLe2wzfHycsvjwTAtORYpeeQjn2fnam5y0CnM0W2SszUH+TOdsSn5m5iBIUpjEfA27/0Qt6fSITZJWymPY/z+7nZWqGAhble"
        "0jm3N8w5ZQ87In78i9WeFHWV6CVZrDPTF+u4nvEuwp7K94mLaBn+WQthm02BBoVfPxS0PLAQcSRsCZJTEbyGrUnCqYoVKArYyDig"
        "LY9f7BHLiQIdqDkOcXXiYx7ZvHxGV0gTZJVQrqt6mMpfJ5Af/stk5t4K/EcAB9iuAmfDMkEIntDdSSs5BM7DfGcFc9tkHygSDPVy"
        "/uqFj1A7qXEJP/kw2eZQwtLavpQUpp78Hazum9UFlnK8VMJ0hUrensJgQBYh7zd1bTTjYBecJDuaMSRirKkOWY2OoSTqHNZ7eMT0"
        "/1RSMbwLVzRfVI4fosNqEpq+0UgdEj6nTLI2AY1xOG4APumV0RKXb38DRPYYtnm+pzFs5myRJz3yMkMOMUaJgdH3ePkyd0gGsOSj"
        "EydYXOCDB2lihGULYT7pMjBuunYar+Xu2i28SEyeLxEZ4XNn8LnTs9p8my6+jRfP+O8OCDMbIbBX+cmA9XFvqAJXBCLMVSY8MMZk"
        "Lem7U49qdIH3FoYtoZP7FigAdhkUyS4sQhYyifJaNamYC3ZJK3xOaMS/oEK9T1UgYgOc2AbcZyRn2nHxUtOVyK0WKVtqtoDe0zhm"
        "GKq4qHamnC7BIfjclxVOnBS4x5jHMnQjZe+aufBnGvPTxJUsfuztK1+9+lxWI8/afTvV/3/UVGOXGisBn5ND0OYaUbXsQrKUuAYo"
        "weiZ6qCP6eSR2ifiw/HOJRvGwnECs4GzptQf8twYUvEbBZPCkXXu4/9b6X5jpfsQdXuaJvv6WqwGCE3mS4F78dsovWwexcpTLwSh"
        "nGyvEjRK5y7XbJIyFgXF9zju9CmK7v/Wat9cq4U5uOL8qA3ugOFxphxeaJ2uBdbsMEPLY4ZGYU7oRWBwVS3psBeA7jtqJWQMAZF/"
        "4vIiD1UznJ8Ft3ssHltZZBKJvL7e8V1bBQqn2tFtBCIYBWaCN1PTLX76NIVdNXWDTPr/ib6u56xxBqhfZk/QdAMGNmWL2kNE5blq"
        "wRIQd+oU8PAzZ6v1Uf9S5x5ypeoYGfGX2oe7b23fHR/JWICNRwMstD6jrZvqnC/IXQM83lsbjDiqLvZJunuZ5OplV4/CfJdQLA2s"
        "h9OA2VlIIU7P2aA5G0YNHQUA2VcIoKQudpmw+cKbeJ9OhMp2ka9Pbb+fEiINj6bUI1PwxjDv9ZpBtNjvJDP1H4GCEi/TnPfYtkaY"
        "kMSWmwapGuj9Ir0bfnp+RMrN/wQDRmS3eLnn7RFhNbQphgmC/2XrRFwubZqdQl473FhRC0CeGcTZ9C5EczY9ALUPdFWpsoifPrrV"
        "Q2yrVHFRoJhPnNAijI1kxjMhuqtdwBI1OGwpwEjhLq4Woz4xa2s7widmo+KQoYWjSWk/7jw731pje8YZFm8SLtJ6UDBSsEeeYkj/"
        "JPgDJEo8QRJPxLNOG02wIfcLoWm0hZ2FR2mRims1uJaH7EpfOGzPm4BSKkLLjxhhYVrEaxrUVyObNXPJkqKNe1SOEFu/l7zzTjKs"
        "2nW7p9PNJYjKioJJWqDghkML/LyWvDv6y/f9y9/GYhZjaUe2M9c7qqb1bQxpIkZwSuPrW9WAHrnKQTocmfIfWhTKTxmQ30fXfuLV"
        "uXC7uG1xzm8MUhhhf717zu8QuqSb2IlNttip31ampqq+o+MKMhdXJKlGbTSkp3p2hR2/OH/h2sX5j+Zv3Lh2gxUwM2kx6hsfl4db"
        "HZnrrKj19X+mIfJ/TQNhaAs87T+RZytiOkRhFBWeWWMjlGPie7KXAuMg/uMsgYzIQVltXNMQtDprsfdJj04TleinQgVxJ2481eB2"
        "sU08kqpG+3pqVypUrNFF3eFH2hkKzh9tDFl+oRgfX1obDigfjSNBdtCpheuXqyJKYYyIQ/VyNqlHCQGJ5YwnlqQfLrxHIOph2S32"
        "ODO8DHx4ls8NKpbiM51MkCDVOsIGqKK3L4MmEtY+GQ04mP25BrUUQ/BSrcCh3u6puErJn3/+Kwr71xJQbtBUBCzK2e+PRiCQZXBS"
        "kpGkPUJrydolDLmCif6A/tm8QlwXlFuDo67USyqdy28Q3ISKKXm4hrnvnsOfcnQvEjlJHm15hv48Rd3Y4hpcTuHUq5ReHNmN1HA5"
        "0sh86TToOSBlfr9K2IRLlGp7wIWRvSmxYQqzJwoNQ+SDMKs4B6HKQCXun1uXFk04sRarmvzfoIOUWLyoxWqohqwg811KTtCeXRIF"
        "QGWRo0iuaagMROVJqw6BRyt07bPAEESYwYNLDm+DDihcC5zAH5TNn6OqRjGe1oTR4SyYhdW1rxbnNH1re225oPvV/LxIS0pG7RFW"
        "4OYJLtfsTr16oJVn9lkHKo8nK4bE1ALtCt27ZgqnrUU4g0S3dgad7gx8o4FzA3uqhLoOuFSiC0V0MqsW/dIyQI5woRMTiTVmShHX"
        "KeM4nha9Od0zMwefxbzXmN9gvh5yDvQbsKaGLhruwuuXr/6rajibzJdQ4pmp/xjWHlmBzivrzZTzs8uldRqG+xJWow0dh4/ArjkH"
        "c4aNjOPviBWUaAyXTxhIpZgA/kKiZD8n/+Muh6LucOzVBOeQYH5G5mXcWJ+RuhFamiWus+J6yOP93cvfNOhTcPMXdAp/lcj+EDGi"
        "bK+dFpKosW1RXkABY9rTIbdbMvA4SwSi8ZS3kNNbUIwejf9db8mA8rC93Qdub5PUSU5H2s/sfoTtQn8gs6A/eCz0J/RS/71Ff+AS"
        "yUMr8t6AnZl35XILrhKAPCX0G0RwchDwUaeOAQsL1Fobqho5Asn1POG2zYa56fiQg5Rp0qCadZT3h+SGKYj2/vUpbg2pP3kGDZn9"
        "tah5EpaxZgl/R3xrcJIQvoLrwgiLHOOjCMkZPRpB2jQJ0gYGUuU3pDJl+FIMB74CgjpBgPO0GT8MbBVStIPGVizWD29gGptYgRwH"
        "b4/8c8sbpFem3tbsZINq9GhzE4EO03sMAQD/eoTue1jFpb3RQoCAWrLJGAHQ1CZWBoFm/LMNqdwj8ooNLNJdUUtOm0cceeBiQ+O5"
        "yCkqMMtTUkibMNuohhMiRIGESeqTMcqABJXXV/1VoyUI9gcydvzG5p0U5i5ccFgrFok/HNJJCCsQvMqC0Dmd/e9Ja/yoN4ootD5J"
        "xMywaxE2sRVr40yAUHIigTf1kvq5JJDQURo/NsmWWBKgSk6QCZ6xhrN7iHTC6eJG1L/rollrpG24s8Ln2DjL6OyE1ozjmcsUS+IG"
        "8fxjJs5s20SSpSpJI0EbQToQdEFCiQPaOj3vEiDrZ9XC4JOF8Gp/lClp5fUhQrTx4epXaUIR+7e28+nGmso///p0/ftUfgBhHk+T"
        "yaY+xAoDAlPP2CpI+jH+nAgNVvVmOeMg8XLgyO768LihVI83kfNUYPHfgBmpoceADMRj+Td5hyNWcLpSUh/f2sYLcB+NzRjuTtZm"
        "/1ithESTP//7f6AXoGGek3FV/q05gXeCtlP0bvCbVR1ALl/1bpJcADeBR4xNZfLk/6B7VJg8r98fxxkjKPhLrxDjT4hm7D6XVP5d"
        "r6JyHkpyOEdIr8UVga3ylWSM6WLS+Sf886Rn6OOa3Xmcd41lwnBRia3TUgZL+C8MUijMqnc+ogjh5FArgD5lvQK5IUaIlKgSLEGX"
        "hZbEYjUmB9Ysd4rFaC8zWQ7oBgY/YGjKZUtG5wfxOrq2jq3qJiCoG9mgbg5beWc5S/PsDog14XRNlwzXjiYSljyGkKta1NQ/e6vw"
        "sFHavA2KCXtCbQdHV/K021m12JS3k4Q6ZelodC9MEMKlBS/mT125lBisX3+cfpD+yrbKhRsX6GYrb83neT8fwuYjUWGt0xM4o63O"
        "SqfiJsMEp8EEfHjxOr2+0R5c6Q/dJGDZw+YAew2fzbPsffw1iR3KDmdcLA0L8jDeS5rY2ijueDFGMC4odlvBOrDNaAK8V4u4k3FX"
        "jUveryWV/lrFoknLf2w6vr9KaeG/t8WY+URzGYk25kuB7D8GKVBTZG6RERZeknvXMQ4R61xrgswOB9hp5veeRotaYIUw5ozy3dR+"
        "4tFCTLnbY5qqQ+5asjsSfATJ0g31JaK1NA0qunCIxi6HkZmNHkAaKKH8Uk0R7OxgAAtSQOHLzMsecd1gUbpTOrmeSh6lYoTSzO7T"
        "dsKGqOt7iYQQPSVvvq0BXOwGFbb1haRdHoROAG/cBwK2o135K4Fyehb1U0PADRBUySdhCf7JT82eVk4hPxzFwjzR3Gkajwm2YaKQ"
        "k8W1HRh3oQtkzvU1M5/MkkxLn38guYosoqb45MUb165fn7/ozGvRbhZhVqpUotMuRiWIA3skaolqbD5gmK4wwmLfcrF9mI0vi9SB"
        "03jj/K3v/+D7dWyI0UksxMhXQOKPWWaf4mAMhX+aDd0WRfFOJsVtsnp2bwC6UNaGFbPwKBoZ9Qnl8goghs+bkfiTAO1kl3NhGUDl"
        "awtmU4jANOZNQupwKB+aPafU+s2zaimCSp0SwR3/kE7X+MqF0T1/wYxJfokzzbyg2eTU6ACmxmPEBCV6Yg7lO8Emk+AdRptk98pn"
        "AgJc5mTRWmkmLJCYnBdmdzhLnGFLHis4TmSz021poNtLkdMjIBOyhmFHgM+++qtXD6uTIVjsjof9ynnYfImthC93j6niA1OCkPMm"
        "/x8nfS65bSMszEG0CKfWbULq2ALZCv9dXdTygcpHOJbX00oIIiG4EbtHxI148u1QI7CdqagREwEinktFCDNTEVbC62EieJhqCiIG"
        "tmIOUGZNweEMQ29oiAyVcjBCPcc5RjJc3NvL6DLePqZQT1PzQApAF2cb+H8aI8tcwL/nkRGfCcOXgO2vFAHIkvdTYtKPGfRTUQRR"
        "nXj7TDK4R1lesACMTZfIqfAngah9yjWe0CzwDIaCQXqNhFMo0vzOctNVfa6xFk8LE0X2pTY8kEpH45tx2WhyLlMbaKDGRQOV/OOz"
        "Z8/64kDVap2iBGvQEx9f1RBy4GW3cVdzyZmzJAafOYuvbDXXMn3Y4L3hLaKMv6W5lNJrPJ/lIAwyfwHs6S85WvgBR7jRqasRq+Qe"
        "wRUOJDbkBlTNhfn1rtTefBoGAcveI9pKZOJRSUgHzXwUQve1qAgvD89E47tgfFOUh8wCGlPheL2JcoW2MERfjOIe9U8CRErNvbUk"
        "71NQU3kMbiCumDBOPRaq7oCYGo07CoJx8YPorZ3eX44m0xPMAP5JIJj7e2Io2KQwLMeCfjCDVUyA2DiSt9scfUCMZwbBWL6LMC0T"
        "W+Tm6UgBRvmo7qKM6NeW/Lsq/8K+lL9o98nfef2e++tbBhz5NZFW5NJ2Ql3EueX0rFpU+YVOR8rJWB9GqJU/6bTWqjoXP2FwbBco"
        "Ta1fz/vrnWEGqvew3910UKEGnvnECRj65baA8SFnfKJePGcRCHV6klhplGwz/ZQ489dWBH4kvFTq7DyJwJS9pwmZpPQxTaGTJppK"
        "7Nz9XmbqAaFRAlZZvRBUvt1xsRtGFCudEi7kFGFd8lv4Hb6hn9BahXin6m4B887rA1DhP+DVTbepBiIlzRiAohnZFXl/A9jUOkZ4"
        "cnDU2GBeOZCficB1jVA3RuikWgmYXSiE+eDuCNfO5UMVC1bWsRL9Y65uralpXgxAa7yTyndMfw389J6NsU3s9q6KBKoSfqwvPS+T"
        "uPYTPlIYM9sir8L3Cjljkr/9aSFH7MhgcnUO0vmd0+QF/+kFC3SPWTTywU2Ks8wgG1ZX36vOFnV1SW1huZ7yZkqi7EWfF9BwVADF"
        "PK4aPhdaeKwYejYqhcO3FPdnR9sqi4En8WnX5w4SjCoaPf/GwSIaEc/aRA+iTCcT0rpnKJVzCHaIoe/6bJZdQeR1alCMpSfVyFyt"
        "1Z9x6I7H3PIwkgKGKoUOb5y/unD55uVrVxeqiTcyTSjmGoaDc75XGkcA1Ey1dwkQeUgOtJ1qY3pqmIUPeKIBXWQrIPV855tnNS1o"
        "u8O6bYTGJUrtAeHdfqZhYTgmaMg2shMYxWJIJoQPfiAr9Mu6UvaOwdUMprkWieExASskfhHPigyglVHe7A07eGJVQJYsz+vFhtey"
        "+41A5/Baot9EEnEh2F1Fe5HR52/mAULr9ghkaayF2Uiuraww6vmFZm+zCRto1C+7CJx6ozfqdMfxmWuQbOlEij53LEgcKlJifQXm"
        "JU3v0cF1TzHstYzVzTxIjSQ5bsQVsRAml9KpdGUduv1UDNqSUn1FsPZgyUViZz6AmpA+Kx1awiiaoUOyH/+l/KYi9PprtJphOMF4"
        "iYa3FFaj4sd8HSr7271YrEe7wmkBKBtE65W6SXGAEO6C8a5jAxgnQf7Le6O0cqaNVbhcJK+xJGM4r3GrUx7ZxebIBG/4dd9OlLqY"
        "mN6sg4bmGvi9E9Bqvb2Ro2BSQoTnERI+vVVL3gchcRSUlVO6u5k7Ghra2eQKNTQZPoflFiXt8VWTpPK+kyPNjnK4pKUJOCFObERb"
        "kq3kvDVKWHEsRqfnDRcsN6UU6gKURdEc8C/NTtXtkzVKCta8NmN4lhMbz4adgMWaipXEfgrma8+FvGgY7HS5xgZ/ogStQ8WXatww"
        "A7zPGvFegdCFulpUbWnULxAnobe2DiFRNVfWh83NAPGVJwneTfWRmixxjT4H3aslSEKE81pUX8IDl2rKYYtSNa6ozcR0MradA96O"
        "kOBm85hp68GIRUxuZZ2uBtKm9D30UAFxvg3qIhpfmzlI1LcXZW5JRqjR1K73cYM0oDnZRcM6/VFjySpsywaMQVMdjECzpxVMCG+8"
        "CBLDAFKHSpdH8Q0qyVsM31C60fRCCmSegLgATIF1FYx2y7PN8yP+m/IjyBx0jhOurP0421qQX4YYaIYEjiAobaBEeBsJYVF5B5f6"
        "DNABvEih6b23wjS4W+GNiIu4VJfA3l7CKpkgw8fZGO/bjvYJVlPY6nS7N7Im6PdYYrA36t73lRV8Yxa7PUi+Oa7ZMy6FAx67NWvS"
        "OOD3+4bnORuvrW06pShyXCLUoNWbCrUW2uIRV3SJjOOSsmNXZkAasrocPBK/k6fknBDLq5sPFwKLr9Zv+UWk3+/r0tEv+C+SRLA4"
        "TDhkMyuxrUUmteMBenTYhCkqwExhrs6bWR9jE1Egek6Bri0UNrUAsRowbNSUmnHvevWxJA2/oLiY7Hufjx/n4TvF7bEkG0kSaVNS"
        "3zcN4sdhdkRPtEc3JLpddFTzYbjlg8x9T3li+xtN66UMs7D7sSO8wB+wiQ6PduZvs9E0XPdAIkSHwMAv9XNXSMJ/hxglVufEwFT6"
        "cSK5buymIGgOBhnlTNE5s9Lt9zHYFj89IoPZKXg+HqVjuk3XMyZT7v6VbJOKSlHXus02WoG6eC2k76Gwamat+EN4cNgmnm20laLU"
        "4FvOf/C9OGv4fb2F3U9vwQPvB7PPXz4uGX0L3Mp2cH7QI7NRWQthc4Lcz3Rflgoh4ZQF9U9LcKBgaPbwo3gbR/YB3oP7lMGBXPBh"
        "UNPDAjMGHmoyw9hqQrbcEqnKxniiibTUj+cK2e2DzfaQTYQcLqOIWrdhka+xEdtkr/8Aj2Vv3j6VnKn6bGi3qQtqBGU7ggTQ3qBq"
        "OEC0TAuR2MYMHG9jZ9yboz7cNxqGeVbUKXgAo7pZKC7WDDMWK7UJIZqyQJd45GixHEhRDwrxYyCmT6Qs8q6Tmf0pd0AI8HuBGdIS"
        "fKjF+MFFhT6OavfRTAsXjuPrce0FEmcciuL6BBth4mzizgkXcyUPDy0HIRFniEZC+8Q0URp3iajQCCquaVGxHQOwHVp0zf6PzuM4"
        "5bhQgcJiPb0dIT2V1BUv2GammMCiKkc2d9frgebwKcO9+h+CffUd4F/ZI+Nbw9uYxeEXnBOStIuAT9tYlBYndauAOmUObASTV90b"
        "E6sSqXxUKEwU9PeWG51PdHjfXxMqN3NHPMlItyEPL8T7BKaqT6Sc9iOtPSlA+L5igu2aTNo5njYv0mYjK1KJSDP815121k+8VQ5R"
        "e7yjXdgTo1JrfQFb5rW0OIMd2qwzgAQOAnGdGxuEY01HwTMymEbOz0zjHGwMVx1DQ9WJuBIcQ82U2REJ9VSqFc1YNUE0utZDFUpm"
        "g7KsArBHjUcoU6/osxoTFhJ1Xke/6bBqXbWcPjHExHgvHg4nSqkzs9FeW8lVXwiaRakubFSyiVdyeby+YmEQjEKU1zEeInknudxb"
        "6fQQVlkOaHfct3EG/FEOZxe/YxzaPkyzFqBCmhhBgecK9blgOEcTh92IqrXpOHokNLBJQcQZIzezIAyjvg6CjYrQIMQ08Wi+7vbr"
        "AR34bEKTYiPqWMJ7sxyFRpEhkxxSBWcUpR2io86QPM94MMcs5RPsWIHqOavcry3ZfhDIDWSK2VIVMikgutigAh2S1HzxBsU0NhRW"
        "IyH2Ea21YA0ElMpYdDCwkJ6a9/COpSeviEgaqJiBQgnkkKU+rFJBqYjgwmJEd7pRxFd0USlF/bLM/iRUF5UQCGlevihHrY9twFk6"
        "WZwXfNVUpvKm2Nh3KGgWLit1wffTpaYK+4myU9ejJFXiJnxHNFfOXWW1Up7FHNe3Z6IEVDuNkoV6hPxToliqHPSZDV3U2ChXBsZ7"
        "zWYT8gLv+oILBvDC5/DtuGDRfY7f400qWd9covzrIJLRgce2s9aHQyXD8sxSXgviTf3lYZZv4njCHNNalMZYC1JpTfTT1Axb6Qxa"
        "D4LWQtN6nLrJdR2xdzjVKEcO0crq0ya51VNleaoCzee2bJDg58wZcxbCIrijeaf0+WYbRG8gPk9M9llHbk09x5S6mnKM1bg7Y+Ok"
        "uhIaIsjsLZmqQuI2Ew/oGJ8fwjfbCFrY4190Ovs2uUOXXEPRMKlrvtV4uK+buAvyBxeObwKvX56YuDs9HdHrGJS3Y/yO7LngbBXv"
        "feSrNefJZ0eHd0aqv6Omb3mzN2XCxBbvsU8jis09kojoc/0ia065l9C2UKVPTnzNgbsV36uWZwIGaVKExRDHAJFu/dZ2lP506tWD"
        "IMPlre11Sq8al2Sk4D0mi3GQRILXN1G6HJfkjuBNkM9H0KQBSwmYIac9wJO922LxRlAwvro4diluwV28tuiXaIBZ/Zr5+VixwBkn"
        "oyQV561tfqE8rTKNdshS0WYNo9IdFWaxcXKqlem22W2lGx62uuScFQJ3Doz0JTl1ciyNPZ4KTB7mqtKGpx4gM8ZeuivvSQpr/Agn"
        "ntHuK2SznvJ2bzKrYxo1hXLrYIajbDBOUkqhvYJDk0HcxZ+YqHulvtrsrmAici355nlFsgAxGc/myR4dDea0zxIOMk0DyzjMiwDG"
        "04r218Y1I5XzxS4n5HlCYWr8wLCupRK6lUxV83wxYzUa25vmmi6hRGzZe5hKrKnJ65qXLI9N6U9Azf+rZkGqGr/mA3CglwTKnupu"
        "Qk9yl6TnYM++m/wQSAokYH/uIXDpj9+G6YcGneof1Kw16o3Di+SqFWoTc8UDjfHK5GUaq1jIZyU/E+YG+4qHh/AJ6Mu4APQjUbcP"
        "aAuKQ1Gm8kgZmkkc7dZQs7lU3MIgRB+Tmrbz5sqoyvuGxMhXv2TGSUFDDNh9MLH2swbk/VP0BQqt/IXLVwsKAStazqOEYgk02I06"
        "8kG2Hhl9xapog9wm1p/2MLgmOKpaCwJWnUeQzd+hu5CT+FzUWop2y/l2Z4RxgXTiRRUcMaoyMLdrMXbqNvSknkR24ND0GpjKXDjn"
        "jk97xwPiCw0eRAeJoDSJL0VjvEJLc13iCf9WlN19g5pI1v2SquyvviBEMhmkifHd8xUf5KNRQXYRY1DSQizlbvM+vm+uDvqDjUH9"
        "e1VNfPoKDrwdLSkRVIhuEC1FKEpBGCFVni3Qs3fbv5BcOXh3tugL/msuHV3YIuIYVrq06V4cPiyqpyNRWzRD7sEoGa4zXSPhd40z"
        "T5hzXfvX8zeunP/pRz+Z/ynaU0mRAQn9Vme0mi6ZqZIDbli/fu36h9c/unxxXF9yX6CvL+CWkayrOxmoEvK5VPtGaENrKKS6Kwgq"
        "tIZ+LNpv8pOSgobcgiLtpDwIfp0fRuMq32/4Bt3FKuUzkFKJ91wqJf3C4JlLvfBarNnLyDo5IamwMn+7Xq/rpxZB6F8HneI2fm6R"
        "O2lHgbOJZx7apzejmRIzpmRD5a2FrEvPVThQpSKmsCnMkdXvMAAf9tV/DKnnm2fHfAwFcgtTcTwG0J/1EKiOHxnyDgm2MYVZmCYO"
        "omRIV4mYcvr4DHm5T6uEPbzZWc9yVv8FH9TmeEazway5bMwNDqE44Fw9isCPy0p/pW7k4nbT3pZVdXWEYoKzDPGgddjQV7HIekho"
        "YYn1wSZ7BOiZ63m2WSkPrmJyBhHCk5IN7zhasNVgM46rgitxWKZ7iAKV/AMcpxR8b4AGL3ji9eKm0C6CTPkcj4V90oOWxgwWfdB6"
        "T7bsTXI+py7JqwDfW1qwi1Cb1FUt6LDirqZf3mVd4rf1PTAqMAsq0os/f/KPehgUAxr2ykHyj9mQmzA3SRKQQraVzyJ/xO3S3xil"
        "uQlkxcBDmlTszniKNbOU51ls3oLcZBEmyGHWmOYt80uhp90zOjY/LY2FUvTxrynhHDNfXdIQtfsVoSbscUFqTJa2IME+CwiPZlxB"
        "h+11+vszpIBEMLUZsEIQf6NNPKdmHBEWaA/0B/PycLiVyahc5NxuY2roFb7t92ermzVzXTfH8hSn2rBAs7yag/Z6X6TLeHjhx5sY"
        "BnERH6JMtBrOS1UNmQzjg2/1c9QdhFXEjMybuS+cv/7R+5ev3iQIy/9CesgeC5D7sEy/4GSwF1rCwVYVUzHLIw/Nhg5aPkYEpsGf"
        "KmEKe/rPvz5dS/7512dwrwETWVjtwOglDPsRtS857Opx2ecUcdY8Ky9/xfX+HLw93Y98+xq8R8kKNcFE4FAlQXs2+4FTkM1AJELw"
        "GYm2BwrEbzCUxIqF0iVXYCNTyzOg7ANNn4oBUOoVl0Vv8K5JM3oi0HYUDxEdaRLHwcrBC9qnYcSMd8tbKAZMh3aRjKK47AZ77Uuf"
        "0hXgomvh6AfUsc8YRTVkweFuLCFAm24wEk85kD7erMCKEz27yxTkg5db6KLquusX6GfFRfDL5jlnNo/bl/RofbXTbmdhaZbhqE7V"
        "065yKHlltdMbVQQNHb/r3zl+3FRco9PBPtbuDEvA3vleYGTWum1zQKiH6FNkzHr5K101fsRkvL761FioNJ/MbSrYPMFARp0Rx+vp"
        "95dgo0iCY/HrEtfmREA0ao/yZssZAL555vH9aBrDUR43wwxCfpyiI5SIg2RZteRRVmnJobRbPFgCDZwnq6SCmte9TOPSbSAkjNDE"
        "xY+dAWaeOAK7fPwh3IlvFojxfSSlia06LusnMcztoJAisZGEyTcsTRUPs4KAz4LPDsu9HjaF0qofYwIs0w5M2FNrBdhTbm3NIYcZ"
        "ZExyNca+SLfQOUY+5v7g1mqWZ2kfLiz3m3mbd5RTUlRLOWS7RnuysNXMNjxOn5m8D0u2XzD4aC+WbSUeCO1k82a5keOQ2ZzGTpm0"
        "Y2uOzcITU6E4bT+X7+8FW2RCtUur21UO5YnFfd6vA4vHKcDvmjixV59jt7fEBhxkKmhGMOJps7HWm1FKHmsUmQYdX8F8ykwcYV/T"
        "dn5rO9hExrEn151jb8lCVWytUsA6PwM0DYoP8AIafhy5OMnYhbPSr7ez9T6fVED13Qq1cCCj+/rVz6lgjygR0O4XmMmt8bNRi5wi"
        "8DDQRvTsRism0zRD2bgXXniDJtBNlQks+P7hnGzJqu9o3MfJGatkyIHfLNj5ZXpru19fvhMc0Th0+uxXUizkjwIXRPIVs/XJSAaV"
        "cX1pEvMMxPOjWz/8SUNIB7+zIATIJiTTmm7+Fh4PbgmpPifAMkIyKGFnERM7kjBS2HjEOudcRizNqaXpy8yYJh2IO+borB11Yirm"
        "sPrut9gUWquEtOYPNR/VDMzhjwRcIZnqkURamZw+SWEbrEqRuSZaLXfGTDp7olWjeceV40ZpztxCFpaRV8lJ4kcTwkOZ6ShLTG94"
        "iayM3iceCm7RS6VZ143CRmGucpiM6xu2Z7cvc3y8bT6tIqz76K/4sFOIx0D4CcVZL0z75+3RGD49O80A+kiCE597VEQVU+E7hobs"
        "iNoSefKdbpopW8bLJR5Fz06QyXmIU//xqDFpiehiLGeE9QptqkZEBd9qnzLRlIL/RS4tsTUdyS9VmZ1o+CqxV8GHfpW8/BNBEJkk"
        "8IfsqEXV3+LWFDXyms2LCYA+TCU+toV5SlX7WfBdPk6+Zvh5dPahUBRZu6z1hxXryVaoQr4kbrE3gVeI6zyQlwTD+NR/Uo3dOM7o"
        "hH4c6iLzW+jkYGNEgZWp0+Wxh8ffGPmB088LmEeeDH2I1uGRXXjeHxbbxfVfSy1tQHaBGQPE5VaXo3FTB0s1wfZXFbPgBPPlKBuO"
        "rqOLE61+FOYbGQKD8kxSRpmn25WKd4Vi+oOst0AfoF7PHguNLKXdLltO547zecS8tt6JqOlkDsF2giVfHG5Vchd2s9ZI+heKOTwE"
        "NeKGKGfLG51umz7/YSewOpHXw6Gm4FKigQkkejp8yhRsZbeceHajvwVz4mQBeHFWsSgP1f00GSaSwMIsNZqMPecZPuB8GTTusVKE"
        "rqPVep4Nus1WdmEVhgnUl9brdfSkIsYppcYPcBbSisOqNswU85gqVYI8XYShw5vXlj/Gon5wfGDlP4eC9P78B/MLUjbmNhVeXHRA"
        "lPKBEe0DrLFT5Qhr6BolefDUqEdYp5L3jrp1dePq+Qha1UY3G9rp1XmXg86b5HDezbrgfVrteG3gGSYF2NVSnId+X2/mzfWhZzvw"
        "bJXvUB9Ss62vdBQcY9I2j6iOP2VobpLTTqrY9O+ZkdLbbNqEG4V1ttAy64NpQAiwXC0CP4DnSuFBDBNfc/xbaR+54DBEwlwmVLvW"
        "xjrQSR0+B+Of72b4K60sb4xGhNSUtDanPNai/mkCXcu7Ic/84Ows/naOSAN2B/cwOzk5ldySF41TEceojjsf7E/4JNvjGmlYVYtz"
        "ZFRdRivbUYW5IU9Q3TLWoPel2hmKBn+Djm0BR6LYLfx1wBB3UtsSJZx9Fw4PAsOnr36h8taxyOFp+21dnmt13ErKJg/xZj4iJyOr"
        "zWE2bilXtaimmPW3WUoW8EhUzfT/dGVnQJ25s1rRp3yeKpCYZqjqotb8ckqzy3U4pBBktbUJ60OMw91R+X7p5e8FJQ3P2zV3yvrQ"
        "/jVFvvJiMZwE0ESgPwMtatOF40vfzEa413jGZ0MuEfEI2fi4RHTgOr+hQPPgRpWxLVdDZ+s/UI7kvkQwIRf+Gfugkna2MhTI/RdA"
        "S8v9PuKB02lXS/Jm7w6w1Va/28+BimGBqGIBfKiRDFRre87Vj/ikqSUYL7CW3XcIhY9ciqvkUyvgBDqqVSitEcIfiWrZfYq5EXfb"
        "waufObxGcpQRs26XfcHLt9aoDNK5/VCxoihO8aV+vp7CqGo0HXAO0zBwHkb6RWZCE3mh4WJt4mLQTsi3us1pnKuLVv2KKyjsiLRd"
        "pzt6Ixslis1Acll9dH+QsTkLV67i4zTITzXpa50eiGAVEtqkhaRC2aEwvgpdlVxRPL5ut7EE86IHXUFaXkXK8CFGsHD0VM28q8EB"
        "XgS03WUSO2qH9WnthJX8N7XCW7veJ3EAJh560Wy3Uysi1JIFkCt6d9LNatUgyDg5Qe7qcKtHHK/7qADj3ZZYLfcxTvyR71RvzyxO"
        "nxfackeelkHT5IH75NlD1h022LRD1LcoEhlwtM6dXkqZtdjThnazlqx3eiBGYUZpDVG76e8mwnSNEDe2TeHziNV9Gr6JE9Bw9GQS"
        "bzcj00FMcjmsAHXdcM/4nVwq69q1OZErFqGySFpO2VownAoG7W9OXxBifq+5ILQL7EHAjYQL1TrCBtUX/C7lhuCKk2+jyRIqwNzw"
        "I0hKborx+YLR03LOyqw+JIdk5eU/xqwXfnvsVCsZuJe96IznBPXcjLK4zGY1W24xo6YEB3kcjqV44Jq2MNI+boYLwPuJlZNG+lhK"
        "QRkdEK3pBIST+m0YM70/a1mVW3K8OBxk3S6x3NAfeRRO7ZE6NZvVHD3u1DFyBdz2kkV4hqqYYkMrmpt0hIikg7+M7kOHruob/Day"
        "JmNnHNBFvTSQD9Q08Pf4cWry9tpizUTyGsGKGhXjjxWXGG5PWgkbh8Y8kvUbBJI3poaPpxIDvsdCv5SwxCT0n3nZGST4qinbYENp"
        "SkQX0RPNrJNEd45iiYOQ6hsfXplfQBZOuIOV5TvA+4Sby/GKuHwgbKAB9B8K34a7ctI1kqDd9/7Vgk6pto3exWmtG2+11jCJgL4j"
        "nQdN4RM7cHH+g2vQhcUCZakqj7+JtEi4C0wBNdkXDMNoycioeEBK1yScYDsBCmnA+Tk2eb4c8I7Svpj+jmKFofgu1QMdlA/6MTfZ"
        "nV10Zpf5uMdLCuLuLFAOjT2yLxW5gdkr9Ewav6Ecd6paEigi2sIN5I1lZjv5JPFO38brf2D+HiakTzAMalr3ZE7b5LOvWV/NsxV4"
        "7sMbV+QRFnrgN4mP73X7y+ntv1i4drU+JJGus3JfDIAZ9QAeR57Ekf5nqotGSEJraKfVRJo99fGQQDmr8tU2HH+Sj01ZEJ3h4CQN"
        "62TogbncHp+0vhf4XcemlrgZGnmqtfPCiE4cUZ5t9tfMiHi40F3GATpm5vPy+oT51AcudbpIEu6T0XVDXFJCJlqNFWNekndW4J8h"
        "iMTWhia39Kxjzx/FIq3YOCQft86T01nXxaC1An4+zAQPaYXkmtQX6yjm0TQKwWcSrHkwwfPEhyXtdeNcInnpr6jWxDNOODyqNy0y"
        "8RvDpBofnK+pLB6Ag3jYGvQidEYpfzjMgh1xkBI4XfwqFRm2OJ+fF2F0x2QDD6smqj0rsHYZE3QjOdUcdE5lm7A5h1FhRQQHs8FJ"
        "ewjywJlOGPBAgRB/PyGvS6rwfMpgX+a7nyaUiPTRVrZcH9xP0gWEeshPLqDoO0+9wOp9vycBlq1rDnSFg38PXKUgjDX5nHE4S7NA"
        "tEKeoxO0qJFnkg3ssfuOjWxs34tOgeTNTxYYzX/R+ogTGqLoXoZ/2pVsbPz/oj9QUhxf7lO+3cv/xFiHQny+GgUlElJg2XNxH35e"
        "ZcydT7izVBuOwsS0vKV1cfrJ3NNAInFABB7dgvdYZi7R2mcw5odcZ6uhpS8emDBoHIIhvjlMrz1XK4fvoheLBKFEEBYAMRCSMPlR"
        "GlGhLpD6VjgIg6RBMxXPeIpB8mFWspJl7SH2PGWD3qfUHMZ3s62ME1Ruy9Od9mLVpfJdvXZzfuGjD87/G+Cu35+h8hTaPMzkyXdx"
        "BvcZHMkmRiwszM/CTmM0E2FHghLFafPP5e9fllH0I/n4pfn5iwsEmT3MesN+PiT5kP6qJJJQJ0xAs+f453yeq36jl24xGhaeEAGS"
        "73bCnWyQ7R10uE5TcbJbKPYFPy63g5+3CKSEL/T6hKWDUN003dge9pE/9vEdUrBRYmyLZMOo5XwbLSzmJAryD10Zo00CsAJhob+C"
        "L5AQSWc1RqVtooPKA5tv60t0TaZqmGW98wNCN8H+pBXKqISOg5RSx5uYIjWWc28b5BEcLq/vuFESm0fYwwdSo5R3jYniUzxhjico"
        "5UTH8KSmynD1zpArxGkfq1Xb3W03kc1ut78lV1HiWoBxFAdDT8Fobi+6Y/wrymigknlmVzcmxnFG3AU9GFJO8u/fXFwn1BFhRhK6"
        "EtX9FeT+Qrjb3uFAe5LQYvPTebzwDIak04GMr37ClXuJIYijvRasIZfhMeEjQR/LzoLdaPyuEDlHwcR57V6xldRRpniiUtxIC6bU"
        "ka48Xn+/P/T2HgnjmUPYL31lbq7Ely/p89sSU+Yy/lwerOZjBy0jUE+zraoc+/ZnVdMPonllrZJoPYDtnZr0bOm9wxaYXqpUeM4Q"
        "73t3CvWWbjhTmFJj3HHQfU4Y7osJAPlMv24C8I4yWo4UlgYmvSQPTWj5sPFXFPWCi872ByZFlxxXf38EygwSB+kQwsJAkwslhVmF"
        "pkaR26soH2/5+lucJsgpUcB8SkcVgPdGefuMF3Kgdawe+ZJbeywocj6EwizSGBygJkP8/bxoSrIV47WurdukFqYoKBOmIYVOrOJ4"
        "YUyk8zmW+Cyc/JGrDFPkSfcrBnnpyvlcKCnRMLmYBKl0bptb1Q52+yWprKGhyYS8hq1wqqBD96IzQ9vAgPirpOlpL9YxiEshUz1x"
        "GVVZxoRwecmJ5Pumit23zqgoBBMFfknOLS81L04ItAdS+xlVgtaVp/NPVt6dgC4fz1shw1U0QVtGOWckxhDaW9lzWmUgC43IoR8L"
        "zfVBN0NYRYbs1CCHY6wWV4JcljfXWthK4ygvXB4JJH3diXz5hOy0DIBLgfIekmU6SC8reeXrWyupVmhzIgt7ad4mCU9IkuXLV1EQ"
        "NZbzhbx1pTMUOkdbCyusaTxX5Um2NH2/JZliwqgYfUWm60CUukimB9bWaSfpN38g+Zr0cBILv/kDC2xAqbVAMirshmliJGrAAXEE"
        "nKvKfHSvYMbhqiNFvU9Q3MtXNVwYlPQp1KrT9unbMNJOj3UXl8rxzCm9NtRFAulrWiuUoi52Y10qVopnNYHKRgJRuxuw/iudXta2"
        "tUObI7Rser1ozj8G5ylqQawf3ga9j007xl8+RFc5I8qJLXwRBPM5eoMLg0Lz1aiYaGpDniw9TcppUNDLoJfbSXOz2eliSLoWPoKX"
        "m0MselSChf7qQWCjwZJGMjpuXYcnwWM9Bj3BTD68O+uLez0tCZI2cY0c2rSHKB4RvnuhvI3EehcAyf/8yT9q7UJsFsVARLLCD5Kt"
        "MFg4iRyq0M6p0Lxwl52yymOZ48HStSTSYOkO/W30WH/xclv8eQ3TOLAbBIXVxoWbk2KVtZnHUAuk99bIgeR0s0VEwXFUVkvkrYbX"
        "3upYX4e9pAVq8yfJISQXEdxE9lVml4vIxSVBvTxoTGNE3l4UGvMY5yFiJJTDoKbMfS6RqkbFfUxOx7Ywk0zde+XnD/Ovo9jsLGuy"
        "nN4e3Rk5WV3CK+ZDckarzdCqk3EErqepxBcX7sTXXZx3DAZjA/l7HGudYboH/rqEjCetupwdF46wsawPYlLNcTHywN/UBkade6uO"
        "hkpqFpsv5ELSf8R67TFryrsb8xucNtb4y8HPiuAHWnRV+Dx1Ezk8d6Xe6vaHHGtnTVJefnXD4fvq5A/MUzg85pMccr7DZ1tZdQNn"
        "O5wNqksQWTATCq2nwRAtoAlFbiP7Mt0R6woRkHgBKsbsWUEsRlqKuWSJbaBvbXNh6A9vXL7QXx/0e+g4I/BBhQ+tBmXU7zQ7PePn"
        "C8KWI0mGjtnz3a6JXpQp7/cwESBw5jnwcT1K/AoZq+AsdyB15czjdjNEdjT9IwVkYpscDeKb1OZs5BkHna/0KPosil73Rsh+byHk"
        "7v3eB/gHGRhBUsILOC+1pMIXTg57zcFwtT+q0MvyA60bPoiEB9Vst2k9URqEvZ6n3CN02hiD5ErP+sQyKpRQNSUT0aoZBIHYMSJ7"
        "xlbLxsgCUfX1etPvXVK2f9Re0UrJ3iTlIsbs+d3L3zSSSaVCnoZShLi3XKjOcd3EZXvYcYBoI7nye0UyLHIAzVidJIQ5BXaRFGY5"
        "F0U8qPlTFytU6k2mlOjuWCPMJfjbn2VPFBbngEtESQYx+RyfSrLzIwcSxDLEXDj4MBYQH6v9D7a0a/z5Z3QM7AnPdh4sChtBdkpY"
        "s3uu8DfXwdpDa0tSokGNQwElEO2t8K/B7yo4RM4pg2lDrrDH9L9PiiAmE91RXLVP9c9Y7UK2vuvkHedhi6y6u853RJieU91igf1I"
        "zsInJZ5w74+RvlcqoRxij3kvhmwZ8321VAq0OoeIEpqZI+Ltou4+rt4XSCim8E68m1awea3ozKoPGpFv+yLP0DBVJjFrvUURwisG"
        "poq8Kyj1biH2Yo52j4/7wP4rtUqUYONOL+SuAS3hON3O9bvUZzetZfeVcS7GBGc/YdikKKKhXkcZtt571I69R20rr9Ny2E8dCz8l"
        "kL7tYD2bXHvAq1ttmU5SukpvYKcY4BMLcoRqaaD8gahZdz+9EihB0+06XxCIy1qC6evmLiW3672Vzj1zC8HQBRhzPBtiPE0cCmcn"
        "4mSmWqUcS4C7/nENq5G/UA0j+3tsq1QHxbUPb1yYn1AnXb9bnaOwDqRSvTTrQ0owAsQUKbafJhO79bqKCX6JFKHoRsIZ3cORzOd4"
        "SaLFVH7Vb/tMFgPogLpC8ICSs9MHCppCtZCrVviKNlItcmZHoW6WYjoluSkk09Vm+6YEJB8/7vXlOQ5TdpTKSjQMUjvl3sPFRXLk"
        "sOZ4aJcDXT0an7cwPGbLq9Qd+eYPjNM+VOAYMsXvKZb2LnJc9aC/YF0RvXufStdg/KrEwxqw9ZoqYLqjGc9OissJrtDui96cpTIb"
        "F/BiGr3PcrKbdB1iWdFo34ZaxdBds8yZfyILsZ1Md4YPzyoW9VrJQL5Ll0j5YEmj0y5XNqA9F9+o5bf6a1X5MrfGQXuUAPZeZ4RZ"
        "olIFr76MoXuu4o4TK4/5EnfB7OEU0wCweS/8xNXiCajvr/Xw1/o0GjRTCBsJrGL9bjux6+jIk34hoNP6ILyG9EfDncPTpeFmu2TZ"
        "EmzeCG0qO/wa6PIF2R8ckmC5vzfFSmGdZpcJ8xmVqUSIeKqlKeFeD9kKMiF46LFG7URiODrKv/mDq223rzg1YfgPTle1zq5cCbbx"
        "sTpFeNAIhKBNJqzUWG2P0y5oM++VfSSnvBPV9XwgxXATJNEgeQf5Mxwl9WG3A+ryDN72L/Uo1KTTNqcPkA+BB6KoC23CFfpRS87M"
        "zPAdc72W/GiGCqSP8ETky/SjlrxNjy/32/f1Bv5dS36A13l/ddbhpRP4xjoZb2zWaZ61NjH5RtdzLpkB0jGFyMaeNXPcJHGPc6z1"
        "VpOevSqaMNL+9WsLNzlUipk4WsPck67Fbr/V7AatyRXTEkdKPiBHMCYePjQ4FT8D6kIumsafq8bJg54kdyYa2pyR7N7In9HrWX4n"
        "I3KxBs9ezcdGucOLX1TuS08WqcjfIyH43sjFrMrgq8RCL0Nf0h7ThOoXn4bTQDF3mlPpEbK8lZuA1mUY+EUELe+53h7HxEgUck3Q"
        "jVQXkwu3KffqnFsVlCd+7zuA+ZN2ylG2oB7TgcJdJwHr5Zfqft6hkppS79GhRSn0RllEUhRN7fvq1X03b9tqN0Mf995ETyKqROry"
        "fGagukg5+ozcWFK/VR3zMXoyjhxNZ1R04JcanvdcuJ93r+6WQppVFWLZmcNRu7DZTROmROOaojmJjO+BeYZlELyRxtoL+8tDoanA"
        "Fj2rtF53z9Q8Nd/2f2rRmJPJ6UUh3TJ1+DHZGdwqiBrr11DqzieKjBsAxlGZbkWeN2XntTxqWRWGCZZzjIsM8nAkevp183nUMtyr"
        "I1N1tQUjt8nt3mLBX6ITBq8UHOm9ajX00/rjXMVjceXeXN1YXx7ycW4VNjEKAv8ajvzShoF3dK9aSE3mVzwRHPn7LE785wIagc1c"
        "ehNffICAZEEMtdCmQSEk+O2ydvY0nBHt4OzH5rgY7+ERqErlri4C+Eh+YTMX01G9S6Dzo+yWMl+/5OqfQnFNmf/eBPDEaZ4l4d4d"
        "WO9qQ7QLiVcHOVVqxavJyKGOFb6yK3LuA3JoP6CAYon4Y0b/81efe6e1Pa9gRjnaXQAUgkBDJh2KR9rB0M168vK/SiyVK/XyyO0w"
        "OGuQbIOsuQBCpgR5f4JgOjmWIK7vXq1LNB1O4fkh58Abu1aJZkTHOh/qhsnqSenaofIk/FgAqOvu44khskGQ4DJNf8K35+Clcv2J"
        "W3MqFNvRSYPy30/i+aYzSuTWI6pYQcrIdiHMK+R/A5SVAwY4EbkIF/yvNbCqNFzZ2k+LJb8JHN2QJ4XglQUxFDgdF5SiAA1hPq7y"
        "eDG2vZaIbf3p1FSUvUkhy+X7HLNfnLf7sF7sJM5eATsIsywLxqBTSamNiFD5IhMGOgxSni+azcew7QadgRWKJEHhBVWDcjwzjhhs"
        "IiASGxczxBWRPtaS/tpNQhOJcNi/w2gRtRpWinEjzirs5Z7VjKunTsdEyLoF9A980YvfdBhTY2H+/1Yzx6o7dCNMshefkqKxl0WW"
        "eORIew9z6iOANWOhFNZR7El/rbwfvCCeT5SZv7QChFjT0PHtf7Lu6gR2qXNJtE7nsBw6Dazi8CkF1XBYjk/mIvXO7+HEx9CQIhfm"
        "3k9cqRyNwpUgY2yiNe45R67z8cgsRu1zFOdeyNnhbDLysqvBR1XZPSnruS8FFyqubmVCUdGuMBqX+cLYlR3aZM9YSgW5BW79kXbT"
        "Pjl5CCO0FgosqGuxfgzH+3wb0XkurOZ99LMuDEh0gxf+O25Z9pSBvOZn+2TpSU+84DEfpNALzJWbjXr/nPPBrNuJKwIQMD4JgQQX"
        "bYM+4358aV+oOhC6Vw/rHMypB/QvNZiS2N0jgup0KVXPTH4a6WV/re5NW3muYuvS6BaZtCGyXIE5SnbF0p9/8/9YCzqrvmWhZAWj"
        "/NigRQ1H5LOwIBBHoePA8nnq/0IOfKqO8buuQReNGPLqQ/l0VHoeBYdpeGlwm0DV+oP7r4EpklC7hfoD1HP7zKCIjP+bYpcr0Ss+"
        "TTlON3YV2yneQIoeNTc7d5ogcGP+8oBw8+tbeWeUIddz0zlb3pvfx1Oo7NdJPKWvIceW8uTqgrWrAZTyhBGIXbGrxKOMWBrBaeTZ"
        "d3MrAQz+GTcEYygQ0kOfGHHxlTa6MI7KQ+Hp92hFxYbu0cR+E+Jr/daHzQn2bZgchLIP6yyXNrrd5GJnuJacb7Wy4bCRrDdb1xac"
        "636HWKvVUTQl0uyuhHmnhr6/3I/TRg+i/mgUmcTdSR0dWhmUrQzj5ly3qHiWKeIhnhoJBrXiBhfp1IitR7TyyLP3QjmsLA6VhS9V"
        "SPaCXBQB633EnNcUnvo+PICrgnGEu/TZvaAIgwaY8VR+qqWGXNybAGxQpsdeNJIgHNoTgZHVlo/IBZYLe+IwWommq8KtDEf3uyBm"
        "NPM7nd5Nwkit/GBwT25OYwTLFgLb49wf7p3i0DgMRTsJU3ASSyGD2jKkinPr2Wi13waZDA3UFYNjJYmhrqmcoBpA6yE2IbAM6fbY"
        "M/blAopVf41kwd/aUFSt16Ti36SFDO2UKDamH9c57A3OrSWY2F9QdOpTKtSbizjs1EPPzorrdqi4rUyspLDYcrE40XdBGVhn7CzD"
        "WAjfFCPosjdW/aoshhfxBDRORqxPR1H0dg4J/sVkiClABbUpumG1rGAVO5ntrgsQWvE2sun+pocMnivBDEb0Jo+6VRL5i2J8f1NV"
        "GP+4NRJYRQ46gO/xL+nBnA8OaERVIPT+n3/9xcRE2yCNXLBu6PmCAB5LWcYf1zFQU/JtwRXB7l6l7sUAvvDOcROU4Anny0P1eZtn"
        "fBSLdO1oRFYrNXOU0YdEThgCCeoeydj7m9d6iNri8ByxXo7xfK5RzG6Ap7Twk8tXNX5FKvpq/EqfWXGxqJL72sLGeqEUgJToWbK7"
        "o8FQ5gHKOVZnGWat4RimCn9tsbj9XAoMHbECz7juC4NFdEuRlo5ufXjWaxGnScxSHwxjLclUF1GWwly6AE0KjRnFVRq7PLpvCSUV"
        "JAW8PqrUFOz3GKTaFrJE/JcouifIUjsyUvkkbIsCLIrwcMY63mHHwe9e/sb4+2quosRjV4qQzoOy+gnH4r3GC13Gi5G3wF2MeT4E"
        "Llvc3q78hymrEhs105tZN7uTI1y+lNR6QMTNOcJ7DArt3JMHXARIi0mygVvMoFhkjWaak4E97I7gDSVsPVVAoV0H+A5qJBk1WVHZ"
        "JcOpsIyMWGeM1q5OXAR1GmW5YLVT6Dij9Wn2KCF/XVsB4pdICXyOQiMoJG5s80uaDAthsOyuXrt5+dJPP7p+Y35h/uYCo8IPuHj2"
        "gHENB3X+KEVdYrc4mDNt1pJlerB5+/Qiu5czNJU3gYEtwyVgA/kGKN2LcWmJIAQee/QGwL6gvi0fFe+ztVwCyqt3PCP3rmZ0LHTa"
        "/u1SDqQKoW+jGnmrKQaVyzi4620gxFHmW/9u/NiTHI5O/0UYSsUZ7bQLqMicWNBaPgSgMoSgutU5ealj67walCnx+Wx1VjrvjXpE"
        "chX8cSNbAXJdxSMCf17vb2W5/lhoNXvu7+Zmpn9f6ud3slEFyMhHTMPl+R6KwGm/Vxo0rF+uAk+ByQ4q9/R7YWjwcLW/dQueT7dq"
        "SUaZK26/aHVS6hNXM1U+nkmOSzc2QOd5Ea+WjGKBH6f4Hi5+Oxu28s5yxt1RKcBPVSwJbJHOwZGg1MCty5cuf7Rw89r16/MXuaCS"
        "1XKAmWFbRQO4uSd2edv98q9cuHb16vyFm/yd/pqWDrrtn7h67aPz12vmlfMf3nz/o0vnL1+xF69durRY74DSuQGjT+VbVIMPZw27"
        "ytZ+9Qnocgw7bYdrh2lv9eEQww3Lbp+Tu64aTb0zqMY7rzMc1FdBpAC6o/t8rFKG6jP1beL5SXSPNhjx8lC43SOG0XKlSRk2Ag6m"
        "kuhPsxGM8/t4t9Nbm4PNTbH5o9W8v8UJZqhvYv6/74Urrhh6N6R/Hy68Z8X4Lac+4wfqSskbImd44q8alW/LS+7/weW1l0ciujgz"
        "51tAemJ0+sSoyHsSsih6Lx2v3zw7xdccNMjnYnsmPfUZVeATYKxHOugXpMQ/dYAAlHT4mCw7dp3UyMPm7tjUQwpAybrcgolKCQbj"
        "zAzqwpYX9Ai+PcuB2axjFR0J/juRrA9nJYQXNg1uy5Ona6CYd7rYzgzL9hpougUyTJakxWbewQ/oSegXLSAWbwHXLUlxzM2hMYXb"
        "u+GGpe1I0filt93mrHLfT5zQw0VGJa/FFtHDuMPED8LGx5s8Ue/CjIMUDMf4mlRmpeEPu1k2SH84MxNHZm3NTthZ5+nPdKXHU2KO"
        "CjKV+FgAtU9JPqLFZ3SbQhDTFI6xOstKBLGAMqBGOIg7PTifsXnz5ePB5pbgFGFUeiQWgULNaMyDjBRqj4Qp75Ujh/YpH3QCU6hO"
        "O1KUzkuYyoVRFw9jVbRYP5KJMvqFi0xWR6x7JFSa/EGLJ3y4H2iTlnEvfTxapJKTlRSysZ9LDC4qR/TVyYbjEI9fFiTDt1SGnBNw"
        "cRzWAJ7f6uftioLs4vOs1ZR9BXsePsRQwROOs5JHZ6OeroBoPJR8YDdKFLFei2BC2adgZEQ+S+ZRZem7L59QnfL4xRLvvYklpiTQ"
        "mB6hrxabaGhlMa8ewmWNDDyXnI5UjR6Kgth8kAfXE0nB5b9pOKWaS1mj4yOqWCkQsxTgsPuM6qz/TVQm21TIWHprm780ThCjNsGf"
        "Ofwe42n25ct9up21NnJKQiKioQcD2ISdV19UxkugL3GfHfQsKRh9xxSHpQVO7TYgm/YTUVoPzHJhv2CGZBLFUFF69uB2cZSEAvob"
        "sB4chdk/hqrroOOsY7Q97hz/iFAzk7jrmacSkN6wTX4tEJjNi5w0rOlFTriQKKcgDk/hDKLEVzuVPHfwOlnccIFBSglq62htzAjO"
        "aEI8ylKptBYyutfgaLpEoje91iLR/oCerHTydZA5fy8+ER6uHaIUsv2U4hjlPkVueH1wDlGRTGFVdcOZh0XqPwXbIEcaXK0Z79sB"
        "TyKX5tpxGI8PxM70FIuLBpF/JaRRoap4MZZWvI5EAV8iDrOCTvtRVL7jxYlgnEvcMkHxUKtTw7qikgIrWlImkL568fLC9Svnfypm"
        "nHZc1o97Bk10m/eRF6eYXkNZNlU+CaX5UnsH6EkX+dXUP+kLXjCk9WM6DTjo54mfDPtJ+Ls6fmu71RwQWol9ACiWqujhPVduDP+W"
        "gmMk7eKzaPwOBH6K++OoVvYl8we4kfE//1p+cjvjKhu0eVFo4Hdp1FGxFOYldzcL55684HjS3Q+aaL286wqqnYif8Komdh9zTPB+"
        "LWjJSTCtURcOp1G3fhfLueG/0j78U4bnF6P5KQh9szuhSEFJb+TpWmLedMUKmvmQyg+gNHHIx0N8wjgyVEShZrs5GB25a/I0dU3f"
        "NBLXaTo5Z1wBGpRD3Zc+Pnv27JE/xA/Td+S98s8cNgX86ZUBHj8FDI8K96RSC0Q/t+SjZs44yCdcEyLdIfcwe9ADIFfsFqpUUaUK"
        "mMHtmUWqhecKDPzFILsTuLDitsxT7M6bqfi3b+YlDCgoTipwikEB1Jc7XJ+UjchSifTG+asLl29evnZVGNZoUh3SkfIoiwZd2mvs"
        "3WwS9FUlgE3Nl+5lFZW4Snoy7AOXkq6M1E+3WRUA6coISyxUXPbqFLBwYk97zhGyQ8H4BEeKHD5VcFR2iXHODoasfFENp7pYcigy"
        "GOujtbJho8OPRlxc/6mbIiYE33hEPeHWQH2s52CdAl4wdvJXORak+HF+GUSsPvJ5JwIf9if2rRwzUn7eH6GcD/8sZF3MJuyPDq+e"
        "IUhbJ/Bhx6ZNo/2gyb43JHo4LcrMCpFC00I40jd/ePnfdDyuusLfFUO6qqVAxS6attRIKLyjiR6UI3SdjkC4TgVUQms0XL2w2h+S"
        "+qAAW76qmhGsSDa8c0MaYfQqd265xolrbGlSPcOXlpkvBSzwEwFBd5loBxSs9hAp6ijjmjAo6hN1haeo36N+Z+205U7JdQrFLNsL"
        "h3N5ooKVzqhhYYZ3Es//DlgOcsAEGs5mUIVZTyhQfqmc+BkH6TXCiLtJEIqEnxhTY9gTIi3K57GBAGyEtYIn7uqbzWUMXO1RJBrG"
        "MryHMZ9kRBbNLm8tSH2ymDNvdOpwt0IHmCma4t8wJdKRY0XIH8yRh8z8lCO7lzHcBrRXWNccmbS73vBV12ePbQza8ABH3lGf3zmF"
        "8vlg9C78hbng+O/qaL377rH/F7sCEt4="
    ),
    "espd.js": (
        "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"
        "ZtJHfvHiv/fmpS6tzpruhcwtRsb4/wDs/M1u"
    ),
    "scenes.js": (
        "eNrcvXt3XNdxJ/q/PsURLGX6iI1mvwE0RHGJkixpLIq6ojyKgyDW6QeAFhvdze4GAZhBlkhafiwp1sjOGmclcRxn5ubetfLHQBQh"
        "QXyAaylfAPgK/iS3flW1X6dPg6T8mlwlBvvss89+79pVtX9VdfZsdPybkx8dHxw/OPmoEZ3cOLl58sHx/vGD40NK3acEeriPHx9Q"
        "yo2TW8cHJzej47vH+ycfnNw8PqSMd09uRbmTH1PKjZOPouPD6PjOyQeFGL9OfnJ87+RTfPCAijh+eHyPct2k/PTpEb36mAo6oozH"
        "X1IdB6j0+DZ9c0iV3Dj5JKI8n/EnN1BV4amz1Ni/54cjqg+571Jl9B5VUEuP9N0n/O4gj7S7aGNEhX9ONfmdKETH/0rJ6NtvP/g7"
        "ruvkp/gsoo7fRg40+TYVcXDyoS2Jst3Ooyf7PEz3kY9G4iOXQYt7iOpunHzIVRxEw2SUbI4b3AW8oowHx19ljTcnHNEjdemH1JkP"
        "ju/TgKFg++7g+C61/n/a56+437d5KHWUqc9oRnvQGp8dtzr9zriw2ZYR/Cf64g6NAQ1/RON7cPxl9PKli43UDN9GQQeUdoARpupp"
        "fVCDyy/PY87o6SaagYoxzNyH29wpHno05O1XL9TqNRkNav3xnQiDTXlvYJp58A5p4dzkyb5JQ4ic253m2UlnPLGtxkNh8/1xHm03"
        "g4zx5gWH6Uh/d6XbH8+3eoPWFftxLD3/H7y+PkLzXJ8OohxG+PhL+k3LmnpzC9NPOY6ohfekRyef0Hp+yCP0IQ/fJ7riUjMoDZNh"
        "+zK6jC4U1jqd9rKsL+T7jOb0Jmoyy/vo+Av0ivfLD6mFNC8oMrMdNAPoLdVxKIOG5fpDyolt+CN6T7vkqdagP55El19883J0Lvov"
        "493xpLM5v9XNR3OXO+uDTvTd1+fy0XwyHPY68/I2H40TGrRxZ9Rd+y/LWsDFS29eQgFb3fnNQX8wHiatTj56id4NesmYSnspGbeS"
        "djeJLtLrOSQMtkbdzih6s7NNj/YjKpGH/19PPqWeyDrC0tY1im0rG+t4vyGUghJkB947+Yg2H5GHfRoBrBoQHkq4TQ93hKh8yetA"
        "smNUc1//+/GnNCK01mjP7399Tyq5Q2URRbl38jMa9ENevRjTr2RptLubdtviKyJCB3Z9nPwtZ2UKxQuVaRxvTZ27fNRKRm1Xwh1v"
        "WnOWWIJoIWWt1x3mI95G92hRfBT1uzvdTpyP2kl/nYaPi8EG+YKHBQv0S97/P6anu/lIKQ86S339uWRES7++pwv956BaPh3jRaNk"
        "U/p0i1uPLWt3aq6zk7Qm9CtuCBU50v12EM7AIVMvDAEINy127AYh2IchpUdFppojNGDflPfF8UHhqc7OcDCaRLLc3nntlYuvYMVe"
        "fyqiEVnfmDSi61E/2ew0ornjX6HtJx/Tsmqu0/O3ivwfPa7x4xr/h0W3Nem0kZLUkk6zRik0tXgul8rF8tKczBQSSoulxXKJEpIW"
        "bdOJlJJ0uFBJKiOtmrQqXLJMjmSrtCooam2A73ij7eWp1clmEzlcq/8300nM/ikt1zq9ltfbnGJavlRq8bPX8qLXTCmlXVlohi1f"
        "W6svSTl+y7XuVMsnndGm3/B/ZRp2Xw6043uzGl9ZokqafuPLpaVOtewaX1wsV0t+44vF0mJxMWh8s7a21uqEja+UWs2pYa+WuGhp"
        "PJMnbjytn8koGQfr5R/kjMJWAaF8/HWDZ3/0K6VKtVLyOsALKb1u9BuvA8Wilux3oJg9+sNkGK4bj37ZlnfW6P8WbMtLRfyf3/J6"
        "s16rV1zL2/V2pVX3Wt5ZaPvjzEPfrizyrvBaXi7V2kktaHmrg2mbavmeEPZ5+5/yEELLlRNwb83J9FaZdnmuH0fnXoguT0bd/jo9"
        "FIZJ+/IkGU1yZTpJinOxOYY26FBB/tfy0Ua5yh/l6Ed0PnotalBydCYqleLo2ahUxk/7HZqK71r5aLiTjyYbeWISQFYosVYsUl+S"
        "Tfo52SggJ5d7PWoV9LP3nrkuufeiZ65fTCjXZrKTq+cj/j0abPXbueFOHO8NdygDFbX33nK0Z+puJ5PO21uovc0FtwuTwRuDVtLr"
        "vExvtM9zo635t79Lg3qdGta50k52aah7g/46Dz0e+lubdCK35CydbJjX0R518qm1rX5r0h30o9F6M7fR2YnRfK69TxUTvznuvN6f"
        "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"
        "NU09deX5p/8GTc18y1Q/pw3Ue7VebYEfW3XzfIUf51brzZR4td/qzjeatXXpzHrT9Iwfe712t17XZudXG92o2aDVF1668sqlK9Js"
        "rVtr1OSltF5r1ZrycbU2bzuzWlurzfNjo5c2al3brwWdg3a7XtPOzHXr82l9WrOXX/ru5edfkWabXTeYdq/RSKXZhXazlU7t9rMv"
        "PPWs9nqum3a1U2vzzXltfn19oVtvF76+hMm+dOVvqBfGh9ef4ccrz7/4Xffh9WeWpfr6SjpXW5OZaJkZavHjysJcu9HVgTaNMJVp"
        "CTSbCG93lEyBvO/WXfZUEEnCl96ziTN/4tDbJXRFyKoCLkqk1aFHnRD/e3Ob/Qs3+j3FNbktd94zz159/rsvVq+vCc7ObxlMfyz5"
        "wBVWTSgqAFiPHf4ZY8vQt456QQdk1Zypw0RNBLcYRXnkIrksnAF9sBjltXgKQpLGXQaZiFzFh+zz8y9f7VgkAMcai+/kfZmaivVX"
        "vkWuGeFjP6uouyKoBcfzKav/wMeDVZNXXuwEHU0af37nV02hRfc1PPSuzXamNMe1J/6fx3aoDm5efSQls2mYzJtRGDHMP8Llg3Bi"
        "56zEazHkTgr9MrlJOiF2P9buj4avEExDs3bIrpRhFVxCV/hoKmDTHU0Y8KOqhcm8/Ppz33sWvtOMcBO44C7S6dRra20mcFnBt/lu"
        "Y9V8A/9oBaU/giCbPsDN9FxC3+f7jlfgDf4IPIiCKg0lbK3N2yoNqVjxVcqU4abgv9Nr7MKtJKhypcYTuaINdNO6VgmL20fYIYKL"
        "aWqUe8JMyyeWxzD1Ga554qrDIBdcdfV6dz7uoVghMV7iYmLL0SH3kQMbq/6P2Y3dOeuhqMKX91hTXQFCmTvFEgjvPkwwVJcJQpIJ"
        "B2niNRzqE9knCs2KjXhccTQkkRsSou6HaOKYe/VeDuxv63J3f7AzKXmcZLAsryZPJs9pYoMowpAJlwLm4FWayRpIJ7Sayef6HH9q"
        "zrXiAMC3kxt9BHUwfZvP+9JJ2k1gdO51krk6rNnja518bXPzpjprCl4ZDK7R/R6aWyojACK+AMmw2YAibA5pRPRJixoPJHZp4wnc"
        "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"
        "haM2VrTGuz/WCD/iWSw/Z3G7v7o42d1cnFxYvzlErHTWwurP7lqLgqJEjgynVXu53moZQoR8qRZ3+ASWMprdFZz4OdkowN3S/NNv"
        "m96SfEBrmWVRODBYWjr1MfZPNWPPFn6AC695fJ/LuJMYug16Yk7FL7WZtUa5MEX8YLEuH2sziLymKwQZS/T8oLhLBoar38CJJsfz"
        "GiRZTlAv98nIemChPOFQaMVdNfwGv746/zKMOK+fO5u4Xe7IPro6WukN3ht159d7w8pKSTVwpUMhwtLZHdWiDe2D4Fp4JJQXQWXC"
        "6xeunT935b1rWVvC9Xa7XJuZKdfqrXK9Xi835WOzXp5ul+sN+a/aLNeq9XJtqip3yOeZVrkm12utZrnenJZrcn1mujyNy81yW8qQ"
        "PzXp2eaU/CAPlmvT1TKelhJb8j+5oVVuyuUpKaValh9r1emyvLw2LQ9VWY9meWpKLkl5DSmkPCUP1WrlVrVclxrJs20+3ZAf2/KG"
        "Rk0qPoMa1+TmhhSGNtSlhKrUQYqsy+jW0BBUeHqKd9dacp8cBtpyqVXTy7VWGZVvzciTDWs22iWVQkWqcr02w1KkYajRlPzB81Kr"
        "mvxFWTPlmSlUuNaWkqbLU+imelmqiJqyHvI/qXCzWcZrG1Pl6Rn2V11e05Tn6ux3NrxRnppBP9al5XLTtDwmrUNL5EKtiWekiBnt"
        "CXkZao1f2PRWeUbejXe0MRLN8jSaI/9DjWREtLroHbkqP6MovB9dJFWXnsakaMyU23KLdIUMg/yEYZA/Uq+6VGwG5UmxLXmvPFYv"
        "y5BJi3RE2jqw1TZHX762ZFY1OB0wTigTXYMi6/Uap04VU1AqNsN5VW81tNE1vEI6UQqe5vjKj+wMqTL6E12EEvFojZ0o5dZxARO2"
        "yokqb5hCX1RZjSmOKOexjoX8T27EzMYSqJWnp3UYMKLoY51aDTSlXq3yXum2ts7m2gx7sNaSjzLlGjMc1zqGQRqCPsAk4QjX5C8m"
        "/jSmdIOTArMHEwNLABOnOqNTUOqJ4cE1DFgNtW+x2zFAdSyR2lQDY8oJO80phzGTCmPtSJNqMmQzbY4+Zr9MlKpWuNrm9EIHNzl3"
        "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"
        "K3pe"
    ),
    "encoder.js": (
        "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"
        "LxO+TPgy4cuEL9dc22XiVIhTIU6FOBXiVIhTIU6FbVQIXyV8lfBVwlcJXyV8lfBVwlcJX6Pka8SqFV3bNWLWiFkjZo2YNWLWiNkg"
        "ZoOYDbbXIFaDWA1iNYjVIFaDWE21FWI1idUkVjPWd5OYTWI2idkkZouYLWK2iNkiZovttYjVIlaLWC1itdUGidUmVptYbWK1idWu"
        "urbbxGwTM6TdhsQPiR8SPyR+SPyQ+CFbDYkbErejNk/cDnE7xO0Qt0PcDnE7cdsd4ncaMvTTvsQ6sTm+JHCeQ/1SZdqXKAAMZZ4v"
        "Uc9xwqNYL1JMfEnai1j/ESQepZTyH+pLrP8oJB6loCM87/qpnkM9jHqOtF9JexH1B+pj1GeoR1Ffoj4m7UXU08T+I/E3sV2rTtVz"
        "qI5e6l2+2a/8PR7F+RLi/IM9ivMlxPmOHiX4jn7F+RLnW/6RfsX5Eudb/pF+xfkS51tm/cp38yj/D18S7nBqqi7lrXcvXbp+7cLF"
        "K2+8w+RIE7SMzZcyNn3JONezZydnOtuKp0b7SaKJHbgHki6fPm0XPJDVTiXOmLhp7rzs1w3m2Ctbkl71wr58O9KzmbLZyprTZ051"
        "NvutqDvom+Zmt9deFtyRpxmd5mdmz6dz1M6Bdmp2nS9rah+Uyj7bOznzRtWS4PdCwZZqcS038YWyzmBoPFT0pCS/JF9n5bssDwsL"
        "2moKpkss+TpL7lZ6ZtHkV6WAsLbXwvDKzdVVAW0tLCypBFi2sMDS3pLZI9mWOYu2wAUKhmG0OexbMtoT0euejRJvUZHt1pV6Wkqq"
        "WOl3u7U8WyGalYrGDMYFh9GYwVBb8NEm5hRYjdIVVrc7gz0znQfohpqutOpSE6YW7VZ0NeyI8i95m6I3HwLwNv0Xhy1vyz9TNC8O"
        "zV//8te/mI63kzG7KB+MPC/YWcj7m/9750y+HBftStGWFnFro+XlQC1/5uuP/hDI7OpPuhCV3oSR6YvO1rmYe+HCD0VhdgbzXkc4"
        "6/SibKtuSgb7SezLF5b5x7rIVnXLtDIJm95GLRexmHxglyDcdu7U2qCdhDkx2cUK4WJlc/XFIb63VrGoYVf1uGanAkztVYrEr7+z"
        "fOHKGy4vkE5gBi1hPluoVnKFWhXhRV5y5VI5qJX5kq+UqpVSOafpQi5bqZbKtWKNYSRbKubzNcbsbCBwtVqhkszR4/aklUu9QSMq"
        "Fzlcsp3h4JaMPzHAG9FaXfpv9jLGuy6DRrRw3uTNGRnq0qeb5vx5U1g1p42+vWoqeKn6/pK6CvRAl02SNfB9UU97ZSCuQT4XRvL9"
        "9Z3/4nNltGrXO53sD6a9Q6PRr3rtjBlkzCjtENo56YGlmddHs2BAuh3Er4FwxqJCXFRg0VJCpxhXFR10KS4quaJyXFR2RZW4qDJD"
        "MyJvOalBqIgq+raob2Q2jzpx8FFZ3xb1jZwHqBM1RyV9W9Q3dqGAOgkSUVHfpK7onFyUR7MRmo0KaKigr4v2FQ1HaDgK8Broq9QG"
        "oABRsoT4+bwti8Vi6xZdnfb0Noh6IAakgi+gYo25Sj5XrlRTNIKEBrpwO1VVTlct2irblyLIlpYc8yW8lpcc82W8VlLMlJQZ5TJQ"
        "ZgrVoFwtFJFl3gZWPD6kVjt7W6R7G/JMDTJWBq6SgsznT3bOCYHcVQCOZlTwFXSmkPSz5Pp5W0UQJFWFdNXiVJUthtpuF5PiSoIB"
        "FaJqT4cfNxTiPTPTMR6SyHmLmnA/g82I9LZ09XVz1W3v6tb8Az1BMGfJdvJgSWjHa/fWo00PXfHA1Z2q18mgGfnQ4RvH1V2Nq7sS"
        "V8tFfC+cA1cc8IKzK77NLiCnuU9T2FEKO0KhKl+Ixw5bok0V2PjP7Rwhq/kMa3NpGpoTyJdycRNEnFRuQsIdievmdOI45TUW9vh/"
        "GJB42kElzxMMc8Ll5GMXAGazrTiIaQyhCG1el5akRFmvM5URwdg36Zy9TfOaeOi6ebsRrWXf+cnVa/nrgU+x27wo7erFIPypJGhL"
        "RbClYtwSCUwnQJtav6n1m0mKpH5n5LKqKaSUdgVp1xGdgjmpvxjGCNkFCH8XwQUbA1AC+8d0wYNH2ZHyPIb5pqv78WVfApWkECeB"
        "dx3w1glgxzz0vmXb24TuPeQyUoBkBiMO8EWFTiVvggaLmKO0S41RRK1ZnX2DQtxoORmUO74dQDmBSjVpnBH+Ob0Q/LK9EGt5G8bL"
        "c6Mz56f3emf3d+Eb4s1f0VcrvO6OHNTnHK4JSiV/ruEKuX50rdHshR7wuXkJ29kQMVAHtxo7nqQq+tzte9xY4NtwsNlvexu+7yee"
        "FqaGwwelnBh8KZfLiT42xO6DHHw+tLyxlOgFLUoD6x60J8NkboMBZuN86/QGg6HAQtHw1zlahwiKLDhh/9fM3m18vIeHA832V59K"
        "9kQlFgIq8WV7XthY8GJPfWT+OWOWmxns41snEh9aeTQ+0m17exoKG8w8Z/UlU8uH4+OMHivBFsIH2ER4yCT30M+eks7I5C11+MAy"
        "qzrUUwncKhCjj0+aPWQAuDN7AutgznmCuVp3293DG5iI40Rl2nE1tzGythHFfCaTGdNcQ9FaumhmqFhheoJ8GuCnGTStJ7N0e/Dl"
        "K/NGV8Z8+9JVl08NTswWm9apNeHVmmt4mDNfbFq31oRfa27jIe0yv8FDxjCxve/G40RMdQ0TzwxaVxe1Gzuub46J76e8qtLFlNYb"
        "gQ7UEDewbRvYcT7Xh9eT9GEo8FDmSlcS3xvxCzyqFDTTBcGqzrNjv72Ual1UtJJbXWFcldlJrSZAQwGSpKyKlOYGn/N5pJxNMBNU"
        "Z9HzFn1R4MrVSkEmOAGpLCLZK+SDcjGfq8a0kHU1Z2kEMQulGLWYrwo5oUZUlOSqeSFXZN6XIrF3avqbklexdsyggwbSIj+RBCWU"
        "Bohw5eLSFMG92YUBPZDc3MYoyYj+wk6dg4PLBKdavcZoZC52o58Ou1E4TIbZcLMViTvrI/hEa91RtrnZOblI0peQwtq+mg2fG61W"
        "6g1rHvoKtpq7kbhy18GupJcWHTn++bilrM4jk8jXb55sfAZYxBwIO/1mVgJRXOkYtOw33TqKK1zR9hcWoNCmW1YBmyOvgfZT+mlC"
        "P1KouNoTpbe+GXnxCgyw4qQRe6kf6RaoPbpsT6KJk+UZmclvx4+WTG7n0iV7/gcR9zlWDPREJSqwLp9wrfL14uezZ7XVn3MRaCnV"
        "PYhebERqtXR7rdsLLSYrzzNldtbmepkmfl7caQphETN1mbTndjodZ3hT4rBl0KwQOneOkGmR5fxpPFIVNpK0KNXNV4WVPDoYw/oY"
        "1k5Nnd7maM2DvGNLUhg+QimK7VUxpYurffVT04WiSLegeayKwjmj1FFt1RsHjTVJtWybHUjgf80UMN3WxLF3uxB4yImRayxuSZYh"
        "cHUkYaeSKc6tBg60ets40J8x641dCSZtVcj20MoL8luKX29RfO7NsyhuCMgoYgCspjDmwqgG07RGDs5P1g/baxGz2N4oY3CQN2JP"
        "V1AAsRZhcyjPZrNRVpde+Yily1W7nqOnxnFqKjnFhhPhT6ZPDuJYaD01uucmBnOOsiV5wQZ4XUlljD/R9eoNCdRTpVzN3vBTCy7d"
        "PuYwG5Fme9rLk4m0uF+ra6xmbaUTy3luVuzpHPucgG0PrReLHa4XJ5XFHHY/POQna9Rh3p9S9YwdYAPBTm/f+dFlgUuZUm4nlCx4"
        "xe0d2Z2lWvw8fawhn/rMuTNX3790+RIWCmcJt5sZbjSKmlOS0dNrwr0u9m1EGqV9kv1boIzI/io7O9VWC52oilxp0fhWq5WU0JZs"
        "xyUFe0Air/0I3LOerLDPq7HALuUy9vKIyX/16YleYrdnRfgW+/dUSPGauS3VZi7MlKoc42X0BDbvtk3m9RO7PyuuA7k094VUl7ij"
        "l/TgndioxMTasPzkeMrt29bMLvfjxHd20t7ULY2BzTWZajI1lpc5SamN6BJsTGEJexQZl37Mhg+MQhlPKy27pgCG2kBHwVvZdmtZ"
        "CvF9BdsJcXnDljdaV06sBcxbY4kTA6lTm8LCinRdU7PUFBBjkcsxfSwBRCv9VX8pzr6sn+t2kB0Icm5VHDgkutJadXzYVwewNI3K"
        "rSP4Pg9U4uAm4xTxp93KcoOn3acY4IPxPBUn2xK7HTgY0ZChz4tYc3jV2DgGSJbUyXIGBUuppZThZn/uYspN3aaaFuDMXGFL+3dz"
        "NUkwwdz3tiBrIYxtKYGMuv3NMJFfnFOgafFZJUDbzjRs37Evvwpls/d8w0qEICzqrtneDCuJSLdkFDHGAtpFnH7C4UxLo6SZ0ap/"
        "AsxFY3mYlmsi1i2Z1KUQZwS6l9KaVPkneprqphuqb/zo4lRiLig2bflm716L8S8n6TzqJeEd9bqtEN5G3vt2cWH2lkjqCpveuEuu"
        "rKXOa8/cF/ljfEUPF+7cMb5HPL53wIn/zNW91FU6Xt5z9/PqM3fSTE+XB2b3cqs9buVUewuVbLI4MnXjAcsb3CnOB1jUr744hJVh"
        "d5ks2wt3AqCZBp6+/uh3eTDwgTsMaaaFoCzFt77I2TMutj7hzmTq8oUi3kldeE0uaujrfS7HYklDF2SPuE1nF3YPeIXqd7MKOZCU"
        "tLdQ9G0PeNJfkqIXnxWzdrll/NjukiaaE8qcEaCJoFSqJxfMjpFQHXLxTnFnDoYae/WP96PAWybdqk5J4ruvT0yV18xwC8HS49F1"
        "d+uAwrnH64H2Bk9sNO5qLok/tavTaYQZFfjuWL+93cjLLN/+Ikteb1XFG7CYO7klxYJZ39HrIM6S3PVCU8p9fef3VV7VSK4l4qpG"
        "yuriKztcWceO8a8FyR5tAP+82ZVJ2dwv8jN3P3iiN3Xr055mSN2VODm86kyNkwK9eTQ9lrlvnB7O9oYh7hh+aa/A3uUdCbTxEJvX"
        "h1iOy9qkfvmNH1574yr2ulLZ9sz2bVAqu/1bzXiTNBtHHra4yJZaKu1xqlfIi3MVyxQ/qgVwtjm+6WIOtpncPi/vStJzCJtX37x4"
        "YimUKjh5Gzc9IA5O3hL2524Hz04kkju73vrOzL5S6rzG+o6dNOFVsp042VnfWekiIbCyXOG7jZx45srWTD3LpmGCOTCBwqTWcNZ3"
        "5nh4exUy5b9PMU9r9LcaiJj9zV5P5iHRjn1eYvXGZriJczA/FnV3R2F2GI4GvS2ZktnDPHOueMb3aqcWlOuupZnbeMypraElV2bP"
        "4QAiXn/AVbNcYF/fvnD1zcs/ZFmtsuQm1q1e49Y6J9YZ0xtI3t+dXn5HWbKo2c3oVOxUY7Tbb83OFcWm59zKT+7gaxbMy7PneIGF"
        "t+jPmY7MYEO9kQ+Q6cNE3J9fD4diMrca/VaY7Q+2NZwjMVAcsX5aY8rSZpavlBU/PmQkDDsSI97LV1OLk/x1O53EFHo+KbtWbjc9"
        "Z26JTV2dVD+aMbNXu45wl97eSI/X8fWGNZkRHoULlbS3sUG9nJiUb7BLe0ZYClMLfd+zFvPzn1vbyW5329Ga+Z6IajtVuhZ2b6xF"
        "LF5LTS5iw5au/6jTGbWGYdhfZqmn3XaQtHlL7EYYLUvSGu5E3itB+5UMstNur3c1bLQvDUMZDv2ot1s30VCGxZ6fXoMSMsjtLt9q"
        "3Ahfb0QNynz6jRpYhrWG7XmK0AmZpTpPdDNqbGw3upGxX7YDU5dtxZqj3fWwbl7pghHeknuFqxvYdKuL6HXLSbriZxvJz0V4amV7"
        "1tLeW8cavDYjbHlYIeEPSWCaoMvvHKxMUDW9j8fLeRkMr74KEm496XwymKRiQ945nORZaZ5NHMG0TW9gzHGwe6kNtA23gtYb3PBS"
        "zZxJMXE65T18bLPd9HUQyycz+aVT0+uZqb669J7MyaQmts+ma+lsqnc+pZFi8gRXzRhSOETr0gLOTuV4nDmbKye32OJfNnC/cfG5"
        "3hOyYY+cqG6aS9zi3Og7tWlXuJ96juw1qVjOFq4oK3A5Kc5eS4FJCMaLTht8WwjSo7DXya4PRtHb4WgkFmXdJdrBT4zUT3o5rJnm"
        "kp8eQZawAvDVeBoS39PHD5mYPg5eeu7AwuSBzzb1ZzHuucw7udipxyxcyoR7kriO9Fudadhs9hQXe2UcDDpKDK7iFZnqh51uP2y/"
        "olbGrg36t7RjCCfvm7aMXLhym9DY6bcUZvWHBkAopoOZ7CiMrnVvhQOsJBNtrsDqJJwVt7+HU5UxvXi/3U1xXfjldzZaC/uWrA1W"
        "QJWR22pErTXPC79FixkTDoeDYd28I+ro3wDOnh3s0Mf/AZpwRyc="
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
