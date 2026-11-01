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
        "eNrtvft2HNeVN/a/nqKIkf11iY1mo3Eh1RDFJVG0ybEoKqQcxsGHiH0pAC02ujvdDQIwjCyRtGQ51Jgjxyv2529sx/YsT1b8RyCK"
        "MCFeoLU0LwC8gp8k+7f3Preq6gZESZlkJZox0VV16pxT++yz72fvU6eigz8efniwe/Ds8F41Orx9eOfw/YOdg2cHe3R3h27QxVP8"
        "eJ/u3D68e7B7eCc6eHywc/j+4Z2DPWr4+PBuVDj8Gd25fXgvOtiLDh4evl+K8evwo4Mnh5/ghWfUxcEXB0+o1R1qT6/u06OPqaN9"
        "anjwiMbYxaAHD+idPRrk9uH9iNp8yq/cxlClF07RZH/DF/s0Hlo/psHoOYagme7rs/v8bLeIe48xx4g6/4xG8j+iFB38iW7j2/7+"
        "/q94rMOf47WIPvwBWmDKD6iL3cMPbE/U7EERX7LDYHqKdgSJe66BdvcFhrt9+AEPsRv1av3a6qDKn4BH1HD34PM8ePONfbqkT/op"
        "fcz7B08JYOjYPts9eEyz/7O9/py/+wGDUqFM34xpNLuNwalBI+kkg9JqUyD4L/TGQ4IBgT8i+O4ePIreuHK5mlrhB+hol+7tAsI0"
        "POEHTbjyxiTWjK7uYBoYGGDmb3jAH8Wgx0Sufv/12blZgQbN/uBhBGBT29tYZgbeHiHOHV7sOwRCtFxP6qeGyWBoZ42L0up7g1gm"
        "/78yitzDCG5au1EBQDp4RL8JM2lCd7GC1GKfBnkikzq8Tyj5BX/kBwyB+4o0qUXAWv5Mv/xRdA2zKC0lSXNeUATtPqVluYORDIbu"
        "H/wNq88o/1OaIYEWXebOg4CID6Ux9uS7gXE/pZbYSR/Sc0L0FxrdzmAYXXvtrWvR2eg/DTYHw2R1cq1VjCauJcvdJPrhpYliNFnr"
        "9drJpDwtRoNaZzA5SPqtpf80rx1cvvLWFXSw1ppc7Xa6g16tkRSj8/Ss264NqLfztUGj1mzVosv0eAI3umv9VtKP3krW6dK+RD0y"
        "+P90+Al9iaACsFPRDDtP9sbBDiHS3eidtyaxRxghnhBULr156eWZM3MAyCPeJ7v4+RkB6p7A8BFjOi0d7yDqTXYgPafNR0930A3d"
        "BOGhGw/o4qEQlUfAKW2OJSl8+deDT6hzwjUaYOfLJzLDh9QXUZQnh7+g0fYYe7EgnwteNVurdtviLSJCuxa5Dv+JmzKFYkRlGscT"
        "1oUvRo1av+l6eOjhRMESSxAt3Flqt3rFiLfRE8Koe1GntdFKaCLJRq/bH0aydu9cvHD5ApZ/64WIWiyvDKvRVtSprSbVaOLgd+jt"
        "8GNao/oyXf9Dmf+jyyW+XOL/sIJrw6SJO7XTtaR+hu7Qp+J6KqlUKrjGzPnG3NTLUwndqDUI54fSS106lVsV3JtpNCrc81IXjRhF"
        "t4s0xdpqPen7U/w/mUjg08dMUwdw0zwzt8R3dJqV+lSDr+00a1MVb07SS7NyuhZOc2lpriYDpaY5TPqr/iz/xFv9qZDugyejZjrd"
        "pB4Tf6ZTSy8nM95My3OVufKSN9PyzNTpci2Yaf3M0lKjEc50errR8ADKW5ZnSmgw7NcGwbL/VkgvtgqIx/GXH9c+XKf5P2+2lTL+"
        "LwVXfcebbbmsPafh2qv1wuX39qCd5lIlWUrm7DSn+D9/mnP1udNz3jSbLzdnGqe9aSYzTVrtYJqN8vTLlXo4zaml2aXamcw0t4WM"
        "Tdr/lOkJ5VLW5Z4aOvx2hbZhoRNHZ1+Nrg37rc4yXZR6tea1Ya0/LFSIbpYnYkN0V4iEov3FYrRSmeGXCvQjOhddjKp0OzoZTU3F"
        "0XeiqQp+2vcwVbzXKEa9jWI0XCkSN8S+p5uz5TJ9S22Vfg5XSmjJ/W5FjZK+duPFLWm9Hb24dblGrVZrG4W5YsS/+921TrPQ24jj"
        "7d4GNaCutm/MR9tm7GZtmFxdw+hN7rhZGnbf7DZq7eQNeqLfPNFfm7z6QwLqFk0sudmsbRKo293OMtaLLzprq8R/GsI5hivmcbRN"
        "H/nC0lqnMWx1O1F/uV5YSTZiTJ9H79DAJCANkkudIZ6UBu1WIylMxcVoai6ej/rJcK3fiRY60auv0p0irQV+nYmj70aV2dkidcA/"
        "FumL9INojBo+h3ojxOBvuoF7hRe3zPCl97qtTmGiOBFvF1/cqm3HN+ZfOPXSS9HBX4SbREzx/wZZKaqB5tejAiBdZjpfo7nxj3pc"
        "FZlrX0XAXbDDO8xhnolU8IDlRJZNRQTZJ1EFWxhCrAitLDscfMbixUN0wsST0JL4xwMjSmHzC+/ZOfwFJvgFsxD0cC8uRS+dcjBe"
        "bW0UaIp1wqOYOYiAZYPmj++vEWg39XedFicyML7xDy9ubRDq9AqFW8WoxYDzMOgWYWxhc6G1GE1Gt+LoJeqdMEXxg9YqsykMlAnI"
        "BN7tFwTC/zttuvdVWiYGDsr7mGUkgdIORPA9EopYsBZB8y4L509JpeAt+1OGztOq35IZL6SQz6F46AgqV5LQCIHuKWQAEkoiEhK+"
        "wEsgT1jsL5+E8Gsk7XahARRtJ8NoHcs+Tzu0T9uTAdlYibpL9IVTlemZ2bnTZ16eiLmV3XnrRLNKq0ltsNZP3kk2hoXGSlxabzWH"
        "Kw6h1x2+dmr9fnedt/8KA50GOHv2bDRRnYh+8hN7VQquoon54PXr/L68HoxNvejgtGRTpRl/NzZby63h4DoegvQMqb2PMQ1MSqFB"
        "Gw1XOhjdAOI4+NBFBkLS3Xp00rzG33cOHVWpbw/z1h16/MVbUqA5pK8HLJjR/nnMO+d+tFFWTepTWsFHTMGx8iwngpDvRZu0BN12"
        "t18guRmjstj9odncBu12SJX6JXYko8gOoRkjhI9Cd0PcaPZr628w1AzAijSboh3vK4MPu3KD4dcoobvX2q1l0MQJ8LOkP4EnC6US"
        "P1skgt+/UGusFAiSZodiPDOiGyILagyw1Gq3rw032wkm5oHHf64IGzCPDdr669GpqALSoa03sK7c87ZPRDaIOuB7zHp+Yldoh2Vw"
        "WaHD+0VVyFgWZgH5fdm9ubtfVXi3/0Vbhr6vtDBSQwY08rtRYzNctnptkHyPPpfWrLHprxG4amq/MDu33+NBobEJCrhaqjWGa7X2"
        "67hHpO/17sZr0FeH9OE5z95I+GHM0HNg+S1/EumK+XB4yqhFGrKDBqv0jHmxkDFF0t2ISM51ZiG4CwWVddCP5MnbGyEkllrDtzcc"
        "7uLdorTLEztkQLpaqrUHiQAOQgc6mEID9woDzaGhvnkun8ZUU0Dnu0Kl0rD3RZlVYic6V75eandpUWkiRNoYCqfcO1M0sZj+czD/"
        "I2tmD8Qate/MLY9hj/D2vNCSPGBeF5vFSJaUYsTrfeKlAah91Gu3OglAu7BoaAHuYOtPpMjpepcUTCWopUGv3SIsjYi/Bnsfa8Yd"
        "nIM8iF+QBvHq9g2CN37Ixm0tRQVu+N3vplfBMIpXzWRlkqXe2mCF3yH+pZPk/qLtKCG8MPeGTA1ecEPE2ffd6vIjXh0nHWLfXE0a"
        "jF8bTFWJlxKKGbpaqifLrc7btMYFwbeSe8WnV3FAvjbDy/XwciVG/4ImoX5gzVxVa7IRGxPsIMKTVLVni6M1mrFgl4tknn4Bk8qv"
        "PDNWnn3qGavQd0kQhS3hGZNSVVaImHLPuyw9PRhp96qq3cPYzZ6IYOTN9gGPeM+bahFmj6csUj1ikxRvn9+r1cX/JGNEDDtj2dU1"
        "Y9pE49Iuwpw+MHLwp2yHEaPqM292bDni/eYLiJCGbQMxQtn1UYIo1PMpM3TYUI1xWReFFkk2qNpanMDXTmqdwoC3KKHxTLkM1Dea"
        "BzFfFXKJnJ2j3RmX+kmvXSMt5dR/Hpw8tVyENEaycL+1WogXVYEpc29OBIa4J3D8HX3Qnk9ZaOqdUWygsUK60UK5VCIN9GQ0rLXa"
        "ecQ/pEqfe1QpasQZ+n+e0J53GHdueAD3DeIjW43pUReyHW3AFrgkGpfaSWdZaPT6SovkiAK1eYUahLRotdWEOErPTuJlaLqsvjkC"
        "lJaP0bcDXKvpAKefbUjTK2eVNvHkqOW8kCCeI8adlGG2PULTdTzgTw5lPI3BYbQl/QGA5x3+YrXAir/869/f/4tqDml8IpGv1Ru0"
        "fpyMJv4g/IJ2zPrmX8gDyyDz0fpFA8drGXTgIoSmg0WPvKZgOnLdJ+g7fF2N8fgC0UVAnh/mQu95OWgx//6bzAw9mlEQLwQU6ydM"
        "1sRp4oGeENuy9H23Xt6k9iLe+X9jRw07lVhpsNL/wdPc5QPbFrTMSElvKs9++WV/MZdERqL1yqpf6TV0K9ddGx7B/Vm9Ut7vIUuO"
        "CADcOYGmMZsOW521ZP55ZQN8DYkChvszX3e98sbyOfwWPiRPQqAP0cZKKk5wzzxLM+88LEaDxSIbhnxhbgQCx6qORG4aKczvONy2"
        "bRmqZ4M94jUzrTyo1vtJ7abcl2/yxaCM1JOCCD3zcMf/KHPbEgC8KTRWhDB56joMSAvuAhdo9rZ/In/mQwg/fBgpXaCXfO3sidkp"
        "lpkSV1/YEryHLVKke1Vvub/txWjy1XCfCTlw+383Wqfd+QdiSMbNpb4yaczvfYGn7CD5hWzPkFG1a5s0VbsPV1gUHPSSxkCQx5BC"
        "3IHiSspyQXfgoCT7hE1ZA09LNqoLSaSq7gxKnvZiO92KQE2LIqJWA4IgfctksIoE4vZK1Zcn0TmbWioxjKyiHxtbT73dbdy8CGJR"
        "bxej5VqPZ1dvk0jRXKN1LKyw4U5U+xWiwPWSiNCKFC/hBu4XWrSZ6X3avmWaQxlW1jFLWvQEC1kPZ5jcVZL84PAek+PaLeK3F6t4"
        "Q5XUiO35UK9BsHcMPS2KFZLlQO7hC2fIgwjLNBdS2741V7L37lnGZEmb+3VAZuCttUxD11xhZSSTejsgkjcJoFPz9OdVkldKs/g1"
        "iV/lWUNo6pBtRqOUjyoFs/q9jaq3WSuCNrQCN2ldY0NLsGllUd2KEqmXyXt0w5NHMHlPGPTdEASzj/2tot7N9w8/QBzAAxZiH4ll"
        "bHM+2hDzJpvIWCIWAxn9KNTYjNROloaEHM40QhIGm5UQocHOWd6LO5nX+7wnRljHZBZZu1i4goCGqHAEE1pNY9fCnCaMOudbvLgF"
        "QEW7wdq56qGZC9Cm603Ynqjb+WBX1+2uroe7OjR81UtMysy7Vstug83qdovFvWLMYe3QGpbSLmWXrsDCwz8ZScql6QrhiEwVj4UZ"
        "BrayTYsH09XyabMkU9VypVqezhVNllaH77RWk4LSwICdlAOjyMkBrMXl2DPLrJjW0mJAE56eK4N6rKaffIefUIM5PIZShHtzZW/y"
        "KyJMrGxXX9x6u1JYjfXHRswyBT1a9e7YL/3yr0H8z+HPcPnlkyI9mI3EFxupprtz8FAeTFOzzE1CSgnV2JHrGeiPz0pBOxX4mN+w"
        "pvWQI4yeykBPWKi/LZoTvfZwpERYW+5eXSusDtKWQw9m/jKsKuwZfvSf5e6rpCtNWSl+IgcSE35TAr71zQCcWfjcGLm6q7J4pjuS"
        "PyM4JF13K9shVL2ummFXjNkzPuI22QcxRRgw4ZZhQla9uZ1ZiBt5xhUTNMYC/r4NCsp6YC+++9aVy5ANJ6jfB6zJU5+ImAK1ROCK"
        "9IVf3GKH70E42dOn4Ff3oAtwmy+YN8mbHym3kqvb7Cbi31AqguuHTGXtm7gGf7PX++y7e5aa3eK8/YrvX3hrxFeIKUnmxrB84N15"
        "YK0BekfMPuhdzOLuG6ntJxJt4vrDDL13PzLOSHvnNm+Lj9lsYsdkv6J3j5beg4DX0kLBu5cDCX1qoXH50lu6qlvRbNWtiWI4SYaI"
        "b5gqV0NAh48r+viBD/FUk9ncJjmjOX845iZr5c+NcSk1Ib6XMwu5P5tzP7KdufF6tf7wytIbtU32WWvMAG3XGd5ez8S+iM2Fm1MV"
        "3MWMzZbju6e5LW27w/u4N8FSg9mXRjQkminWOoMtLFnckVhN3QaR/+aXT6q+8/Ri9XJ6tx7ejmxE5r70cPiLaDBMeh5so8Ks5W2z"
        "xBLxwSYwa59deA9grqPBiTnol52SjxltY+mt9GuDBIEWl4sy4Nlotih9B+4KyIeWVgvHvkwEDa/AiY2/RSaeFx3pBXWbYyPgqnh/"
        "V3htxJD1HSKGwszV/wpPTeqxs/OQdNmqtfm5WVvx4JZ5yUQsfqYRXVhOeSrrrI8fiuiNx521dttj6Wq0s33z53/3u9EJHZcfEJ8m"
        "bd+iGe4xi1ZN132yYzf29RgmzxtMfiB97lNHTI8XVjiIZXH7xS3MobDCPN7vjJbacpsQ4Wih0QvtsQWGXdAR7mT6mvYYYahJkOrx"
        "Ffp6JejpxS0lQwuri9vH68bzx5yNZG4zs7wjU1sKa6WEZGGuDNegb5u7oRtRbTD01wCcxwLMBcpjJpPlqMytVKL5zIQsmjhG50jM"
        "cthrF77PnKlWbzQTBHhN1BHHQ9fNZFl+NJrLcn9JbjSa9keyZNqYpu4OWi3Oh659WrKmxBjTdO6Dx3A4qEhCHNiNoF7n/YECI4LS"
        "z3XFU1+4AwNVd2kp5eTPhHMefhAVsH9MWPJulFa9UlrpIFlmXz+Ui2bokBoWo26niFF9mXAZxjIW/qEubpTh24f9GgIUXU/p9Trh"
        "g97bRJtN12ZzVa9X9HrKXtt3bvIo9NMT/rocdrZRozdojht1JgcLC3JjsRjRL+rkJq6oo5t8p45f4R3b2j07qc/c+7iz6Ma+lcjY"
        "AA+Gs2PzDX53Q9+t2d7MnbodG63r+mwy/Uzv1NJj0woNNEw2impVwKFAYD8ZLQO0DPLJaJkwaDn1bNV71kw9m3LPREes4hsLHOZh"
        "39d36/psKudZ4r23avrWZw3vvdQzaIkpB/ACAiuJuQ0Hi1BSr9TfSxrDEmny/VYyKAAIKWdwuwWWRPt6oblYanUa7bUmNUQvntni"
        "BFqBWTAWp+zGgcqMhucI4YmoUVvTIuWLjTA/p7kvQBnvAZtEgWeDVYPV63e6BXmogQDdW96t2CrtjXZ3kPj9y6TkajuXAD7WsC/R"
        "CNhrGLpcYadgCwWNJbaC68WIhIjVZDWuRiKWZE+TROr8tUdPYFDrmZjv9HGQgneIhJ23u+yJFHvcU/a97rIcpfadfRu7wdoS/LuH"
        "9wgPaLo0LTsKZDBmnt5xEy9MkR0aD3UqcBdLTCuOXXzI7mKEnotJB8IdS2bojB3bYKhmIHaXZoxS3rkIVSDsEZ6nJAVmhpPY+l7S"
        "b3WbhZ4EYPEUHxvVjyMihYbfdx6a4HSR52AOuj/YqyL8pKzLFaWVeETls+Ytw3IX9mTFxcoMy/Y3E4StrlRmiFcNN3sIXK53u226"
        "atfqSZsuqaEiElRKYmuEIf21BNtT+zr/5pXzP3j32g8u8WGNBcJLtVMhYLneAhu04dvsyf8iw48nhMjoISHuA//RLIv600x1kNCg"
        "zYGb7iBpEx3wJnzwRwcH9Bx1e2Bk6HZhol7rq4qpgaP0VaCuExKhw8qgmxU/kXMhwE3SkBYXFQbck0R++9NDHPFIUCLUARsihGO6"
        "izpRh5uj+/gXWvnPjA73kHfOrgvAOHg6vnN4TVzf/VpnOfE7/9/YWsHRAnZ1itF3EM/c6lQJndj3UZWwJx4GcUeZUdi26IYxl3YY"
        "E2BshkDTlYRRZGk5B6oS2H6MDjkyWE+o+PvBG0D7MoMsKubxHq1GhZ7qECVFtOgEAk0JB2DN6pV4cYiG88arqmVLusinqmkn38qq"
        "xKq/XSkgTr4wLBHh7ZUQKG+Mh8PSZRJuSaFLGuDrbioc86qIOh+6Dje5IbCPw+whfc1UaIL684xpDkWwB1OmDYFbISngOrd6uUJ/"
        "CjzqObo8Q68jAl26mJVPmuN4N0ItqI00M0InEsIIGmYAY4c2Vug5tfx58ZmXa62ODY6zMXErq7E/yfVrScME1RpePRC/lzeG2JjP"
        "eEOZF1O9T5TLHEWhr5TPzOfPVB2bNly8HCrNhesknsgHTPJIsQkIhU09iK9MLRBhLEf5KwaRxDEsXYOeTLCm7nH+qkpPPat8lIqz"
        "xUJplK0J6AWmenHS53QY21Ec54BP70RjwWgbhXNg7LwWs1h/UgHhAVUmx/PqlWSj2a62vZkIpvpzcQEhchKDhml6szBTtVg7sEhr"
        "ELR8hlE05n/cm6EMZ2blPx8VcOy/L1EMgcfjuq68d0smciYe8c3BNgb7yAKgvh7im3zjmRkI2Su+n2M6Z+Dy1GyMhhs5OFtfN5ha"
        "B6pexC1oU9lOZkcCT9B0Xu9yuGF9Ax3S/9YxwaPBnveuNwX6/Jd4X5yKZl+Ogy4FlEy0+R9PxBgknohxejJUjL+GZJHmvGm5gvkf"
        "G9myHKvLZ8RGdPSHvDOWwaxd/yPYeLvm88P0AL/j0B7Yh56N7+fYjDo0NpBE/DU46nNxT5KjvdCKHbadPGQB/D6fhz28xxoLeL8T"
        "4KrRTHA+Bo4wZmUafcGKA3QA9jOLwSIrU9GDytx8IE/YQzWmdeSFBuwGlH+tw2rojHBRopYVtY3QT3SMMAYfNvTINqrMcqPyHAc4"
        "hByl6ehBq6Obd47mrzTjZex3jA3dnmPRVwwfR8CEvcYnDyve9XQ4DExK2MD4e45PVdGI9eWiYTFFvBOrUdZn4KBCTHoYAC9R/7Ex"
        "17je2dwPYpR+WhrUbiWFgH0RkID1MUg2Ca4DUrJXET5ELHGSYHS6GOGCftBgF8VIlIYZ7MpRnuRFYu2qPILw5WQZZ3xgjsuGB4Rn"
        "rcDOvbq6aM0PsU/L2UHPZL7i37aywIaawCzIYdaq+N+fR0ID0cA1SId9N3I88zqQGydsMsxex19roNPPORAfp9E+aMvZJ9v2l2+N"
        "PIkDOmKPbBL/acIiWfEQExYd14f0vS5RQ8ZzCyqEaJWxDNtfQ3+GbKoy8ReeELPi7TZfhEmdDFNZCgJt7lcJOCepvyL61M074K+U"
        "3Z7+VpmdaeuWozzn5For35b6yWDY7dtNlstaa51au+sr8P8sp8TBwEZw1udhpxzjf99E0yEg/vFRWnJnDcftx9oB/uKsC4ENALaO"
        "CdA9EqIIhi+Lmj9VUU8zkfmxiv9MjoJKJHhtmAzGa+1sbTIHHZ5qvoa98Z853p7wb8Zs9U1xeQv//YPH35hSHhimOCz6/27hwaO7"
        "14UzNEQK5t99n5HKi6w0z4XMo8YOzhq174txvwEazi8O6MUa3ur3uWuVqxvdgbm96DgbjL/nmQVPMBWcCNgNWGdL/K0tjn6hvydP"
        "5mgKLfhZWqRBzorbcj5gPyfwHGbtXklxM23c9j4M39WiafKk374ETjxNXBVOVXRzjiCkIktVf5ZnfFF/MOx3byY2tIxfUcpEbwCw"
        "SG/gvwEYsG5u21vNhheEx5iehVzhRwrrg6lKoGn4JnhnSScuXRvyctFytGN+pHZ390huy/wLI7iAUhprCMpToRVApwX5ZgMNOqNE"
        "CTSO1DwtOnQksLODkMqpCv0I8SE9T1YviUjR6ncQw5a38GbpF8BoFhF3OCwUOiEKzJnPOl3JkQZYI7a5IDKhgZ4tZNPn8dvHsgak"
        "wFrJBau1GOgshqVmaTkZIl9DIR4Hf02TMf/8uj/v/L5a2cKvbWxm1X8VPmudplKQdtJhH6oybw1gKHsxnnkbSwTA1O5ZP/ZOMMTq"
        "7UsyYv6WoKmN2BTmB76jUID4zE55PptUuiyRdjAg6iC4EZslnC26fTxj9/Hp2diKMHHYPXpMKUZiF5grsy6UGmm6bIc6UwysJH1j"
        "1ciOlBLyeGAMMrJnv+spfJOhR2e4d8Eri7XOkJKW5N03mZeytr/MYtb6DcI7IFjuB87gC030K838JZy0DpyFI0Q8BF8MPAnvj35s"
        "01Ey3jDpjZPA/hRGRYVyGMFvYtaPPoPQNYW7U+FtI3nNZmUQxPOMFo/+LGFUtIoSSIUffkzYeMnLOIRGdO7laNCQ9MO735AY5h1Z"
        "yBfC0lISEw4WiL6KPDSUmC0NImN1mLYdMFniwXolgDelQte7G9dZjDI7gm5cZFnqJabk5sQ77Xk4EIh7xFbaSreYmeEWs3HGO5Gy"
        "a1QqxtwLaqtnpj0uOR/N471JUbjZWIQwfnE14sgcRzx/7h3mGHXUVGJz4IN2Bzl+7g57wOyk3mUSaHMs6XkmdHPGPTwJD0DGodBW"
        "SJ1y0SM0tB2I8zOciadLm+RW0t+kF3IO2/mnRHmQmF1XGyI+BKe4fHUwz9hwBIfUMAuwITtVjeZhITj8HhzKokZyRsCuOLew8RJt"
        "Eygx8tyBMbv7AgZ8ES3uOo5T1N0ki8jKFhetz+LYIluO7HFDPXYXQ+fdKP9JKEaweSzlqEIQS+YL1bEAfip73UzpOOZxCEc+gf+t"
        "Hjr9ENTlGzOOu173057XMSSREXWMP/pPQcibZgzcPfzQOqTVH00TVnf0THaQYWt1jA79S5cX6YF3SIjD5DMz/49QT6+OUE9nCXl6"
        "utW5oQYA97xERykVllEBMRoLo+S3U5FI2yqXgCWbh97tyuLiCCGKR5BTmgtGYOMXl5YX41AHNhKsznd+nGos3bqwqiWVnRfDk1He"
        "l0Kpv0oQaml482h9Vd1ao8VoX/KCgp8jZaWFZT1EDJJrY23njxDsjz+BSSeeVsIrWsslp8WNnN52ikpih2RNDK1OJzFglAWwnCkF"
        "0RQ5HB/YMN6rK4MCd2fdBUkR6fCDo33VGZUth9ZmSW1j0yeyS8vHobAIKnME9nt8dVzC+g0EDNU6rdVxzkablIRPgN2JCtNenFx8"
        "hMxa6zePE3fjp3jdDWyH3MO3FSL0fIKwRDqmyO+tWptJY757SLF3MaSn4km7rhpYUZKdOVqtBoJiZNxzZ5jAijbayPjvCjaAB548"
        "EZ6BnY113g+eZ94LTmEZAv6Axrq4I2Ivpppdaw1xrUEeS0UI5foV3/ghGM70XNkXymvLErNjbxIAS1hZZIMx+RvwH6Do6PStUeQZ"
        "zraC7QPpFNHNVkQvdNu0kPR3WKa5eZRKjy+UbrEh7hafSylRY5xBKN2axz/0k38M8e3DUqe7Pu+5jmTkmxKOQFvGGh0J/FO0RvwC"
        "5y8bMiMkQMD+OBVO4KacXjQAmaqU51nf+J/8TWXTvae2XtUkJ3+gHo9MfGqQJ17Oo98+/CSy6cX33TH1g8/5ENYdR06J8JwneHLe"
        "KCMTFxpweQEvJBi8AbMT7QMCV1EAWERUObZGbyR/+DaidY4O1jm+qfSrBOmwttCA/1ZmMjWVNdjpCRVe5DGmE05b7Qj/W3L57cab"
        "jIgHGdYaY2JGfynZwjUEIht74sXhfkPRImpmkfxb/zHuHkRa5Tr7aemVnKdNjOqSdcfCXG8csWgkIByxa3Gulo5Q22Z36BjB9Gz4"
        "6jDgCiY+Y4YJMnejmjF1ArrT0WDMoo3jxDbhUzXr3t6pZM0kpyG6o02lNJWa/rA75AN46HzITnBEMPLwnMV2mUGRmk1uOAf3NC6U"
        "g6amPGi5XRsMOCNVXtQIc8GkuZyMbFGppL6CbUP4dBPsAsHNnB3S2xb4iNNoDrx0oc0sN8rJtTdcZ+gWDbRnRtIn/ry0jTVPvsdH"
        "pu32U8jQkac4pF8eAbwzcaZHYURcr4NT9E0yd9k/eJh1KS2bEBSaBP1+RU5ogftN842TZ6M5Sf+Q71Lw6OnyRsxBSrPFYBmmKr57"
        "4ej2Z86EmorHuNPWtWkoAchoHn+FME4xXqZCI/WrvcBITxPAz5T0AcsoEdpUUM+xFmxqOmfBvF688JBuNrMyZ0ViwQfJrXRA5ndd"
        "BHxi8nFeuIwM+I9dllVSOvVxZ56duO9+0NjfKV/R5Ik1cyZ2vAHnRg9YsQOW5443oL9hMZwdxysSQN84a50lI/viXTFcn0+FeSGE"
        "W8KJvvtddtl3hIJufZVQLm/1lzY5yEzisUHlFnM3ImwCHEPWNYcm7WZa8j1Eypx4jebGuog8tDFxTl0vUFqznAoUltOS4ijXUrvp"
        "WR7/heM3903EpD1Uf3yZ6cfdjh9lgz3vCyD/i9rxH6IMysFv0PfZg19z1vid+ejv7//FarsTB/+VbyOE9NnZC2v9bi859SaJAd3O"
        "fHTwO5zgnzz4L9zd47OvcVL/2qm3kvV3f9Tt35yP2DCJ82f7Z18btGqn3une3Ox+DS3XpqF6ZrJ8K3BEhPo2vUBtVDn4iqabjIDP"
        "nRghf85ILtMzR1ttQpuN9nOEjZxbjbaTV2ZidwohdPl6kmGO5pL5rGaO4jKXc8zg+fQWn94c82zBzGyc+hbeEaZ8xH+PCyJxfDN2"
        "2f+mw2x+/FhF2bR10h5Xua7WaL8xl7m4ssRlMggAP2YYd5L16FJn2C4h8gKJmWgxVmvDwkTSmTz/GlfLgH0RcyPF4sdEqZJaP7dW"
        "RmWSF9pW0zDXRGUgxaHTZkaubXLOEJ4XFrMYEbSSJWIerql8gpUDpUQL5k87aYSBgo3xDIWXIuRu5Z9BgC7EKAB+YnKyOjkpc7aZ"
        "K+W/YX8zJ/wXTlVWHUbBzVUZCeGGvRlASSK7gltoc36z0U6qsoGRlmGlMs35UFamKh4o3+m+jYmkVPfImHF5loSg2IIbDKKNEqiY"
        "hBdhmIm4dKvWXksyJS9AMsa/LhM3HfgmYRt2TvSuH64roZvfTsAt7V5VPKCPPTkV+alC5Pkr7vnfP/pl2MJfsO2oURs2VgjyupgS"
        "/Blx8n7SlScCe1Le4ZgXjoiZTmGUqHN5O312Orxrm/NhoMo4a4tgt3vB0uPy6W/J6CIjjokNV/vndHyElchN2swZ1W6+Rct/9vRW"
        "ZYT9X2gn4UUo2qXcybOzKeiOjD87GsAhh6htHgPCL0/nBtulhLRFlwtpnBSUJ+N8+QRpTxe2DAXdXsxPTOS4UZip1CYR/8lPOIm4"
        "ZPE9tTD/nzuLpzRZqaUXnEs8NnlNX+92kf43aOSne1gwc0I844ZL+DBxdgLpfzZMxmC6lC42uYtNMw7RggXb6BQ16nV7BS/N+bsm"
        "yXkx2lhMZUp1DMXlOjU1LvzadztspK1GN+XQ/k9dqEnKUkw3y6XSVFSYckX1ODE3khf8Sn3sWpxyz1j2JG+CVK+UhJmIetKUz0G6"
        "IAkuylQbIfx4KfIyTpvCoDZLrYuDgdn6b6O611KI1Hkqw6lvofYSyTTW+mz490zRfpLBVjNU221qmNgP3pbQwnWrHXpVOvRUSuqA"
        "q9oExITkx5PY7r3cMrU2iz0SuzPskkA9AIeY8tEwOLSUkxqEXuP0H31wBfv9kq9d04CYR3STH5qsN8gG71KCtHpuFD4L1UbQqyaN"
        "Z7UYlcvg1Rhs8nXQaNJ1NqbWRF4KlB77a9Imr+eIHVI5fD17UNtmgo9yywyljDcFmKya674qkC/6p4678DbFmhYY9Ziv2Fvs4kGq"
        "l3YTa4IGkkrN5NBCA4StSXPGW/Tgad3gBKiPJq65m0KUWX/2fEhufO4+8zq/ysYELfOR4iP1ZXc7r/iHFgLIL/uhtgG/BIgNro/z"
        "CoEElV53qkoluHrt+1oQFJUmdvWE5mfpMh//6ld4NQVxL63WllFhrzapZUMxCJwST6MtUtBqhI5ADEJJLe1XuPr911+LizZnCpeB"
        "Q8vIpoIx6Zy57lyQuJcbMy0mCskZaVDQ9n9mN8sdmxrl9dd+dOEqsqMs0F4hklFBysMix8UQfZma4UND0/Rrik8ckmaIqDccP6Sb"
        "szbR1x8ceBgw6uGrkuJwizAhIpJqEsrtSqGAHfEg8gGrqDDDxHduxqvGnF+4o9cd0MZCNvTW6nLRdH82mvFpKCgoPS4JUOEE1XZa"
        "KSLv7EnTFLqAvMr92VbvSav3kEyO/uBAQnMBUu17i6ksg+6nbQCsPoVyhXAz0B+6uOknVqV5Ov75Z8Yz5Eh7qMEFpvJJBuEK7Efl"
        "lKdcSprLbn0usb7RzL//mj6A03CnIK+1BReuFqPvF6PXF6taHMH5r4AzO1LasKgpap2PFpYmMOxPtSbpPc4W9AvGt/vCT5+yz1fS"
        "7nISeCR6vBcr36Tp/MyUXHMpBtnD+6lWZdZSL2berLvQHtjx3MlaPkcTF32g5WxSlRdN0huvguJTPW7HFVPuShniXDRrtqBKpXBs"
        "YZp2xRxtiWk2U1p02+I9WUXCON7AVWYriRTxXSE966yssod4m4JSm6ikQn+AUvbZhjyDo2Kd/rjzL66yQ0G27QIJB9/FmZeXohnw"
        "hw2+WhSPA0df0OYFjlO7l1CWL9rgtl4i7BH4vZVxBwoUFt5bNJuImdbobQBHXSfIT+1tiY5sCRhxY7cvOrErt7A9Yof83qfLts5z"
        "UDk+Wv/3X68gjSmhwB5XtBch0FT03uWi1FyvJFNFDnQ0rPu9I+ZUeU/qqLM0iTCgw3+SU/pSRd2ETCODV0HSUPtcBLtJapPsSY33"
        "vUijrzkD0eHduCQbKC8B+xZj4mADMg79D0nsV7bN50N0YN5SAhVA7qwrS0uDRj9JOudrnVu1gV93XfNy7XG1eimIs4eCTZp0K130"
        "fC9VKLN7K+lf6671UYCCy5CjVkq3mWjiRm9X1FcRLjQYlvidImzEYmwxty41t3/y4hZext/17Q1kqHapOxEvc+tciV87exav2zye"
        "8qw06DeczHozKMdJ2ETjlww/1UvZkzEAiAh1kOKinGBe0d/s+LVv4jzyurp3WQAuuF74rLL1DLN9rN/gLGO0VFUMl14vkcPwbbAN"
        "IalfapX4zJ016E2E277bUCta6q2CJszEzLsNnAk7T3oAlzWsNKV6L0tMteb3+sn/uEZyaXvThDyYuo6lFrDn2mq3O1whhfW/WauR"
        "WsgmoRX61AnTyuJZIefr2NlSVjRwGQexvPJh9PJEmrCwrrOBSVvZqJDpJtJe2Jgm/B/Zf6wkQGKrkOu40HLWvY1Sb83rFRpG2eVI"
        "EGNBsGJdWEo2qmg12JQ/60zJBytMxU1JB0E+k0+uyJ1sewydsXIEuRqXAjVIgDrvb0ivvDzv3UdcZxus9CPuFqTtmRzsQCWHHKr2"
        "gENi9ji79+cuG9+el0qEn9xqDUjs6tearbVB9Gpksu3p8RKM+YmLo5Eb97JVIc5jd0OLsRQCm1CoRKB2yThccIxGxjYUBFlwrcBa"
        "/Es2Zjheo7qCU0WBc9IvF3QbqfFJk3mnYNp6PoY8hduvzxby8cTPKF9un/RLTLf7JewV+neT/13nf1f8GYmeJkrT1gu5hjRWRl9I"
        "WVtTPTgjgOXB6wzb2E9rNmOtiVmPsQ5UtKbRondmaayS66x3E3//L//HRDGyB8ZVGcs5y0ItsPB4EJv9FSivGcXsy79ypNjngsPI"
        "silVtLmoc5Do2OglXBnww7B8Iomxh7djq0Xtm1w/UadLe97v1GYtpw3zMxFl+big5ff7YjHf0aqDO1wuFjzGFDjcsUXPpJghH3iT"
        "Xa/FwHMl0NWk2aq93R0UCM9oVoKN7NBatXywbFgPOG3h5GqJaGKL35ZiFFy7tteubRJRJ4pZkJBPNKwN0QT9xpLRrmyDYyXwtLnW"
        "r3FPr6Kjnh9+1UMopXke5xVvLUt45bZRMhsoE/O25Gkv8MdINXurrIGv8VFmPJz3LI3ddc7DfJFIPLjERdp8gwK0er1xWY7749Y1"
        "vXVNAtwKKMXEeTuBCCKgk+hRG64N6AcX66nV27R1+0ltgMTOxPmG20WBO7UolUqcDfVTIpB3WJXhJ9tFIQNV0eZfbw2JIP0E6YD0"
        "AUk1IseBMBD/qLVs5vsdm5Qa5+wOP4nE4VK0mazTOWe5gSLfHT7fR1hKEn2TtqtmtN5jxe0zGyrroS4tAi29kHBFfGIOPm7bikC0"
        "l6AN7aTLyuOLrw11YYoMxUDEE2uiXV5ePqktg6bnStwB6CTAbu/K5bylt7g6V7JLwoxeMo0Rjq7mPomDul1iCROAazIyWdWqKfSp"
        "Y5i1nqqUYyeOeTsq2x0WcELaqv7VGso5Fu55tcTXKArhts8JvjemU6zgRCA1ZNtg8RAKId0TdFuDYdWOKtcyLEot1ddWvYe4tM96"
        "Pe9Jrwf6r6GlShqq0YkTlk4UIVhVM+SHFh/+2JAwEE056d1hoUl3B1Za+ChS2wf7w394qWkeAxpGavp1SsAJFHuXC7lqRCFjjzeV"
        "Z7/gKuG3efdwNud5wVFNSRym5dWqNGJhyPanZX3D/lBPiE14kUa076nu9itWyIhJPbMZWs2m1xpGOTtan3whtfNQG6kUmWAZiHf3"
        "EZeDYat6jtcAR6QxiS8CK3vnrUl2jDxjM8eeVMNlDiQZYlFK12deyKP8U/aJ7WsZJGdngxtopdtuiiRnhDg5UKI4OVircwyAHk8T"
        "MWWJMEiAHdTk0PRwmdN9RQk+yAkHod7Pa7cqmKg8ooMYsWS0UALOODSHscslxOf0bNlVTDEU8dyRroF3xHXgBwONjvU/Qyrimh2G"
        "IHU65cI9bYWub/CQ7Eyu+9b75tNq6xn2/Cy4un7uWPuan1TU+YxUID3WyzAQ++8aUA17KT9UIHLa2EBPfNQBcAbQ++ChphphlrFW"
        "D5eOQ6X1I2bPhGtlAmlnR0i9Bs/kWVD4ca1uv3POYPW5aIoI3XR85DHuzPxh7eqJ49qkkS3I7xYfeZqejePYZboPufAl4hjpjehk"
        "QkJSpyKDAcbjN/DEwW+OIWlM4DXLM60vP3TvBEMzszxy7D+w3ekxqpQbs/PBLsoOF5mYOFTmQY7o7HfjRCDXo0lXos4vw2m8FOAw"
        "IGvki8mY+Rmbl2/DhujlvRAN2yRUF9eLCe5U69ozLgLwTLrcUbv2rjOoQ6pk1YGJvKrilqHsQjS0DC9Fl/vdZdKPBq93NwoDiXV0"
        "qDCayNZrffZWmtcRvksrR6wbfBy7NEWF7WbKJOOdK+a0q1TSZQf1oO3AHDzTHIimUCpnuxIVBXM7h0FO+i/NyHOjlVgxiVrzdDGt"
        "othltj1lz65Kzgr6C8Xn32+z2oZMGGZt5zNutCDCQASEZ1r97HOLMKh8a2RoF8Jg5/JMjh0JQ+ezcOrPyGHmO+mquGAXb+uymQ0Q"
        "Hu8MRHIs8wgcMTzR5EReNfRUoR6naubWS8OjiGeYLSLQCjbDhMvcmeY3yTcncJnQjDHB1r8cQruFdhEcVlASpIgsweNBr1zXdGJ+"
        "RJf0XgwaP+m6VdvgJhKs5MxfcBdoWxLEnbE4aixI/MQAk/uhOysjwGfj6DyrzipbdcxZV8ysVF/JZ15DT7/38iul1iXddVri4GFi"
        "c5Zez4gKxLlwGsMp9uaxnS5pqoX0Lrxx6bV3v/fma9+3xTHMsW2oJKPP7P0zW0RQIT6npIPNf6R4PT7X9GgKMLpnRv9jZM1I92Cr"
        "G56/8t9euPru21evnPcKjdB8G+MSRv0+5WvZSVl7+aSAn8sTJnTwPCmqYutYcv5ONYxruQ/jjDflPmAe1+qNgRvZy/SJzl2JQtH/"
        "ONieiTnQQY4rDobnPI7PWqpyE4eJwTHG+RA7RpROYXXQOz6Rspz7ta3TJyhIc/YQr+gtxnOfUJBCpg/kxHJwpvNrluyAQ9JUADSm"
        "wPtGaRXc5YOpmSOkqfMP3vqE5x8GY0//+xLbCbt+nmNtlKgZBqLniRir+QIEUlhJLsDrqNVNE0KAOmxBR/O1dDKu4bCLUbiDV4SF"
        "EbLxJX5W5RaMJUkNabr0DeV0nqbXk2IjC1scaFUF8qrWgQrgRhsi3WZdvfiszfGqVt3hLUnG47AB+GD7MwYar0McpjAdzgYdGul0"
        "dI89MerQ56Jv/lll2dbrf3ZE/051lnI2hEx5mR1ypLrZ4CgF1jF7MP6ajwsM+WK2qMNMJVYfJUqfXUM+8TCeOd9nxAJrg3k+3pPu"
        "aT2vqVP2Gv+/znY6ky+TS8BnCs0zt6f/bSiiBPXmw1nl1jcPZpIqBG/OAvtZtn2vzgiweazeA52MwY6buTj+KvDiDg2QVo+E06a/"
        "LsUxYDPiiNlXm18JdqumNvxx0syMLqX1+fFZwf/nyf9/MOX/jyD1xZHkbCZIvQiMzE2/aGw+U3Px18y7mEGkUYkY1QzwsYfZuRkZ"
        "7QbjLUoL2F0bGmtVao/m8rbjMLRpn/2MZGkuNeysPaU8iyX/qgzumCzOjTdjx5uJj83vUgdbUlQbmcsEkWzuSDiIcnNH5pM2zWS3"
        "alze6gUdyyZi/l20Jutxh4uX1trt0cKxlIgxKPRPwEpg3P8vJ/+/S05eZyHZ7uBRZGyKKevKGENPaSVFTnMZ+rqtdkdj/nileJQ4"
        "XPmmxeHKsajF1HOLw8emDqFQYs7apqB/UcXGHyMssED/BobNVXG3qFUzs+HxbnAKfLz8JjFw1/nsTSyZTr5CVFc1dV4qY1hQi+Rd"
        "jQDdM9zmoQn0/shL+Jt3EsPMSNtKge4veFt+JDbMasDKMlPY1SlwSA2HyHAwzafGDyu2m0dshPVyasNqqxHsHNT9CTr/jCPqHrmo"
        "cEsfXsicTi3rcSZsE07v0xuZtzysnZffx4jDJYqA5TNeht6RIjEQ7aTu96D1sSSm4JRjOlLqzxw+/5DliCcmvj8vTOq34osxFmlZ"
        "JXMeAFGLn2qdlKey0HvshN/lUKmHWiZt7/CnUidZ5BpZR1P12HPQmJgqREHf90OfNNa8O0x+wKHChY6cuEfQwqUmxyvhJx+mPDdh"
        "Tp78hvmP5pNQDMh+BGYK8/1TvokjBxJ7zcbBjziu62MblfNQjg9gBz3QDBUk5OWAshQd/JEDBeQ0onqyrAOAv1Hu2lCbkfA6vFvl"
        "EALa2O8k7WSZeHb0RjK4CfSAk4HW09wvmR/6HPEDQg/gpLgtR45Qfvpyq9HvDrpLpG0ioE7jkDSW05xXDKD/1pV3Ln3vRyQTXLh2"
        "4Z1rYiIxxsxkkAyrQx3aCSPvuDt9uj5lWpxqsZ0h6F46kZwKsrrhgHqGvqdn2vpJaZgMhoUbL265pZ/YjvRSkIJu3MA2MydoctYp"
        "CqtX78vhE7v8JqgVCJLBHUTU1trt7rqpZy1eyz2LqPQz/AgE79pYDhBms2MQTpIO28qN/ePxkuZbXYS2tZlv8i3f0VPTsLlryVDm"
        "57vJ8I45SayArpVWaoOCTprucZ50uWlWhe5yvH3sOUh/xWQbh25kj+RtBE5vI/mqsb8/9GkER1pyJXOp+ygncWWf5h0kYjWHT7zt"
        "gHnIWQkiO0RkCa7+cbZWU2j9A9Wjnpl65hp3aeb9RGqojwiy7C8nALNCucNCAUF2thwc5GZ4DrqriTuvjdB1Egw79AMHrtEiEhlb"
        "u1rUjCSTPHUD0CAQsRi1hgmL5vn0RVHVAg0I+ljPG+PYYNEWm0ctSJATPp2iB6d2bKi2ECNLw4lWuBU6vLtYNAhXleAqb6vkbYeA"
        "cuLmvkY89pPGLRCiER+j+wcE9aHIA8/sENTTE+EPO6Ywl6gUH8Lfboq608dwqzB1eT5Ofp4m55mYA3AFDshSaBJjFKHkthVLVO1O"
        "hUXSJmotbX71uMjnDYN8rmDHUbGOMjbj3VeJeuQXdOrytkFv2io0Fkmzg6SguQY6mXQFYdBkxw+ahDmxuek9w6UfpG4n6UUyWnag"
        "jADxRbHGJlV1NHoqXeFfc/OcjCbKAtx+1ehkh93faE8/GYklNrrIGF3175ZdzgN72JSTpwQRzKVhF781/UM8Nsyzi0ymDFBvGzKU"
        "9QoBkixycpogAX1I2t3Ykts8NTwjElJ5mIzmEjKRQuc8bbZoqqYgzEb1fd4sRIjyN93E2JgkBcK3HJo0KirpeKMfOziJdxNrn7xM"
        "x+4/T8K2WY71DCybNiYOfk9w4NKJfOZwV2XYLI1EYJFI6VzLkFrimITQyIOdL59MpEE0PrqTcw/c4HMWn8kRQZBKPrjHWLh9Y0RI"
        "lWyIi1fefMPzgmOYMUUvfsVy9t/4LPPH+nHWgsURU7dN/YtZY6GENs9O6+my81hfu3jl+ruvX3njR97Y2OvjowUeMy8T6eNOYIAN"
        "ff3Wia2y3igvtmSQd9VHgnwoaYMcIFV0E09by7hczLgAgj8qr3+crqLkBQ1MocQUhwEgYVWFf03Tr2nn+p/+Gqn8woDpx6NqOD2P"
        "CTBHjTuGwU/CYacyeQEH4xMDdiSYhsnrudJCOSj5EVgCiWCDE5zoyL+WNQxMSnW99SqMCEB+BA0hDsIQiNH09mtZD3u15shnxvFK"
        "bUIzY0HvxqPNjc5dGJymW+X/98yVF93PjL9lzGG2KJNSWGMIe6MDEldWwmcrPQ7MmsnkNnSWwHTZI1WilrsoB7ncvbpW8NaPuWgR"
        "95EXMCw4RTe15JSbf17A2QvHKa7kBaVRv3Jkbr1olio8P7eiscNeUkSb8aeXjjEfF1x3PFMXTyppt1u9AbJtINOaVcHztGwuIeRy"
        "E+EIL8GSQSiVGmLrPD/Op/lGWPcOVyJnpwnpra+L2NhjgZELgPKvY5u+xZyLjifFoGft352s+XvqOMZvM6lzEQpazOQZrl0TmW3W"
        "bI0EE8ewW/dKUmktbb0eGbbAn+ha5ruZksRnX/9VTVUZxjWSZfW762M5Fk72iOK5y4WRPUalTImWgQAwMePY08w3yJ7o32+RQeXX"
        "ev66DGokBzL8KpXcdKxAbyT5UeL7N+i/Ily4aNLka4DpKRj1CEXMKPYLbPJWee6druiMSlpqglZweAJDpVJVSyhwTrBtKhrWz7QW"
        "M2WYirOFVJg3etzEuzxNO8x/OmsV2lGUKZuyQouyMMQmIy6cUyjUenJiBLHGQjJoHFMOlsOQM4E8bYm8FxsVe8lvatswlSufEMKB"
        "FDNkob1SgJvqJHVRGPZib1C6Ue+JXyuOw6ywRzPRbALMGmj9zby0lra34zDdaHyc95hqhimWuyos1z+jsClg0OpCdCFzlizPlXh0"
        "In5hskew12+FwU6VYwmNf77vQNOz2ja7ZMPRSzY+1fvoD1X+uj5y0kM76eGRkx720uEdhLn5iUvr3qeEVTCProM57nvE0DT6c+r2"
        "c+qjPmf7OEnmG9TrMChgfPgzeEFhsbQh4x6jtkyt1xvLl/+Qy8o87uyUR+XO9GuOfs2N5dNsLhitgP/JNzU/Ei+yZ3P4hurzjK2p"
        "9v9gvp9rXhQCmzbxaT0PtLpc6xXCuDWj4HaXLL+FTXFh0d8iegyIE0eDYR1hUjyhJkVMctjqrCUOj+ubpUEyFAst8TS6XDaXsc1L"
        "MZWpQjVSykF/tM+OJd2YLzinBaUsKo30EbBDmjNjfyXBSBQTeHvqm4ulQbc/LKCefJ3XuL4whSxpNfoT+5INNuHXErCWwycSc4I6"
        "F4SrA2E1NASHr2ERL0avkjwmB1YrLI8NTAeNpNUuaPNT/HpqYlzcz8UlQ4fj+mpdyaLIkgAutLSfE/JMSx7NtPRlPgKdV9uUkYSp"
        "2sjqpsZ4weVHeKqu0hvqvOljL9Ncy3wTN1zRhgM+b0wjEVhefvllIAn9OYnFV7zmpx5JzkkfZCrKZUwcRxg5orzKSbIxg9PVA62A"
        "yEnBGyt+2h53ojzLojs5FoDxJ805oSyXUTzOcfNNKSNnK3TlF5wIpGWL1p5grF14kbW+YHgcCSMrSx07b3vAso+UtBg0wOjlOAO3"
        "xvpYCJ3x8pLnZSM3TkLOkSAeRDjj4MmRmoy0V0z2MHW2fojzwkEGGc18+JQDvPbYev2Lw/dddox9OAQeRGzifpbxCEQFiclCMsIH"
        "pkOv91S3GF28r3uRnl02oWWiVMN/imep1GS4Kc5TtdG/dvntNy/Abr7FmdQ41Y7NCFRg71gmm0w2HYpQay/yFF5bm9tpwmVLYWdS"
        "Jo704wmbMSV98pBdjGyQMalRONexMHLkRTkzrZlQKgh81mQnqfQmks6Ec6wIszruN7Iv0DoBp63Tb8YFCrwgIovMk9Pu/kxt/hYy"
        "f+JSOpwuFfmEPsbFhPGCmhK5D2w8hngQJLLWti+GEeq7YQSNzQqbdt0zMjyl+x8jlIMPIBovK9BdcF2LG6pz1d0XI7nKZfYT/0VP"
        "b+5y5v6/2T71Y/9ZDk3738fSGYtqJ6KDPxGyhlIlEPguFxP9CA4n2fk750ZN1M20nJnbbzm1iswMjp6P/Zn9UoGL0pA7iHSUiMxH"
        "0dSs7i/aJXcyCyMzfaAhLSibWsmZ2vSRc8tFDdUWRNjmKUjK5meaLEGnkjPg6UpmwEXG8e1M4GE6ixWhVpgdG6nZ+yMSXnGqHY02"
        "um2y7T/iIJcCU7J9umNyKY6gbewwRvjQHUaEZ5zXapAO19DUhvs6g/smkkkIq09Hq5g0p92WXFoH+zYxcsoP6xU3kLQ7PM9rxJWS"
        "EmyrUQHhMRyoKwQ6ILq8CphqbbXXlkgCU5NA+QBHVx2H9JcYzq1bSSr3mA2P1KTJ94EMCDIaoKbNu+tJvdTbjAqnar3WqeQWMdNB"
        "XM04m01+C4J3dAGNJCdi6YUw2O/alR9ePX/BHQQXBRaUz9Nf/02iv+DPv9mCqnn+zSvnfyDuVYmYSTzqGdJNc4ZbytMypfV6zo0E"
        "dOP4flw7kBfZU9RlqBqmVZKHRQZreIicJzBIOqQHBLo5m89vc3TnPWSI+C2rk0OwjMzrzAxTL+dlOXRf4B2nth/gMrZl56/J2EZM"
        "fz2p6SFxM4M/SOwrkCc7byfHnL/y5pWr7169QOt86n/4h4Xy5Mu1yaXFrbntF0+15m1CLy/FuASkSVYUiW54X6jRI6kR8jn2zanD"
        "DwzKcdLEnzNPsuHEGjv20JTr4K3+VAO9Is5tzPXkouZ8JHIKRnfVssKArlu1dqv5NmwmqPR1y8WwNL0yTmy8sFqopvC95Z4ltQ7S"
        "0t4idcIOM5/Tj0RA2I7eWlutJ/1Sa/C9VoeYfOFW7JfqbsLY55n9mrgbyKO3Yi7mMnZItffYMZsltexoTONCd5G3V5eb8wyO/Awx"
        "j9guFRCsshdC4AxYueIkAQZXJKyXpn6ckbju4QjAm76pG6dpw7CX7lTf9u5JatERAcMSWWqSvuxxnhehwS5qp0BoJmGI90x4t6GT"
        "QFOirVL9wQtn2YmriqF3ORT9CSfDR3e/iNg/ZaOOcBBCKkvziLsjA28favyMMkx80wCn21no0YLa80QeNk3OSD8zDee0k6RGp0wh"
        "a/piznH0WGNX9riQxV1hzT+TVEUcr/SIeez7LiFqbKPcH6fqAI06oRYyDBxHe/M1osnv/EiUhIWFCTnXadJa5ExcMlwMu728NvZ7"
        "pJWeops49vwmFm2GDzO5Ny58jwOMEG8pdVAA7ipqZzCQ2czJc0a9PfPW5Utv0VvT3o3X/jsU1KmU3a0fXEDo0kQy6DVLAxYZoFBA"
        "7TFk9HdywkcqGRmZXWOYRPawSFvNEEdh/uliD0x2u8VI5aAdk5nWHGPAY2i56QjY/uoVmRzX5JV4Vw9EQkLhF+pi3+um7WowYP09"
        "kCMUnaFtuhWkwWQhlmGrr5RouDSN5ZtVmVe3I4KvrEKamnZR73wQkFRvBTzC6i1UQF61A6axPB4udURZ7hBrDUW9JRRVyBR1grYx"
        "T122oukNF0Wp0bP91VdZ1oezJVdFTPx5KMQKgYqOQ5pyA+T7Sa1pFpqHkYWFDxGLK2vHlR/5+h+vXXmrxOXQpDWbfj38ZgPwxNb2"
        "BFyspvygl0sowKvYr4uSS/vcbudkXF6GNthnGX8fOBoQB58bXf/3X18MgWmC6Z+xcCInNjSMXkShap7tn4vvfPnXt1QgN2didw4e"
        "fvlES4xlsooWfc17J4jeK0UH/8rnfYITdfR9VUul5AzRvq2okjkttyMczJ3O847N7UX/+PaF73sn7xjbPlazjoz4wYhzKbAn4rQE"
        "zKU9NjsGcaMIMOmEp1Ty7NsredVCUF97zphVpzlbCAy7UkSsrOf9VyC9ckaB8VWdpmf9bHSrI8abcRkxZuNRYejTZRtXng1fx0MT"
        "Zu7GY+unGjpPa6wALgsmGoD/wsdhQtLLpcosHOz4cI0m0PdfTue3F3vn60Q7FBITtXZvpVZPhq3GxPEKZ5Ulu5jJGT+qYuMLOYce"
        "aa6mRhsPX9WecKHnVMXQIYlrb6uGrFYkFpQCseJgT4lJ3QYkuBXnTnE0Utwc7L/2M4sag/FsUOHOj0bQfOcuvp8Tnh8rsO+YdUJd"
        "sF86rkBzyvkZ5DSD6SiD93FLZ9pQvq8RR4DZTau7BtDIOK7NZOvsZK9JgN40V+zp5aV3PT3qI5aWx03VJpM1IUKj5mHc+tn9Y7yY"
        "MlPNsDrNnvYwEWy9Nz6X4dgsw6M/QejE0V+QW9sAzO2Xfu0rpt2Gb3OK65SJrGjtPHyy7oEcMbwr1dT+xkvNJ23TRrgdmhjzmaea"
        "CjOlgnMSS9gsPxF+JdlHxMTvFTfi2UeFLWLskHyH27aIpmWjXLAcB05rywnpO06ehcAwYFORtWFspedZtZ+3rS717Xn/2ODnygDD"
        "nkzTKH1yKzjh2q4NBmKMY5QB8El/TGqrags0QE8dF1VZaoQDORAgjpKxqp4o5/QmPdehmWFIBRR3RKoqmtxKL+suf6ESv/5ag8Au"
        "ohcq/+jXmWz62yyxmf0yXGmR/s/LeVaWdd6/r2/KD3liioCL1GfkvsEouc/TZCac4IfQg63tlPhnRuUlvYQ4djUe5h+6NC1BDE5s"
        "lNg0BeHa3reGRj8vKZgouqZWQD5PLzF3UtqJuU1oGi2Yvherej/a9uFFNy41feB4oReoEESj6CfFenKo3zAT93tYwP1WE2Vv8Isn"
        "oEC4yUC4aYGAzzHN+ev9GzRp+/5CeZFuebPlzcJgfufihcsXri3orUX+aP4JEHa8SHZ+D5XNvOXHLTaL8z3JCaEORVP6xBqd03gL"
        "s3o0sIZxrs/EdnnXda/b+2Fn2GpLdTrunY9yPlanI5M5r3gLFyd8ynVdjmG98XUqSQhwtLUlmNtlDxhEyoWefDUVfQuH11ihFGVy"
        "m0jwvwkBM0ehPQ3PknjJgcYOAecfEMWPj/Z6VqlckqQkYxlKnCpbXCxJdDBf5XM0gmNizUf+RnJmi0tVT20dW2UtfBXDxHyeYcLk"
        "P9XzwLF+D86wW90xOH2Kal0pkwV/mX59PJ8iiBzA5KmtRSFwYmxsLW3CcunSD5+4Vep24hycDRDjD56vNES1TCYCcbjmYmA1AKxm"
        "rZCdcBycB3PTj2ZDBuHbn3NEBXwacfUxGUTcQXtNdQ6fGKutkqlV8tO6iQnmEq/jlBno6SEhAOqGjrNtil77kG9ZXmm/X5edQL7W"
        "Y1H/LIesIT4OBc6D4nksi7oV9xaPbUkwWp/wGR94Q8iRwBrUxxQbY7TrBsO/ejbEgTiXVGSJG949GYmhSc+KhagTuIKei7TlwtfB"
        "r4fgpzQEixmoeUSCoUZAKvhAIyiGQDvhA43DCmmMV0IA+HRljJnn2DYaseuw+RqpTo5tkvcNSblW7H1btzhrJ1ZQctYeRseGMYo8"
        "N14aIJm1oeXIwTtjTmT0ZPO2Yt27nGRKq8/bqaATeVkKe9iW1qKTaepW57dpo7m/LqZQoDqgn0Za9jpgCzsSJJShN2MoTX5C/mKQ"
        "SMLUAfbwwWb8iKLRkAirv3AtSCN2Sh6alNhpUVmUjkBEkxdSIpov2Kn7OPYl0p5ZfonXLogqY4dxyyyHqCMasxebU6WeEUzuFJWG"
        "mIRhOU4OTYzyhCm2ruBnHI3AwSjAadksWrDOIyR+KgbBm16tJYq1B1QCiNHIekWf/vlV5RmlxqBdsC4dppCphBtW9DRQzRzcZaIc"
        "j7BYGhHYjBvsInEldTShDs8VkpIQNV9QGosrASHUA0XcDWOD300g/QevLcprA/cacs1sjXsDpaab4WjZsSRa43h4602dQeb3psqD"
        "r1IsKjl/VyyWdrJWqvKVwoxYtaVQrobgs9YC/8NtwH2g0WzHOuF3byabup9kZ4cL4j7ihudve3GL2m7jD71IwNi+MR+w4X0TlOCV"
        "QVUj/MfMiZnycJodLhGWlmkLacNCRg5GjiMtFAJnunXBieUGNhp8TW7olKuLZuRh6IMFpVQWdKPgYTV82jEZHV/ueVq+t6pQ9YUg"
        "BCCPR/p6LPNbG+bry00+qoAlELoY21qREOTDYA2aGe36JtJWLdJA2Pa3WO6wnv4YA2kLvG4O9xlJZm2YEtTTdjFXZZxZmeExjznR"
        "YtqPf59EOQ75CTAFEn3RZgWT0MsPbYG3nFUWycxxhWOvoCtlJo8tDsiiYNeYZ0oCe8dehOCAAJaCgQquhII9AwNj1OEk2JsI6J6D"
        "fTZ+hOM/WG6kVmqDqNIaeUWaTVoVu0pERrQIb6v5lXm4rRBtjDCcusHYYsxFLhEPhK+0vUremk/ZSZRTOveN0vNroMtCzLkeeIYs"
        "51p86IUU+VdyP25Q2ns66DtMv92oSr7ZerSVNgzZboN+nJVj/1hWHrHI3GVj52NEcOWnBgPVM0ZtbrFnspKyYfRBZGCTjuHUXDgp"
        "hfLz7FY1yk5oazKfjYsFMbrh57zFMyEzXOabyM5aEqJb09+Vuk1SWOdXry/KnoEelAo4464dWkrQgEfAsohn+amjvHYmcQ5fLZVK"
        "Hj2gFgvYkrTTmGOancV5AN8WqpPDu/PHMiR+jAnMM0nZCD9CgKqLln3myqCxYOolqcwJKrfhVh6hdfkJH4oX3DgLWE9kUnxHkUD8"
        "AVfq7xXMetrsXBAGWgMEUBsRBYnNWghIQUWk0dJJIJzkyiZFeyozWAmlkqoAViO3VnoLGy/kUFwelQH0aIwBLoynnM+JtZZkqHzo"
        "7bZvz7OOE0LHVQMqK5az2nmupJASHd8Y+YcrfdJ3cXjwQr/f7RcmDv9JTgpwXj2djI8O2stEoBYdg4x38zwAIWHPzuZGBgRf/vXF"
        "LdPVtsn/p7kCbWCdXzL1RjjRY2mBXdkp/uxwnZ2epYE6LWrlJvWMgcfJY2/Ex+BBOf4EEWrn82z5Hj/oKh+O0yxBH3hje4zNV2m/"
        "pkjX1TZHynW9HKluJMnKp4w935DbtVvOC1mz93znkPHZeBbnwJgcEsOUXcLh/10NQsorQ6++DDhl8+wf3nmSdM7OpzAThmEWEl7t"
        "7XHscLXyNpPV7ohjBt7ZhFzOnjkk5h9BiCUDNCNvvleoFJkUbM/ljYkKbPoVEgontEko6psLHalJBb8+n6GPkMSYzzmizzP8jbb5"
        "WXORJ8LL9jM7sSirEFRMHmUjRIFu7LIT/Aoqr3Hnvtpuzdcp+6Fz43aSjaFDfHRIr+QZEzuSAPL4NkWjJQQv5pmKPOrlnPihLSzW"
        "9Pj40qASFU04Ppb1Mq1EcHCRDUjrcKbD0B4/qfb4Ka5QynASc9oDOSkldjJxzT12QQN8lk48OXeL1kPFKZElJsGdZmI0t2awo61o"
        "DgRhStVQkQv4EiBv0QPciY+CQEmzF3KCRr3EOZY161k20S8Brc8PMktHjJWDtHZHhq65EK6a8FXwi7H1OkzHXlSNx4qSvulEcjCc"
        "K5k6hufOWTeLtTMKvuKlSfHnfAcXnKxg1oS2qZHUO5SmB3MkVfG9IOreHQtwx/20JoGio3yoh5B8o8hzsdhn6kGHh+zs+TMO4LSp"
        "MzXq8w6xlkySf89rS8QYtYp2BSmlMMOOEcDVc6LRKk/YHw2JknZH8u+/xr+E4DC970aNtT4M/b1+cisqXP3+668RY0I2/fe17MT1"
        "WN2b3M3P/AzfcpJHjCESQ8Sc4lPhZGx+ZssZwmCQ8Qw4NWCX4OF98EpVD8QrrBEF0ZYc0ic8XtkuybTOynFcDQbOOm7YHbnnjv/9"
        "jVP5s8WmqkFSWDRk5r8tUpgm9edJ7mF+cqDufXOUkG8xl/k597VXtPv+qPkrUD4SlQd488zGcwkmBWNJmvQnUeHvP/9XyWUuh/nC"
        "4e1XxPlBva3+cJOhW6DlLDLUzB7b4kXHQYW5oluEsxGueLizErvqRxaxhItO7JGdha1oowpisMn/rlc5+BQhvVKIMExo/0Oih9OV"
        "1/p9kqpoQqX62tJSQvPi35vD5MrS0gDBZyjSxaWtc97D8PZFuci86UbW7BkuMQaqOeHD45ykGRfNMy8DdAsDoVlhuMGV6tPprzfK"
        "IJPIxyXbZ2MqFRdNDU6aITeDh7QKkkVoKtbXY0+6NuWcqYU8nKfLV6gL+nvyZOwatTi+9iX69pM0WDFK/Gtq3aK36OUWXsIK1hZa"
        "iyxv1+mHO3zVN5le9AbLK/NyfsGWqTHlVwKhU0gOaeu3TXD6Hm+Wx/bIno2HR2L7nAQDu3pclyVB5xo2dS/uiFzK20R2e6RHvu9q"
        "kDEv0cKihK8qXDgTWnkef1+RNCX0E0DwDOJrYEaTUymwDzf0Ta4XBhzCb/dqYCWiNoJmxJAVXQyu+HING4cw3itIkyMDDzf8Fids"
        "k1fPRuVsNc41iIZ9o4n2GRP7JeAfrSVew9sl4N9ZnhZfburlZiqPFgnX1CE/jgQH50XIowF6a4OVAm3schXdAqWrEb5os4yzO8Di"
        "qr5jc2Aw3gTAtBUgTXysUIJ+AmKgsy/wdCf5KzihC88X15t+3He9u8HvIIGJJlrA3Ow+wuv0DJ3IZK33FP3zk6lYpu+9s8nvbJZj"
        "+SDvnU1+Z5N2pXzeqVOeFUXrGVmF3h4PlPjbargzZLt8HJywe8CRuKqWPbQFlEDT0bE4KEQN25PSDo+cNe1TDrjfUcJvAnMesyGD"
        "OTuXn1EbWaw0u2/ySEavRjNnYAnvo4hAc62RFAoDooQM1gHC8Gl9CqibTuvxKtcPe0mQmxMxoqzAQJBQ+zsXLbiuaJ1i2PhlH66v"
        "gL8EY0/5e6+esCwLFp7afi3ZfaBb9m2lX7bNezBkC9q+F7Z7L7tPV7mKJC3tgCgefe5g4b1F+kYSwfrARv7oVRTyks8fMF10V+8t"
        "Bjv5BM+cgCjvv8JfUuKL2HzVVtQqRu9xvDg/gIWw1a8GA5z0BzAhp9tWc3OAIxpkGTRi5O1wBFLh1S/JTYwR1DY0q2WKCrxbjNSC"
        "JQwAL7XQp3f9nqnNoISAb66mS8PTU64H0bc7sirEyPDBzSpvY3u9Xg24Iu98ZXpKAWzTlWrAI5ko+E1tr2LhNsH2v3eyLu24vift"
        "4oTUa1EhLb+6o1P11vJk0mm2ah3elxeuvf3GuxfeOv/u1deu0+P843PLdXpUQOHN67yD3Mko8X4aweWMyC39EnI/9Us4/VNhaJqT"
        "duWAa4Fp0ScKs6cfhCb0kvL8rexGKRhWTyAEDZ0RAaDFdzDkjJMAcIpiJs/bV6DvgFTw3ai8sXQmjl55BZlKf6L3sc30WYOfTfMz"
        "fVRZjF59NXKpxOGS7Z48yaY7PDmT+4B7W5oPWITvtn3+RUVqm4eSDIipIMvaO5xoZo8Djp7Km5o9A+5fPjZH2HC927+Z9HOXu9Hv"
        "9q4u12vHWfDzbVLDk2Z23WfizFKXzUKbJaa+2LzZ2ygN1uo17qNQEETYjDNrnfdIlp4b8Fm7lwwm+OVKAij/kSWxL0T9sMZMX3sU"
        "4HPAcr8BWDXpuwtSiUng6RaCxMPrsRbgCUs+OCX2nnBMZmustkFi/PJJPuy7PdZiCk1YCtiC4lbgeBunORCosknEgjW7dfxbIRgz"
        "jZny/F87890+"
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
