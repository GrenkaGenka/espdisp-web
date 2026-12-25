// Сверка web/espd.js с эталоном host/espdisp/proto.py: node web/tests/proto.test.mjs
// Векторы (web/tests/vectors.json) — генерируются Python-реализацией.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as espd from "../espd.js";

const hex = (s) => Uint8Array.from(s.match(/../g) ?? [], (h) => parseInt(h, 16));
const toHex = (b) => Buffer.from(b).toString("hex");
const cases = JSON.parse(readFileSync(new URL("./vectors.json", import.meta.url)));

let n = 0;
for (const c of cases) {
  const p = hex(c.payload);
  const built = espd.build(c.type, p, { frameId: c.fid, w: c.w, h: c.h, enc: c.enc });
  assert.equal(toHex(built), c.built, `build type ${c.type} len ${p.length}`);
  // обратный путь: поток из двух пакетов, порезанный на куски
  const parser = new espd.StreamParser();
  const stream = new Uint8Array([...built, ...built]);
  const got = [];
  for (let i = 0; i < stream.length; i += 777) got.push(...parser.feed(stream.subarray(i, i + 777)));
  assert.equal(got.length, 2);
  assert.equal(toHex(got[0].payload), c.payload);
  assert.equal(got[0].frameId, c.fid);
  n++;
}
// битый CRC отбрасывается
const bad = espd.buildRaw(espd.PING, new Uint8Array([1, 2, 3]));
bad[17] ^= 1;
assert.equal(espd.parse(bad), null);
assert.equal(espd.crc32(new TextEncoder().encode("123456789")), 0xcbf43926);

// адаптивное качество — те же сценарии, что host/tests/test_adapt.py
let a = new espd.AdaptiveQuality(50, 95, 40, 95);
assert.deepEqual([0, 1, 2].map(() => a.update(30, 0.9)), [85, 75, 65]);
a = new espd.AdaptiveQuality(30, 95, 40, 95);
assert.deepEqual([0, 1, 2, 3].map(() => a.update(0, 0.97)), [95, 95, 95, 95]);
// Wi-Fi: байты от host/espdisp/proto.py
assert.equal(toHex(espd.wifiSetPayload("Дом-5G", "secret123")), "00d094d0bed0bc2d35470000000000000000000000000000000000000000000000007365637265743132330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
assert.throws(() => espd.wifiSetPayload("net", "short"));
assert.equal(espd.wifiSetPayload("", "", false, espd.WIFI_STOP).length, 99);  // управление радио без сети
assert.equal(espd.wifiSetPayload("", "", false, espd.WIFI_START)[0], 2);
const ws = espd.parseWifiStatus(hex("0202cd06c0a8014d00000000d094d0bed0bc000000000000000000000000000000000000000000000000000000"));
assert.deepEqual([ws.state, ws.source, ws.rssi, ws.channel, ws.ip, ws.ssid], [2, 2, -51, 6, "192.168.1.77", "Дом"]);
const sr = espd.parseScanResult(hex("020301ba0b01d0a1d0b5d182d18c00000000000000000000000000000000000000000000000000"));
assert.deepEqual([sr.index, sr.count, sr.flags, sr.rssi, sr.channel, sr.secure, sr.ssid], [2, 3, 1, -70, 11, true, "Сеть"]);
// UDP-фрагменты: WsLink.sendFrame режет так же, как host/espdisp/proto.py build_udp_frame
const uf = JSON.parse(readFileSync(new URL("./udp_frag.json", import.meta.url)));
const sent = [];
const wl = new espd.WsLink("test");
wl.alive = true; wl.ws = { readyState: 1, bufferedAmount: 0, send: (b) => sent.push(toHex(b)) };
globalThis.WebSocket ??= { OPEN: 1 };
await wl.sendFrame(513, hex(uf.payload), 160, 128, espd.ENC_JPEG);
assert.deepEqual(sent, uf.frames);
// область (x, y) — сцены шлют только изменившиеся прямоугольники; во всех фрагментах одинаковые x/y
sent.length = 0;
await wl.sendFrame(7, new Uint8Array(3000), 64, 16, espd.ENC_RAW565, 0, 416, 304);
const frags = sent.map((h) => espd.parse(hex(h)));
assert.equal(frags.length, 3);
for (const f of frags) assert.deepEqual([f.x, f.y, f.w, f.h, f.enc, f.frameId], [416, 304, 64, 16, espd.ENC_RAW565, 7]);
// waitAck: статус по frameId, null — если ACK не пришёл
const ackPkt = (fid, st) => ({ type: espd.ACK, payload: new Uint8Array([fid & 0xff, fid >> 8, st, 1, 0, 0, 0, 0]) });
const waitOk = wl.waitAck(7, 1000), waitNone = wl.waitAck(8, 20);
wl._handle(ackPkt(7, espd.ACK_DROPPED));
assert.equal(await waitOk, espd.ACK_DROPPED);
assert.equal(await waitNone, null);

// растяжение: кадр в 2^s раз меньше экрана (как proto.scaled_src)
assert.deepEqual([0, 1, 2].map((s) => espd.scaledSrc(240, s)), [240, 120, 60]);
// ×1.5 (ILI9486 480×320): 320×213
assert.deepEqual([espd.scaledSrc(480, espd.FRAME_SCALE_3_2), espd.scaledSrc(320, espd.FRAME_SCALE_3_2)], [320, 213]);
console.log(`OK: ${n} векторов + CRC/адаптация + Wi-Fi + UDP-фрагменты (${uf.frames.length}) + области x/y и waitAck + растяжение`);

// DIAG: EspdDiag (reference/proto.h) — 6 × u32 LE, затем wifi_state, buf_kb = 26 Б
{
  const p = new Uint8Array(26), d = new DataView(p.buffer);
  [120, 2, 3, 850, 98304, 61440].forEach((v, i) => d.setUint32(i * 4, v, true));
  p.set([espd.WIFI_STOPPED, 24], 24);
  const g = espd.parseDiag(p);
  assert.deepEqual(
    [g.framesRx, g.decodeErrors, g.nackSent, g.rxProcPeakUs, g.minFreeHeap, g.largestBlock, g.wifiState, g.bufKb],
    [120, 2, 3, 850, 98304, 61440, espd.WIFI_STOPPED, 24]);
  // payload внутри пакета (не с нуля буфера): разбор по byteOffset
  const pkt = espd.parse(espd.buildRaw(espd.DIAG, p));
  assert.equal(espd.parseDiag(pkt.payload).largestBlock, 61440);
  console.log("OK: DIAG");
}

// DIAG прошивки ILI9486: 10 × u32 LE (ещё счётчики UART и пик кольца), затем wifi_state, buf_kb, buf_flags, buf_largest_kb = 44 Б
{
  const p = new Uint8Array(44), d = new DataView(p.buffer);
  [120, 2, 5, 6, 7, 3, 4096, 850, 98304, 61440].forEach((v, i) => d.setUint32(i * 4, v, true));
  p.set([espd.WIFI_STOPPED, 24, 4, 60], 40);
  const g = espd.parseDiag(p);
  assert.deepEqual(
    [g.framesRx, g.decodeErrors, g.uartFifoOvf, g.nackSent, g.rxProcPeakUs, g.minFreeHeap, g.largestBlock, g.wifiState, g.bufKb, g.bufLargestKb],
    [120, 2, 5, 3, 850, 98304, 61440, espd.WIFI_STOPPED, 24, 60]);
  console.log("OK: DIAG 44 Б");
}

// дисплеи: профиль по размеру экрана из CAPS — при любом повороте
{
  assert.equal(espd.displayForSize(240, 240).ctrl, "ST7789");
  assert.equal(espd.displayForSize(480, 320).ctrl, "ILI9486");
  assert.equal(espd.displayForSize(320, 480).ctrl, "ILI9486");
  assert.equal(espd.displayForSize(160, 128), null);
  assert.equal(espd.displayById("нет такого"), espd.DISPLAYS[0]);
  assert.equal(new Set(espd.DISPLAYS.map((d) => d.id)).size, espd.DISPLAYS.length);
  for (const d of espd.DISPLAYS) assert.ok(d.q >= 40 && d.q <= 95 && d.baud > 0 && d.usb.length, d.id);
  console.log("OK: дисплеи");
}
