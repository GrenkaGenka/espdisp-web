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

// ×1.5: кадр 320×213 для экрана 480×320 (как proto.scaled_src), плата растягивает пару в 3 — кадр ложится в экран
const outLen = (n, s) => (s === espd.FRAME_SCALE_3_2 ? 3 * (n >> 1) + 2 * (n & 1) : n << s);
assert.deepEqual([espd.scaledSrc(480, 3), espd.scaledSrc(320, 3)], [320, 213]);
for (let n = 16; n < 600; n++) assert.ok(outLen(espd.scaledSrc(n, 3), 3) <= n, `×1.5 ${n}`);
assert.deepEqual([0, 1, 2].map((s) => espd.scaledSrc(480, s)), [480, 240, 120]);
assert.equal(espd.CAPS_SCALE_3_2 & 0x07, 0);  // не пересекается с битами кодировок
console.log(`OK: ${n} векторов + CRC/адаптация + Wi-Fi + UDP-фрагменты (${sent.length}) + ×1.5`);
