// ==== Выпуск 2.1: QOI-565, пакетный FRAME, новые пакеты, хвост CAPS ====
// Векторы web/tests/ext_vectors.json (одна запись на строку) читает и C-тест reference/fw/test: декодер платы
// обязан давать те же байты. Перегенерация после осознанной смены формата: UPDATE_VECTORS=1 node web/tests/proto.test.mjs
{
  const { writeFileSync } = await import("node:fs");
  const rnd = (s) => () => ((s = (s * 1664525 + 1013904223) >>> 0) / 4294967296);
  const be = (vals) => { const b = new Uint8Array(vals.length * 2); vals.forEach((v, i) => { b[2 * i] = v >> 8; b[2 * i + 1] = v & 255; }); return b; };
  const c565 = (r, g, b) => ((r & 31) << 11) | ((g & 63) << 5) | (b & 31);
  const img = (w, h, f) => { const v = []; for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) v.push(f(x, y)); return { w, h, px: be(v) }; };
  // Операции потока — для проверки, что векторы покрывают все теги
  const ops = (q) => {
    const st = { INDEX: 0, DIFF: 0, LUMA: 0, RUN: 0, RUNL: 0, LIT: 0 };
    for (let p = 0; p < q.length;) {
      const b = q[p++];
      if (b < 0x40) st.INDEX++; else if (b < 0x80) st.DIFF++; else if (b < 0xc0) { st.LUMA++; p++; }
      else if (b < 0xe0) st.RUN++; else if (b < 0xf0) { st.RUNL++; p++; } else { st.LIT++; p += 2 * ((b & 15) + 1); }
    }
    return st;
  };
  const R = rnd(565);
  const segs = (w, h, list) => {  // серии заданной длины: проверка границ 32/33/4128/4129
    const v = []; let k = 0;
    for (const [c, n] of list) for (let i = 0; i < n; i++) v.push(c);
    while (v.length < w * h) v.push(c565(k++ & 31, 0, 0));
    return { w, h, px: be(v.slice(0, w * h)) };
  };
  const pal = [0x0000, 0xffff, 0xfd20, 0x4e19, 0x1082, 0x8410, 0xf800, 0x07e0];
  const bayer = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5];
  const images = {
    "1x1 чёрный": img(1, 1, () => 0),
    "1x1 белый": img(1, 1, () => 0xffff),
    "3x2 нечётный": img(3, 2, (x, y) => c565(x * 9, y * 20, 31 - x)),
    "серии 32/33/4128/4129 через строки": segs(240, 40, [[0x1234, 1], [0x0000, 32], [0x1234, 33], [0xffff, 4128], [0x0001, 4129], [0x7bef, 62], [0x0000, 1]]),
    "сплошная заливка 240x60": img(240, 60, () => 0x18e3),
    "градиент DIFF": img(64, 8, (x, y) => c565(x >> 2, x >> 1, (x + y) >> 2)),
    "градиент LUMA": img(64, 8, (x, y) => c565((x * 3) & 31, (x * 5 + y) & 63, (x * 2) & 31)),
    "переход через модуль": img(32, 4, (x, y) => c565(x & 1 ? 31 : 0, (x + y) & 1 ? 63 : 0, x & 2 ? 0 : 31)),
    "шум (литералы)": img(37, 11, () => (R() * 65536) | 0),
    "палитра 8 (индекс)": img(48, 16, () => pal[(R() * 8) | 0]),
    "кольцо со сглаживанием": img(64, 64, (x, y) => {
      const d = Math.abs(Math.hypot(x - 31.5, y - 31.5) - 24), a = Math.max(0, Math.min(1, 3 - d)) * Math.min(1, 2.5 - d / 2);
      const k = Math.max(0, a); return c565(Math.round(31 * k), Math.round(44 * k), Math.round(2 * k));
    }),
    "дизер Байера по градиенту": img(240, 16, (x, y) => {
      const t = bayer[(y & 3) * 4 + (x & 3)] / 16, v = x / 239 * 255;
      const q = (val, bits) => Math.min((1 << bits) - 1, Math.floor(val / 256 * (1 << bits) + t));
      return c565(q(v * 0.2, 5), q(v * 0.6, 6), q(v, 5));
    }),
    "текст и плашки 240x40": img(240, 40, (x, y) => {
      if (y > 30) return 0x1082;
      if (x > 8 && x < 120 && y > 6 && y < 26 && ((x * 7 + y * 3) % 11 < 4)) return [0xffff, 0xce59, 0x8410][(x + y) % 3];
      return x > 160 ? c565(31, (y * 2) & 63, 0) : 0x0000;
    }),
  };

  const vectors = [];
  const total = { INDEX: 0, DIFF: 0, LUMA: 0, RUN: 0, RUNL: 0, LIT: 0 };
  for (const [name, im] of Object.entries(images)) {
    const q = espd.encodeQoi565(im.px, im.w, im.h);
    assert.deepEqual(espd.decodeQoi565(q, im.w, im.h), im.px, `QOI-565 туда-обратно: ${name}`);
    for (const [k, v] of Object.entries(ops(q))) total[k] += v;
    vectors.push({ kind: "qoi", name, w: im.w, h: im.h, px: toHex(im.px), qoi: toHex(q) });
  }
  for (const [k, v] of Object.entries(total)) assert.ok(v > 0, `векторы QOI-565 не покрывают ${k}`);
  // сжатие: заливка — несколько RUNL подряд; шум — около 2 Б на пиксель
  assert.ok(vectors.find((v) => v.name.startsWith("сплошная")).qoi.length / 2 < 12);
  const noise = vectors.find((v) => v.name.startsWith("шум"));
  assert.ok(noise.qoi.length / 2 <= 37 * 11 * 2.1, `шум: ${noise.qoi.length / 2} Б`);  // ≈ 2 Б/пиксель + теги групп
  // случайные картинки разной структуры и размера
  for (let t = 0; t < 300; t++) {
    const w = 1 + ((R() * 70) | 0), h = 1 + ((R() * 20) | 0), mode = t % 4;
    const im = img(w, h, (x) => mode === 0 ? (R() * 65536) | 0 : mode === 1 ? pal[(R() * 3) | 0]
      : mode === 2 ? (R() < 0.9 ? 0 : (R() * 65536) | 0) : c565(x + ((R() * 3) | 0), x * 2, 31 - x));
    assert.deepEqual(espd.decodeQoi565(espd.encodeQoi565(im.px, w, h), w, h), im.px, `QOI-565 случайный ${t}`);
  }
  // ошибки формата: обрезан, лишний байт, серия за концом кадра
  const qv = espd.encodeQoi565(images["текст и плашки 240x40"].px, 240, 40);
  assert.throws(() => espd.decodeQoi565(qv.subarray(0, qv.length - 1), 240, 40), /кончились/);
  assert.throws(() => espd.decodeQoi565(new Uint8Array([...qv, 0]), 240, 40), /лишних/);
  assert.throws(() => espd.decodeQoi565(new Uint8Array([0xc0 | 4]), 2, 2), /серия за концом/);
  assert.throws(() => espd.decodeQoi565(new Uint8Array([0xf1, 1, 2, 3, 4]), 1, 1), /литералы за концом/);
  assert.equal(espd.encodeQoi565(new Uint8Array(0), 0, 0).length, 0);

  // пакетный FRAME: таблица, данные подряд, охватывающий прямоугольник с учётом растяжения
  const q1 = espd.encodeQoi565(images["3x2 нечётный"].px, 3, 2);
  const batch = espd.buildBatch([
    { x: 10, y: 20, w: 3, h: 2, enc: espd.ENC_QOI565, data: q1 },
    { x: 200, y: 5, w: 4, h: 2, enc: espd.ENC_RAW565, flags: 1, data: new Uint8Array(16).fill(0xab) },
  ]);
  assert.deepEqual([batch.x, batch.y, batch.w, batch.h], [10, 5, 198, 17]);
  assert.equal(batch.payload.length, 4 + 2 * 16 + q1.length + 16);
  const back = espd.parseBatch(batch.payload);
  assert.deepEqual(back.map((r) => [r.x, r.y, r.w, r.h, r.enc, r.flags, r.data.length]), [[10, 20, 3, 2, espd.ENC_QOI565, 0, q1.length], [200, 5, 4, 2, espd.ENC_RAW565, 1, 16]]);
  assert.deepEqual(espd.decodeQoi565(back[0].data, 3, 2), images["3x2 нечётный"].px);
  assert.throws(() => espd.parseBatch(new Uint8Array([...batch.payload, 0])), /лишние/);
  assert.throws(() => espd.buildBatch([{ x: 0, y: 0, w: 1, h: 1, enc: espd.ENC_BATCH, data: new Uint8Array(0) }]), /не вкладывается/);
  assert.throws(() => espd.buildBatch(new Array(17).fill({ x: 0, y: 0, w: 0, h: 0, enc: 0, data: new Uint8Array(0) })));
  const bpkt = espd.parse(espd.buildRaw(espd.FRAME, batch.payload, { frameId: 9, x: batch.x, y: batch.y, w: batch.w, h: batch.h, enc: espd.ENC_BATCH }));
  assert.deepEqual([bpkt.enc, bpkt.x, bpkt.w], [espd.ENC_BATCH, 10, 198]);
  vectors.push({ kind: "batch", payload: toHex(batch.payload), qoi_rect_px: toHex(images["3x2 нечётный"].px) });

  // новые пакеты ПК -> плата: байты сверяет и C-тест (memcpy в структуры reference/proto.h)
  const ts = espd.timeSetPayload({ unixMs: 1795000000123, offsetMin: 180, tz: "MSK-3", flags: espd.TF_SAVE_TZ });
  assert.equal(ts.length, 60);
  assert.deepEqual(espd.parseTimeSet(ts), { unixMs: 1795000000123, offsetMin: 180, flags: 1, tz: "MSK-3" });
  const tsNeg = espd.timeSetPayload({ unixMs: 0, offsetMin: -300, tz: "" });
  assert.equal(espd.parseTimeSet(tsNeg).offsetMin, -300);
  assert.throws(() => espd.timeSetPayload({ tz: "x".repeat(48) }), /tz/);
  assert.match(espd.posixTz(), /^$|^<[+-]\d{2,4}>-?\d+(:\d\d)?$/);
  const ms = espd.modeSetPayload({ mode: espd.MODE_LOCAL, holdAfterS: 7, localAfterS: espd.LOCAL_NEVER, fadeMs: 150, screen: "clock7" });
  assert.equal(ms.length, 40);
  assert.deepEqual(espd.parseModeSet(ms), { mode: 2, flags: espd.MF_SCREEN_RESET, holdAfterS: 7, localAfterS: 0xffff, fadeMs: 150, screen: "clock7" });
  const bl = espd.backlightPayload({ level: 128, fadeMs: 300, flags: espd.BL_DISPLAY_ON });
  assert.deepEqual([bl.length, ...Object.values(espd.parseBacklight(bl))], [8, 128, 4, 300]);
  assert.throws(() => espd.backlightPayload({ level: 256 }));
  // LCD_CMD: белый список как на плате
  assert.equal(toHex(espd.lcdCmdPayload(0x28)), "2800");
  assert.equal(toHex(espd.lcdCmdPayload(0x36, [0x40], espd.LCD_SAVE)), "360140");
  assert.equal(toHex(espd.lcdCmdPayload(0xc6, [0x01])), "c60001");
  assert.equal(espd.lcdCmdPayload(0xe0, new Array(14).fill(0x10)).length, 16);
  assert.throws(() => espd.lcdCmdPayload(0x2c), /белом списке/);              // RAMWR — только прошивка
  assert.throws(() => espd.lcdCmdPayload(0x01), /белом списке/);              // SWRESET
  assert.throws(() => espd.lcdCmdPayload(0x36, [0x20]), /зеркала/);           // MV — поворот, не зеркало
  assert.throws(() => espd.lcdCmdPayload(0xe0, [1, 2]), /14/);
  assert.throws(() => espd.lcdCmdPayload(0x26, [3]), /значение/);
  assert.throws(() => espd.lcdCmdPayload(0x28, [], espd.LCD_SAVE), /не сохраняется/);
  assert.equal(toHex(espd.lcdCmdPayload(0, [], espd.LCD_FORGET)), "0002");
  for (const [name, p] of Object.entries({ TIME_SET: ts, MODE_SET: ms, BACKLIGHT: bl, LCD_MADCTL: espd.lcdCmdPayload(0x36, [0x40], espd.LCD_SAVE) }))
    vectors.push({ kind: "payload", name, hex: toHex(p) });

  // плата -> ПК: байты, которые собирает C-тест из структур proto.h
  const boardHex = {
    STATE: "0300020540010700ffff9600636c6f636b370000000000000000000000000000000000000000000000000000",
    INPUT: "0005e903bc020000",
    RESULT: "34121a0626000000efbeadde",
    CAPS64: "f000f0000007030a00600000" + toHex(new TextEncoder().encode("c3-st7789-240")).padEnd(48, "0") +
      toHex(new TextEncoder().encode("0.9.0")).padEnd(32, "0") + "1f000000" + "01038001" + "8003" + "0002",
  };
  assert.deepEqual(Object.values(boardHex).map((h) => h.length / 2), [44, 8, 12, 64]);  // sizeof в proto.h
  const st = espd.parseState(hex(boardHex.STATE));
  assert.deepEqual(st, { active: 3, mode: 0, timeState: 2, screenEpoch: 5, backlight: 0x40, reason: espd.SR_FRAME,
    holdAfterS: 7, localAfterS: 0xffff, fadeMs: 150, screen: "clock7" });
  assert.deepEqual(espd.parseInput(hex(boardHex.INPUT)), { source: 0, event: espd.EV_LONG, seq: 1001, value: 700 });
  assert.deepEqual(espd.parseResult(hex(boardHex.RESULT)), { reqId: 0x1234, reqType: espd.LCD_CMD, status: espd.RES_DENIED, arg0: 0x26, arg1: 0xdeadbeef });
  const caps = espd.parseCaps(hex(boardHex.CAPS64));
  assert.deepEqual([caps.width, caps.encMask, caps.profile, caps.firmware, caps.features, caps.apiMinor, caps.active, caps.backlight, caps.inputMask, caps.fsTotalKb, caps.fsFreeKb],
    [240, 0x07, "c3-st7789-240", "0.9.0", 0x1f, 1, 3, 128, 1, 896, 512]);
  assert.ok(espd.hasEnc(caps, espd.ENC_QOI565) && espd.hasEnc(caps, espd.ENC_RAW565) && !espd.hasEnc(caps, espd.ENC_BATCH));
  assert.ok(espd.hasFeature(caps, espd.F_MODE) && espd.hasFeature(caps, espd.F_INPUT) && !espd.hasFeature(caps, espd.F_FILES));
  // старый CAPS (52 Б) и обрезанный: всё новое — нули, ничего не включается
  const old = espd.parseCaps(hex(boardHex.CAPS64).subarray(0, 52));
  assert.deepEqual([old.width, old.firmware, old.features, old.apiMinor, old.backlight], [240, "0.9.0", 0, 0, 255]);
  assert.ok(!espd.hasFeature(old, espd.F_TIME) && !espd.hasFeature(null, espd.F_TIME));
  assert.equal(espd.parseCaps(hex(boardHex.CAPS64).subarray(0, 10)).maxPayload, 0);
  for (const [name, h] of Object.entries(boardHex)) vectors.push({ kind: "board", name, hex: h });
  // номера кодировок — как ESPD_ENC_* в reference/proto.h
  assert.deepEqual([espd.ENC_RAW565, espd.ENC_JPEG, espd.ENC_QOI565, espd.ENC_BATCH], [0, 1, 2, 3]);

  // связь: запросы ждут RESULT по (тип, номер), STATE и INPUT разбираются, без бита в CAPS — не шлём
  const pk = (type, payload, fid = 0) => espd.parse(espd.buildRaw(type, payload, { frameId: fid }));
  const link = new espd.WsLink("test");
  const out = [];
  link.alive = true; link.ws = { readyState: 1, bufferedAmount: 0, send: (b) => out.push(espd.parse(b)) };
  link.caps = old;
  assert.equal(await link.timeSet(), null);
  assert.equal(out.length, 0);
  link.caps = caps;
  const pend = link.lcdCmd(0x28);
  await Promise.resolve();
  const req = out.at(-1);
  assert.deepEqual([req.type, toHex(req.payload)], [espd.LCD_CMD, "2800"]);
  const res = new Uint8Array(12); new DataView(res.buffer).setUint16(0, req.frameId, true); res[2] = espd.LCD_CMD; res[3] = espd.RES_OK;
  link._handle(pk(espd.RESULT, res, req.frameId));
  assert.equal((await pend).status, espd.RES_OK);
  assert.equal(await link.request(espd.BACKLIGHT, espd.backlightPayload(), 20), null);  // нет ответа — null
  const seen = [];
  link.onInput = (e) => seen.push(e.event);
  link._handle(pk(espd.INPUT, hex(boardHex.INPUT)));
  link._handle(pk(espd.INPUT, hex(boardHex.INPUT)));  // повтор того же seq
  assert.deepEqual(seen, [espd.EV_LONG]);
  link._handle(pk(espd.STATE, hex(boardHex.STATE)));
  assert.equal(link.state.active, espd.ACT_LOCAL);
  assert.ok(espd.ackShown(espd.ACK_SCREEN_RESET) && !espd.ackShown(espd.ACK_DROPPED));
  clearInterval(link.keepalive);

  // файл векторов: одна запись на строку (C-тест читает построчно)
  const vfile = new URL("./ext_vectors.json", import.meta.url);
  const text = "[\n" + vectors.map((v) => JSON.stringify(v)).join(",\n") + "\n]\n";
  if (process.env.UPDATE_VECTORS) writeFileSync(vfile, text);
  assert.equal(readFileSync(vfile, "utf8"), text, "ext_vectors.json устарел: UPDATE_VECTORS=1 node web/tests/proto.test.mjs");

  // размеры QOI-565 для отчёта
  const sz = vectors.filter((v) => v.kind === "qoi").map((v) => `${v.name} ${v.w}×${v.h}: ${v.px.length / 2} → ${v.qoi.length / 2} Б`);
  if (process.env.VERBOSE) console.log(sz.join("\n"));
  console.log(`OK: выпуск 2.1 — QOI-565 (${Object.keys(images).length} векторов + 300 случайных), BATCH, TIME/MODE/STATE/BACKLIGHT/LCD_CMD/INPUT/RESULT, CAPS 64 Б`);
}
