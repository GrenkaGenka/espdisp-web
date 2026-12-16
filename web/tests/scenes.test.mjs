// Сцены без браузера: что слать на плату (dirtyRects, RGB565), настройки, источники «Сейчас играет»,
// «Уведомления» и «Динамические уведомления» (скины на заглушке 2D-контекста, обработка обложки, белый список, очередь
// всплывающих уведомлений). node web/tests/scenes.test.mjs
import assert from "node:assert/strict";
import * as sc from "../scenes.js";

const W = 480, H = 320;
const frame = () => { const a = new Uint8ClampedArray(W * H * 4); for (let i = 3; i < a.length; i += 4) a[i] = 255; return a; };
const poke = (a, x, y, v = 200) => { a[(y * W + x) * 4] = v; };

// без изменений — ничего; без прошлого кадра — весь экран
let a = frame(), b = frame();
assert.deepEqual(sc.dirtyRects(a, b, W, H), []);
assert.deepEqual(sc.dirtyRects(a, null, W, H), [{ x: 0, y: 0, w: W, h: H }]);
// один пиксель — одна плитка 16×16
poke(a, 100, 50);
assert.deepEqual(sc.dirtyRects(a, b, W, H), [{ x: 96, y: 48, w: 16, h: 16 }]);
// две далёкие точки — две области, соседние плитки — одна
poke(a, 470, 310);
poke(a, 116, 50);
assert.deepEqual(sc.dirtyRects(a, b, W, H).sort((p, q) => p.x - q.x), [{ x: 96, y: 48, w: 32, h: 16 }, { x: 464, y: 304, w: 16, h: 16 }]);
// россыпь (стрелка часов) — не больше maxRects, все изменения покрыты
a = frame();
const pts = [];
for (let i = 0; i < 40; i++) { const x = (i * 97) % W, y = (i * 53) % H; poke(a, x, y); pts.push([x, y]); }
const rs = sc.dirtyRects(a, b, W, H);
assert.ok(rs.length <= 6);
for (const [x, y] of pts) assert.ok(rs.some((r) => x >= r.x && x < r.x + r.w && y >= r.y && y < r.y + r.h), `точка ${x},${y}`);
// почти всё изменилось — одна рамка
a = frame().fill(9);
assert.equal(sc.dirtyRects(a, b, W, H).length, 1);

// RGB565 big-endian, как ESPD_ENC_RAW565
const px = new Uint8ClampedArray([255, 255, 255, 255, 255, 0, 0, 255, 0, 255, 0, 255, 0, 0, 255, 255]);
assert.deepEqual([...sc.rgb565(px, 4, { x: 0, y: 0, w: 4, h: 1 })], [0xff, 0xff, 0xf8, 0x00, 0x07, 0xe0, 0x00, 0x1f]);
// дизеринг: градиент 8 бит -> уровни RGB565 в среднем точны (обрезка давала систематический недолёт), узор привязан к x, y кадра
{
  const GW = 64, GH = 8, g = new Uint8ClampedArray(GW * GH * 4);
  for (let y = 0; y < GH; y++) for (let x = 0; x < GW; x++) g.set([100, 100, 100, 255], (y * GW + x) * 4);
  const lv = (o) => { const out = []; for (let i = 0; i < o.length; i += 2) { const v = (o[i] << 8) | o[i + 1]; out.push([v >> 11, (v >> 5) & 63, v & 31]); } return out; };
  const whole = sc.rgb565(g, GW, { x: 0, y: 0, w: GW, h: GH });
  const mean = (c) => lv(whole).reduce((s, p) => s + p[c], 0) / (GW * GH);
  assert.ok(Math.abs(mean(0) - 100 * 31 / 255) < 0.1 && Math.abs(mean(1) - 100 * 63 / 255) < 0.1 && Math.abs(mean(2) - 100 * 31 / 255) < 0.1);
  // кусок из середины — те же байты, что в полном проходе (одинаковый узор на стыках)
  const part = sc.rgb565(g, GW, { x: 5, y: 3, w: 9, h: 4 });
  for (let y = 0; y < 4; y++) assert.deepEqual([...part.subarray(y * 18, (y + 1) * 18)], [...whole.subarray(((3 + y) * GW + 5) * 2, ((3 + y) * GW + 14) * 2)]);
  // без дизеринга — прежняя обрезка
  assert.deepEqual([...sc.rgb565(g, GW, { x: 0, y: 0, w: 2, h: 1 }, false)], [0x63, 0x2c, 0x63, 0x2c]);
  // чистые цвета и чёрный остаются точными в любой фазе узора
  for (const v of [0, 255]) { const f = new Uint8ClampedArray(16 * 4).fill(v); const o = sc.rgb565(f, 4, { x: 0, y: 0, w: 4, h: 4 }); assert.ok([...o].every((b) => b === (v ? 0xff : 0))); }
}
// вырезка и копирование области
const big = frame();
poke(big, 10, 20, 77);
const crop = sc.cropRgba(big, W, { x: 8, y: 20, w: 4, h: 2 });
assert.equal(crop[2 * 4], 77);
const dst = frame();
sc.copyRect(dst, big, W, { x: 8, y: 20, w: 4, h: 2 });
assert.equal(dst[(20 * W + 10) * 4], 77);

// досылка RAW565 после JPEG: плитки 16×16, экран 480×320 — 30×20 плиток
{
  const at = new Float64Array(30 * 20);
  sc.markTiles(at, 480, { x: 0, y: 0, w: 480, h: 320 }, 100);  // весь экран ушёл JPEG
  assert.deepEqual(sc.lossyRects(at, 480, 320, 99, 6144), [], "не затихло — не досылать");
  const all = sc.lossyRects(at, 480, 320, 100, 6144);
  assert.ok(all.every((r) => r.w * r.h <= 6144 && r.x % 16 === 0 && r.y % 16 === 0), "в лимите RAW и по плиткам");
  assert.equal(all.reduce((s, r) => s + r.w * r.h, 0), 480 * 320, "покрыт весь экран");
  for (const r of all) sc.markTiles(at, 480, r, 0);
  assert.ok(at.every((t) => t === 0));
  sc.markTiles(at, 480, { x: 32, y: 48, w: 64, h: 32 }, 5);   // 4×2 плитки
  sc.markTiles(at, 480, { x: 40, y: 50, w: 4, h: 4 }, 0);     // RAW поверх — плитка (2, 3) точная
  assert.deepEqual(sc.lossyRects(at, 480, 320, 10, 6144),
    [{ x: 48, y: 48, w: 48, h: 32 }, { x: 32, y: 64, w: 16, h: 16 }]);
  assert.deepEqual(sc.lossyRects(at, 480, 320, 10, 256).length, 7, "лимит в одну плитку");
  // RAW565 кусками: лампа Nixie, две лампы, полоса во всю ширину, край не кратен плитке
  const parts = (r, max) => {
    const ps = sc.rawParts(r, max);
    assert.ok(ps.every((p) => p.w * p.h <= Math.max(max, 256)), "в лимите");
    assert.equal(ps.reduce((s, p) => s + p.w * p.h, 0), r.w * r.h, "без дыр и наложений");
    return ps;
  };
  assert.deepEqual(parts({ x: 336, y: 112, w: 80, h: 96 }, 6144), [{ x: 336, y: 112, w: 80, h: 64 }, { x: 336, y: 176, w: 80, h: 32 }]);
  assert.equal(parts({ x: 272, y: 112, w: 144, h: 96 }, 6144).length, 3);
  assert.deepEqual(parts({ x: 0, y: 0, w: 480, h: 32 }, 6144).map((p) => [p.x, p.w, p.h]), [[0, 384, 16], [384, 96, 16], [0, 384, 16], [384, 96, 16]]);
  assert.deepEqual(parts({ x: 448, y: 304, w: 20, h: 10 }, 6144), [{ x: 448, y: 304, w: 20, h: 10 }]);
  assert.equal(parts({ x: 0, y: 0, w: 64, h: 64 }, 100).length, 16, "лимит меньше плитки — по плитке");
  const odd = new Float64Array(Math.ceil(100 / 16) * Math.ceil(40 / 16));
  sc.markTiles(odd, 100, { x: 0, y: 0, w: 100, h: 40 }, 1);
  assert.deepEqual(sc.lossyRects(odd, 100, 40, 1, 1e6), [{ x: 0, y: 0, w: 100, h: 40 }], "края не кратны плитке");
}

assert.deepEqual(sc.parseZones("Лондон=Europe/London; Asia/Tokyo"), [{ name: "Лондон", tz: "Europe/London" }, { name: "Tokyo", tz: "Asia/Tokyo" }]);

// настройки: умолчания, цвета из темы, проверка значений, экспорт и импорт
const mem = new Map();
const store = { get: (k) => mem.get(k) || "", set: (k, v) => mem.set(k, v) };
const s = new sc.Scene(store);
assert.deepEqual([s.sourceId, s.skinId, s.themeId], ["clock", "big", "night"]);
assert.equal(s.params().color, sc.THEMES.night.fg);
s.setParam("color", "#123456");
s.setParam("size", 500);          // за пределом — к максимуму
s.setParam("seconds", "never");   // нет такого варианта — не сохраняется
s.setParam("h24", "yes");         // не bool — не сохраняется
assert.deepEqual(s.saved(), { color: "#123456", size: 100 });
s.setTheme("amber");
s.setSkin("flip");
assert.equal(s.params().anim, true);
const exp = JSON.parse(JSON.stringify({ ...s.exportObj(), skin: "big", params: { size: 70, color: "", bogus: 1 } }));
const s2 = new sc.Scene(store);
assert.deepEqual([s2.skinId, s2.themeId], ["flip", "amber"]);  // выбор запомнился
s2.importObj(exp);
assert.deepEqual([s2.skinId, s2.saved()], ["big", { size: 70, color: "" }]);
assert.equal(s2.params().color, sc.THEMES.amber.fg);
assert.throws(() => s2.importObj({ espdisp: "scene", source: "weather", skin: "x" }));
assert.throws(() => s2.importObj({ hello: 1 }));
// у каждого скина умолчания проходят собственную проверку
for (const src of sc.SOURCES.filter((x) => !x.later)) for (const k of src.skins) {
  assert.ok(k.params.every((d) => d.type === "color" ? d.theme in sc.THEMES.night : d.def !== undefined), `${k.id}: умолчания`);
}


// ---------- несколько источников: выбор, запоминание скина по источнику, старый формат хранилища ----------
{
  const m = new Map(), st = { get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) };
  const a = new sc.Scene(st);
  assert.deepEqual([a.sourceId, a.skinId], ["clock", "big"]);
  a.setSkin("seg");
  a.setSource("media");
  assert.deepEqual([a.sourceId, a.skinId], ["media", "cover"]);
  a.setSkin("full");
  a.setSource("nope");
  assert.equal(a.sourceId, "media");
  a.setParam("progress", false);
  a.setSource("notify");
  assert.equal(a.skinId, "card");
  a.setSource("clock");
  assert.equal(a.skinId, "seg");  // у часов остался свой скин
  a.setSource("media");
  assert.equal(a.skinId, "full");
  assert.equal(a.params().progress, false);  // параметры — espd.scene.media.full
  assert.ok(m.has("espd.scene.media.full"));
  const b = new sc.Scene(st);  // новый запуск читает всё то же
  assert.deepEqual([b.sourceId, b.skinId], ["media", "full"]);
  b.setSource("clock");
  assert.equal(b.skinId, "seg");
  // старый формат {source, skin, theme}
  const old = new Map([["espd.scene", JSON.stringify({ source: "clock", skin: "flip", theme: "term" })]]);
  const o = new sc.Scene({ get: (k) => old.get(k) || "", set: (k, v) => old.set(k, v) });
  assert.deepEqual([o.sourceId, o.skinId, o.themeId], ["clock", "flip", "term"]);
  o.setSource("notify");
  o.setSource("clock");
  assert.equal(o.skinId, "flip");
  assert.equal(JSON.parse(old.get("espd.scene")).skins.clock, "flip");
  // мусор в хранилище не ломает
  for (const bad of ["{", "null", "[]", '{"source":"media","skins":{"media":"x"}}', '{"skins":5}']) {
    const g = new sc.Scene({ get: () => bad, set() {} });
    assert.ok(g.skin && g.source);
  }
  // импорт может сменить источник
  const c = new sc.Scene({ get: () => "", set() {} });
  c.importObj({ espdisp: "scene", source: "notify", skin: "feed", theme: "amber", params: { rows: 3, body: "no", bogus: 1 } });
  assert.deepEqual([c.sourceId, c.skinId, c.themeId], ["notify", "feed", "amber"]);
  assert.throws(() => c.importObj({ espdisp: "scene", source: "media", skin: "card" }));
  const ex = JSON.parse(JSON.stringify(c.exportObj()));
  assert.deepEqual({ ...ex, overlay: undefined }, { espdisp: "scene", version: 1, source: "notify", skin: "feed", theme: "amber", params: {}, overlay: undefined });
  assert.deepEqual([ex.overlay.on, ex.overlay.secs, ex.overlay.style], [true, 8, "shade"]);
}

// ---------- «Сейчас играет»: позиция досчитывается ----------
const track = { available: true, title: "T", position: 10, duration: 100, at: 1000000, playing: true };
assert.equal(sc.mediaPos(track, 1000000), 10);
assert.equal(sc.mediaPos(track, 1030000), 40);
assert.equal(sc.mediaPos(track, 1500000), 100);  // не дальше длительности
assert.equal(sc.mediaPos({ ...track, playing: false }, 1030000), 10);  // пауза
assert.equal(sc.mediaPos({ ...track, duration: 0 }, 1030000), 40);  // поток без длительности
assert.equal(sc.mediaPos(track, 980000), 0);  // часы ушли назад: не отрицательная
assert.equal(sc.mediaPos(null, 1), 0);
assert.equal(sc.fmtTime(187), "3:07");
assert.equal(sc.fmtTime(3723), "1:02:03");
assert.equal(sc.fmtTime(-5), "0:00");
assert.equal(sc.agoRu(10000), "только что");
assert.equal(sc.agoRu(5 * 60000), "5 мин назад");
assert.equal(sc.agoRu(3 * 3600000), "3 ч назад");
assert.equal(sc.agoRu(30 * 3600000), "вчера");
assert.equal(sc.agoRu(4 * 86400000), "4 дн. назад");
assert.equal(sc.agoRu(-1), "только что");
{  // через Scene: состояние скина строится из данных
  const mm = new Map(), s3 = new sc.Scene({ get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) });
  s3.setSource("media");
  const seen = [];
  const skin = { ...s3.skin, draw: (c, st) => seen.push(st), period: undefined };
  s3.draw(ctx(), 480, 320, 5, skin);  // нет данных
  s3.feed("media", { status: { available: true }, media: { ...track, at: 1000 }, cover: null, coverId: null });
  s3.draw(ctx(), 480, 320, 1000 + 20000, skin);
  s3.feed("media", { status: { available: false, reason: "нет пакета PyWinRT" }, media: null });
  s3.draw(ctx(), 480, 320, 1000, skin);
  s3.feed("media", { status: { available: true }, media: { available: true, title: "", at: 0 } });
  s3.draw(ctx(), 480, 320, 1000, skin);
  assert.deepEqual(seen.map((x) => x.mode), ["wait", "play", "off", "idle"]);
  assert.equal(seen[1].pos, 30);
  assert.equal(seen[2].reason, "нет пакета PyWinRT");
  // период: играет — раз в секунду, пауза и пусто — раз в минуту
  const sk = s3.skin;
  assert.equal(sk.period(s3.params(), seen[1]), 1000);
  assert.equal(sk.period(s3.params(), { ...seen[1], playing: false }), 60000);
  assert.equal(sk.period(s3.params(), seen[3]), 60000);
}

// ---------- белый список и список уведомлений ----------
{
  const notes = [{ id: "1", appId: "a.mail", app: "Почта" }, { id: "2", appId: "a.chat", app: "Чат" }, { id: "3", appId: "", app: "Без id" }, { id: "4", appId: "", app: "" }];
  assert.deepEqual(sc.allowedNotes(notes, []).map((n) => n.id), []);  // по умолчанию — ничего
  assert.deepEqual(sc.allowedNotes(notes, ["a.chat", "a.mail"]).map((n) => n.id), ["1", "2"]);
  assert.deepEqual(sc.allowedNotes(notes, ["Без id", "?"]).map((n) => n.id), ["3", "4"]);  // без appId — по имени, совсем без — "?"
  assert.deepEqual(sc.allowedNotes(notes, new Set(["a.mail"])).map((n) => n.id), ["1"]);
  let l = [];
  for (let i = 0; i < 60; i++) l = sc.mergeNote(l, { id: String(i) }, 50);
  assert.equal(l.length, 50);
  assert.equal(l[0].id, "10");
  assert.equal(sc.mergeNote(l, { id: "59" }), l);  // тот же id — список не меняется
}

// ---------- обработка обложки ----------
{
  const img = (w, h, f) => { const d = new Uint8ClampedArray(w * h * 4); for (let i = 0; i < w * h; i++) { const v = f(i % w, Math.floor(i / w)); d.set([v, v, v, 255], i * 4); } return { data: d, width: w, height: h }; };
  const poster = sc.posterize(img(64, 8, (x) => Math.round(x * 255 / 63)), 4);
  assert.deepEqual([...new Set(poster.data.filter((_, i) => i % 4 === 0))].sort((a, b) => a - b), [0, 85, 170, 255]);
  assert.ok(poster.data.every((v, i) => i % 4 !== 3 || v === 255));  // альфа не тронута
  assert.deepEqual([...sc.posterize(poster, 4).data], [...poster.data]);  // повторно — без изменений
  const dith = sc.dither(img(64, 8, (x) => Math.round(x * 255 / 63)));
  // значения лежат ровно на уровнях RGB565: плата (&0xf8 / &0xfc) получает их без искажений
  for (let i = 0; i < dith.data.length; i += 4) {
    const [r, g, b] = [dith.data[i], dith.data[i + 1], dith.data[i + 2]];
    assert.equal(Math.round(((r & 0xf8) >> 3) * 255 / 31), r);
    assert.equal(Math.round(((g & 0xfc) >> 2) * 255 / 63), g);
    assert.equal(Math.round(((b & 0xf8) >> 3) * 255 / 31), b);
  }
  // средний тон: узор — соседние пиксели разные, а среднее близко к исходному (без полос и сдвига)
  const mid = sc.dither(img(16, 16, () => 100), [4, 4, 4]);
  const vals = new Set(); let sum = 0;
  for (let i = 0; i < mid.data.length; i += 4) { vals.add(mid.data[i]); sum += mid.data[i]; }
  assert.equal(vals.size, 2);
  assert.ok(Math.abs(sum / 256 - 100) < 6, `среднее ${sum / 256}`);
  // чёрное и белое остаются самими собой
  const bw = sc.dither(img(8, 8, (x) => (x < 4 ? 0 : 255)));
  assert.ok(bw.data.every((v, i) => i % 4 === 3 || v === ((i / 4) % 8 < 4 ? 0 : 255)));
}

// ---------- перенос текста ----------
{
  const c = ctx();
  c.font = "500 20px sans";  // ширина знака в заглушке — 0.55 кегля = 11
  const w = (t) => c.measureText(t).width;
  assert.equal(sc.clean("  a\n\n b\t c  "), "a b c");
  assert.equal(sc.clean(null), "");
  assert.equal([...sc.clean("😀".repeat(500))].length, 400);
  assert.equal(sc.ellipsize(c, "коротко", 300), "коротко");
  const e = sc.ellipsize(c, "очень длинная строка которая не влезет", 110);
  assert.ok(e.endsWith("…") && w(e) <= 110, e);
  assert.equal(sc.ellipsize(c, "😀".repeat(50), 5), "…");  // даже один знак не влез — только многоточие
  const lines = sc.wrapText(c, "раз два три четыре пять шесть семь восемь девять десять", 120);
  assert.ok(lines.length > 2 && lines.every((l) => w(l) <= 120));
  assert.equal(lines.join(" "), "раз два три четыре пять шесть семь восемь девять десять");
  const cut = sc.wrapText(c, "раз два три четыре пять шесть семь восемь девять десять", 120, 2);
  assert.equal(cut.length, 2);
  assert.ok(cut[1].endsWith("…") && w(cut[1]) <= 120);
  const long = sc.wrapText(c, "Ы".repeat(100), 100);  // слово шире строки — по знакам
  assert.ok(long.length > 5 && long.every((l) => w(l) <= 100));
  assert.deepEqual(sc.wrapText(c, "", 100), []);
  assert.deepEqual(sc.wrapText(c, "   ", 100, 3), []);
  assert.ok(sc.wrapText(c, "слово", 1).length > 0);  // ширина меньше знака не зацикливает
}

// ---------- все скины активных источников рисуются на любых данных, внутри экрана ----------
/** Заглушка 2D-контекста: ничего не рисует, но разбирает шрифт, измеряет текст и запоминает, где стоит текст. */
function ctx() {
  const calls = { text: [] };
  const c = {
    calls, font: "10px sans", fillStyle: "#000", strokeStyle: "#000", lineWidth: 1, lineCap: "butt", lineJoin: "miter", textAlign: "left",
    textBaseline: "alphabetic", imageSmoothingQuality: "low",
    measureText(t) {
      const px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10;
      return { width: [...String(t)].length * px * 0.55, actualBoundingBoxAscent: px * 0.7, actualBoundingBoxDescent: 0 };
    },
    fillText(t, x, y) {
      const w = this.measureText(t).width, a = this.textAlign, m = this._m;
      const x0 = a === "center" ? x - w / 2 : a === "right" ? x - w : x, x1 = x0 + w;
      calls.text.push({ t, x0: m.e + m.a * x0, x1: m.e + m.a * x1, y: m.f + m.d * y });
    },
    _m: { a: 1, d: 1, e: 0, f: 0 }, _st: [],
    save() { this._st.push({ ...this._m }); }, restore() { this._m = this._st.pop() ?? { a: 1, d: 1, e: 0, f: 0 }; },
    translate(x, y) { this._m.e += this._m.a * x; this._m.f += this._m.d * y; }, scale(x, y) { this._m.a *= x; this._m.d *= y; },
    drawImage() { calls.images = (calls.images || 0) + 1; },
  };
  for (const m of ["fillRect", "beginPath", "arc", "roundRect", "rect", "clip", "transform", "moveTo",
    "lineTo", "closePath", "fill", "stroke", "strokeText", "strokeRect", "putImageData", "ellipse"]) c[m] = () => {};
  return c;
}

const LONG = "Очень длинное название без пробелов и с эмодзи 😀🎵 ".repeat(8) + "Ы".repeat(120);
const strings = ["", "Я", "Коротко", "Два слова", LONG, "строка\nс\nпереносами\tи табами", "😀", "😀".repeat(80)];
const cover = { width: 300, height: 200 };
const nowT = new Date(2026, 10, 1, 12, 34, 56).getTime();
const mkTrack = (title, artist, album, extra = {}) => ({ available: true, app: "Spotify", title, artist, album, playing: true, position: 83, duration: 215, at: nowT, ...extra });
const mkNote = (i, title, body, app, extra = {}) => ({ id: String(i), appId: `app${i % 3}`, app, title, body, time: nowT - i * 60000, recv: nowT - 2000, ...extra });

const mediaData = [undefined, { status: { available: false, reason: LONG, hint: "pip install x" } }, { status: { available: true }, media: null },
  { status: { available: true }, media: mkTrack("", "", "") }, { status: { available: true }, media: { available: false } }];
for (const t of strings) for (const ar of ["", "Исполнитель", LONG]) for (const al of ["", "Альбом", LONG]) {
  for (const cv of [null, cover]) mediaData.push({ status: { available: true }, media: mkTrack(t || "x", ar, al), cover: cv, coverId: cv ? "c1" : null });
}
mediaData.push({ status: { available: true }, media: mkTrack("Поток", "Радио", "", { duration: 0 }) });  // без длительности
mediaData.push({ status: { available: true }, media: mkTrack("Пауза", "A", "B", { playing: false, position: 9999 }) });
mediaData.push({ status: { available: true }, media: { title: "Мусор", position: "x", duration: null, at: "y" } });

const noteData = [undefined, { status: { available: false, reason: LONG } }, { status: { available: true }, items: [], allowed: 0 }, { status: { available: true }, items: [], allowed: 2 },
  { status: { available: true }, items: [mkNote(1, "", "только текст", "A")], allowed: 1 }, { status: { available: true }, items: [mkNote(1, "", "", "")], allowed: 1 },
  { status: { available: true }, items: [mkNote(1, "Старое", "из центра", "A", { recv: 0 })], allowed: 1 }];
for (const t of strings) for (const b of strings) {
  noteData.push({ status: { available: true }, allowed: 3, items: [mkNote(1, t, b, "Приложение"), mkNote(2, b, t, LONG), mkNote(3, t, b, ""), mkNote(4, "Короткое", "Текст", "Почта"), mkNote(5, t, b, "Почта")] });
}
noteData.push({ status: { available: true }, allowed: 9, items: Array.from({ length: 80 }, (_, i) => mkNote(i, `Заголовок ${i}`, `Текст ${i}`, `Прил ${i % 9}`)) });

let drawn = 0;
// часы — в разное время суток (до восхода, после заката, полночь, конец года)
const clockTimes = [nowT, new Date(2026, 11, 31, 23, 59, 59).getTime(), new Date(2026, 0, 5, 3, 0, 0).getTime(), new Date(2026, 5, 21, 0, 0, 1).getTime(),
  new Date(2026, 2, 1, 21, 0, 0).getTime()];
for (const [id, datas] of [["clock", [undefined]], ["media", mediaData], ["notify", noteData]]) {
  const mm = new Map(), s4 = new sc.Scene({ get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) });
  s4.setSource(id);
  for (const skin of s4.source.skins) {
    s4.setSkin(skin.id);
    // варианты настроек: умолчания, каждый bool наоборот, каждый вариант select, края range, все bool выключены
    const variants = [{}];
    for (const d of skin.params) {
      if (d.type === "bool") variants.push({ [d.key]: !d.def });
      if (d.type === "select") for (const [o] of d.options) variants.push({ [d.key]: o });
      if (d.type === "range") variants.push({ [d.key]: d.min }, { [d.key]: d.max });
      if (d.type === "text") variants.push({ [d.key]: "" }, { [d.key]: LONG }, { [d.key]: "78.2, 15.6" }, { [d.key]: "-33.9, 151.2" });
    }
    variants.push(Object.fromEntries(skin.params.filter((d) => d.type === "bool").map((d) => [d.key, false])));
    for (const v of variants) {
      s4.resetParams();
      for (const [k, x] of Object.entries(v)) s4.setParam(k, x);
      for (const [W, H] of [[480, 320], [320, 480]]) for (const data of datas) for (const at of id === "clock" ? clockTimes : [nowT]) {
        s4.feed(id, data);
        const c = ctx();
        const next = s4.draw(c, W, H, at, skin, {});
        assert.ok(next > 0 && next <= 61000, `${id}/${skin.id}: период ${next}`);
        for (const x of c.calls.text) {
          const where = `${id}/${skin.id} ${W}x${H} ${JSON.stringify(v)}: «${x.t.slice(0, 20)}» x ${x.x0.toFixed(0)}..${x.x1.toFixed(0)} y ${x.y}`;
          assert.ok(x.x0 >= -1 && x.x1 <= W + 1, `за краем по ширине: ${where}`);
          assert.ok(x.y >= 0 && x.y <= H + 1, `за краем по высоте: ${where}`);
        }
        drawn++;
      }
      s4.draw(ctx(), 480, 320, nowT, skin, {}, true);  // миниатюра: образец данных
      drawn++;
    }
  }
}
// и с OffscreenCanvas (обработка обложки в браузере): заглушка с getImageData
{
  const had = "OffscreenCanvas" in globalThis, prev = globalThis.OffscreenCanvas, made = [];
  globalThis.OffscreenCanvas = class {
    constructor(w, h) { this.width = w; this.height = h; made.push([w, h]); }
    getContext() {
      const c = ctx(), o = this;
      c.getImageData = () => ({ data: new Uint8ClampedArray(o.width * o.height * 4).fill(120), width: o.width, height: o.height });
      return c;
    }
  };
  const mm = new Map(), s5 = new sc.Scene({ get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) });
  s5.setSource("media");
  for (const skin of s5.source.skins.filter((k) => k.params.some((d) => d.key === "proc"))) for (const proc of ["raw", "poster", "dither"]) {
    s5.setSkin(skin.id);
    s5.setParam("proc", proc);
    s5.feed("media", { status: { available: true }, media: mkTrack("T", "A", "B"), cover, coverId: "c1" });
    const mem = {};
    s5.draw(ctx(), 480, 320, nowT, skin, mem);
    const n = made.length;
    assert.ok(n > 0, `${skin.id}/${proc}: обложка не обработана`);
    s5.draw(ctx(), 480, 320, nowT + 1000, skin, mem);
    assert.equal(made.length, n, `${skin.id}/${proc}: обработанная обложка должна браться из кэша`);
    s5.feed("media", { status: { available: true }, media: mkTrack("T", "A", "B"), cover, coverId: "c2" });
    s5.draw(ctx(), 480, 320, nowT + 2000, skin, mem);
    assert.ok(made.length > n, "новая обложка — новая обработка");
  }
  if (had) globalThis.OffscreenCanvas = prev; else delete globalThis.OffscreenCanvas;
}

// ---------- «Динамические уведомления»: правила, очередь, скины поверх сцены и трансляции ----------
{
  const mm = new Map(), st = { get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) };
  const s6 = new sc.Scene(st);
  const DEF = { on: true, scenes: true, stream: true, secs: 8, order: "replace", group: true, imp: "boost",
    words: "срочно, важно, позвони, звонок, urgent", quiet: "", privacy: "all", anim: true, progress: true, style: "shade", theme: "", bg: "scene", demo: "real" };
  assert.deepEqual(s6.overlay, DEF);  // по умолчанию включено, шторкой сверху
  s6.setOverlay({ secs: 1000 }); assert.equal(s6.overlay.secs, 60);
  s6.setOverlay({ secs: 0 }); assert.equal(s6.overlay.secs, 3);
  s6.setOverlay({ secs: 10, on: "да", style: "сбоку", order: "x", theme: "nope", bg: 5 });
  assert.deepEqual(s6.overlay, { ...DEF, secs: 10 });  // неверное — не меняет
  s6.setOverlay({ style: "full", theme: "amber" });
  assert.deepEqual(new sc.Scene(st).overlay, { ...DEF, secs: 10, style: "full", theme: "amber" });  // общее для всех экземпляров
  assert.deepEqual(sc.readOverlay(st), s6.overlay);
  s6.setOverlay({ style: "strip", theme: "" });
  // старый вид {style: "top"} -> «Половина» сверху
  const om = new Map([[sc.OVERLAY_KEY, JSON.stringify({ on: true, secs: 20, style: "top" })]]), os = { get: (k) => om.get(k) || "", set: (k, v) => om.set(k, v) };
  assert.deepEqual(sc.readOverlay(os), { ...DEF, secs: 20, style: "strip" });
  assert.equal(JSON.parse(om.get("espd.scene.popup.strip")).pos, "top");
  assert.equal(JSON.parse(om.get(sc.OVERLAY_KEY)).style, "strip");
  assert.equal(sc.readOverlay({ get: () => "{" , set() {} }).style, "shade");
  // прежние мелкие скины -> ближайшие крупные
  for (const [old, now] of [["toast", "strip"], ["pill", "strip"], ["ringtoast", "strip"], ["chat", "pager"], ["frame", "shade"], ["island", "shade"], ["group", "shade"], ["alert", "alert"]])
    assert.equal(sc.readOverlay({ get: () => JSON.stringify({ style: old }), set() {} }).style, now, old);

  // часы; приходит уведомление — 10 с поверх него полоса, потом снова часы
  const n1 = mkNote(1, "Новое сообщение", "Привет", "Telegram", { recv: nowT });
  const texts = (c) => c.calls.text.map((x) => x.t).join(" | ");
  let c = ctx(), next = s6.draw(c, 480, 320, nowT);
  assert.ok(!texts(c).includes("Новое сообщение"), "без popup — часы");
  assert.ok(s6.popup(n1, nowT));  // время в очереди идёт только вперёд: проверки — по возрастанию
  c = ctx(); next = s6.draw(c, 480, 320, nowT + 50);
  assert.ok(texts(c).includes("Новое сообщение"), `поверх сцены — уведомление: ${texts(c)}`);
  assert.ok(next <= 110, `кадр выезда скоро: ${next}`);
  // на плату без JPEG — когда выезд закончился (кадры выезда — движение, им можно)
  next = s6.draw(ctx(), 480, 320, nowT + 9500);
  assert.ok(next <= 515, `вернуться к часам вовремя: ${next}`);
  assert.ok(s6.popping(nowT + 9999) && !s6.popping(nowT + 10000));
  assert.ok(!s6.popSettled(nowT + 10000), "показ кончился");
  c = ctx(); s6.draw(c, 480, 320, nowT + 10001);
  assert.ok(!texts(c).includes("Новое сообщение"), "показ кончился — снова часы");
  // миниатюры скинов во время показа рисуют свой образец, а не уведомление
  s6.popup(n1, nowT);
  c = ctx(); s6.draw(c, 480, 320, nowT + 500, s6.skin, {}, true);
  assert.ok(!texts(c).includes("Новое сообщение"));
  // выключено — popup ничего не делает; у источника «Уведомления» — тоже (он и так их показывает); поверх сцен выключено
  s6.setOverlay({ on: false }); assert.ok(!s6.popping(nowT + 1), "выключили — показ убран");
  assert.ok(!s6.popup(n1, nowT)); assert.ok(!s6.popping(nowT + 1));
  s6.setOverlay({ on: true }); s6.setSource("notify"); assert.ok(!s6.popup(n1, nowT));
  s6.setSource("clock"); s6.setOverlay({ scenes: false }); assert.ok(!s6.popup(n1, nowT));
  assert.ok(s6.popup(n1, nowT, true) && s6.popping(nowT + 1), "пример с кнопки — при любых «где»");
  s6.pops.clear(); s6.setOverlay({ scenes: true });

  // «Половина»: часы остаются, уведомление внизу или вверху, текст внутри своей половины
  for (const top of [false, true]) {
    s6.sourceId = sc.POPUP_ID; s6.setSkin("strip"); s6.setParam("pos", top ? "top" : "bottom"); s6.sourceId = "clock";
    s6.popup(n1, nowT);
    for (const [W, H] of [[480, 320], [320, 480]]) {
      c = ctx(); s6.draw(c, W, H, nowT + 500);
      const t = c.calls.text, mine = t.filter((x) => x.t.includes("Новое сообщение"));
      assert.equal(mine.length, 1, `${top}: заголовок на своей половине`);
      assert.ok(t.some((x) => /^\d$/.test(x.t)), `${top}: часы под полосой остались`);  // цифры часов — по одной
      const h = Math.min(W, H) * 128 / 240;
      assert.ok(top ? mine[0].y <= h : mine[0].y >= H - h, `${top} ${W}x${H}: заголовок в своей полосе (y ${mine[0].y})`);
      for (const x of t) assert.ok(x.x0 >= -1 && x.x1 <= W + 1, `${top}: за краем «${x.t}»`);
    }
  }
  // «Крупный текст» на весь экран: пока стоит на месте, часы под ним не рисуются; пока выезжает — видны
  s6.setOverlay({ style: "full" }); s6.popup(n1, nowT);
  c = ctx(); s6.draw(c, 480, 320, nowT + 500);
  assert.ok(texts(c).includes("Привет") && !c.calls.text.some((x) => /^\d$/.test(x.t)), `на весь экран: ${texts(c)}`);
  s6.pops.clear(); s6.popup(n1, nowT + 600);
  c = ctx(); s6.draw(c, 480, 320, nowT + 700);
  assert.ok(c.calls.text.some((x) => /^\d$/.test(x.t)), `выезжает — из-под него видны часы: ${texts(c)}`);
  assert.ok(!s6.popSettled(nowT + 500), "на весь экран — RAW565 был бы слишком долгим: JPEG и досылка");
  // трансляция экрана: отдельный экземпляр показывает поверх при любом выбранном источнике, рисует поверх кадра
  const s8 = new sc.Scene(st, { stream: true });
  s8.setSource("notify"); s8.setOverlay({ style: "shade" });
  assert.ok(s8.popup(n1, nowT)); assert.ok(s8.popping(nowT + 1));
  c = ctx(); assert.ok(s8.drawPopup(c, 320, 213, nowT + 100) > 0);
  assert.ok(c.calls.text.some((x) => x.t.includes("Новое сообщение")), "поверх кадра трансляции");
  c = ctx(); assert.equal(s8.drawPopup(c, 320, 213, nowT + 20000), null);
  assert.equal(c.calls.text.length, 0, "показ кончился — кадр не трогаем");
  assert.equal(s8.popNext(nowT + 20000), null);
  s8.setOverlay({ stream: false }); assert.ok(!s8.popup(n1, nowT), "поверх трансляции выключено");
  s8.setOverlay({ stream: true });
  // экспорт и импорт переносят настройку; старый файл с style "top" — полоса сверху
  s6.setOverlay({ on: false, secs: 20, style: "pager", order: "queue" });
  const e = s6.exportObj(), mm2 = new Map(), s7 = new sc.Scene({ get: (k) => mm2.get(k) || "", set: (k, v) => mm2.set(k, v) });
  s7.importObj(JSON.parse(JSON.stringify(e)));
  assert.deepEqual(s7.overlay, { ...DEF, on: false, secs: 20, style: "pager", order: "queue" });
  s7.importObj({ espdisp: "scene", version: 1, source: "clock", skin: "big", theme: "night", params: {}, overlay: { on: true, secs: 9, style: "top" } });
  assert.deepEqual([s7.overlay.style, s7.overlay.secs, JSON.parse(mm2.get("espd.scene.popup.strip")).pos], ["strip", 9, "top"]);
  s6.setOverlay({ on: true, secs: 10, style: "strip", order: "replace" });
}

// источник «Динамические уведомления»: только правка — на плату и в сохранённый источник не попадает; скин и тема — в overlay
{
  const m = new Map(), st = { get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) };
  const a = new sc.Scene(st);
  a.setSource("media");
  a.setSource(sc.POPUP_ID);
  assert.deepEqual([a.sourceId, a.sceneSource, a.skinId], [sc.POPUP_ID, "media", "shade"]);
  a.setSkin("pager");
  a.setParam("page", 5);
  a.setTheme("term");
  a.setTheme("");  // как у сцены
  a.setTheme("term");
  assert.deepEqual([a.overlay.style, a.overlay.theme, a.params().page, a.params().color], ["pager", "term", 5, sc.THEMES.term.fg]);
  assert.ok(m.has("espd.scene.popup.pager"));
  const b = new sc.Scene(st);
  assert.deepEqual([b.sourceId, b.themeId, b.popSkin.id, b.popTheme.name], ["media", "night", "pager", "Терминал"]);
  // экспорт и импорт источника
  const e = JSON.parse(JSON.stringify(a.exportObj()));
  assert.deepEqual([e.source, e.skin, e.theme, e.params], [sc.POPUP_ID, "pager", "term", { page: 5 }]);
  const m2 = new Map(), c2 = new sc.Scene({ get: (k) => m2.get(k) || "", set: (k, v) => m2.set(k, v) });
  c2.importObj(e);
  assert.deepEqual([c2.sourceId, c2.sceneSource, c2.skinId, c2.overlay.theme, c2.params().page], [sc.POPUP_ID, "clock", "pager", "term", 5]);
  assert.equal(new sc.Scene({ get: (k) => m2.get(k) || "", set() {} }).sourceId, "clock");
  assert.throws(() => c2.importObj({ espdisp: "scene", source: sc.POPUP_ID, skin: "nope" }));
  // превью: фон (сцена или рабочий стол) и уведомления по кругу; срок перерисовки разумный
  for (const bg of ["scene", "screen"]) for (const skin of a.source.skins) {
    a.setOverlay({ bg });
    for (let t = 0; t < 40000; t += 700) {
      const cc = ctx(), next = a.draw(cc, 480, 320, nowT + t, skin);
      assert.ok(next >= 15 && next <= 1015, `превью ${skin.id}: ${next}`);
    }
    const cc = ctx();
    a.draw(cc, 480, 320, nowT, skin, {}, true);
    assert.ok(cc.calls.text.some((x) => x.t.includes("Анна") || x.t.includes("Мессенджер")), `миниатюра ${skin.id}: ${cc.calls.text.map((x) => x.t).join("|")}`);
  }
  assert.ok(sc.popupSample(5).id && sc.popupSample(5).recv === 5);
}

// очередь Popups: показ, замена, очередь, группировка, важные, тихие часы, приватность, анимация
{
  const R = (o = {}) => ({ on: true, scenes: true, stream: true, secs: 8, order: "replace", group: true, imp: "boost",
    words: "срочно", quiet: "", privacy: "all", anim: true, progress: true, ...o });
  const N = (app, title, body = "") => ({ appId: app, app, title, body, time: nowT });
  let p = new sc.Popups();
  // обычное: 8 с; выезд — 3 кадра; доля оставшегося убывает
  assert.ok(p.push(N("a", "раз"), R(), nowT));
  assert.equal(p.view(nowT, R({ anim: false })).k, 1);
  assert.equal(p.view(nowT + 4000, R()).left, 0.5);
  assert.equal(p.view(nowT + 8000, R()), null);
  // группировка: то же приложение — «×2», новый текст, время заново; без группировки — замена
  p = new sc.Popups();
  p.push(N("a", "раз"), R(), nowT); p.push(N("a", "два"), R(), nowT + 5000);
  let v = p.view(nowT + 12000, R());
  assert.deepEqual([v.count, v.n.title, v.more], [2, "два", 0]);
  assert.equal(p.view(nowT + 13000, R()), null);
  p = new sc.Popups();
  p.push(N("a", "раз"), R({ group: false }), nowT); p.push(N("a", "два"), R({ group: false }), nowT + 1000);
  // важное: вдвое дольше и hot; обычное его не вытесняет, а ждёт; «как обычные» — не hot
  p = new sc.Popups();
  p.push(N("cal", "Срочно: созвон"), R(), nowT);
  p.push(N("b", "обычное"), R(), nowT + 1000);
  v = p.view(nowT + 2000, R());
  assert.deepEqual([v.hot, v.n.title, v.more], [true, "Срочно: созвон", 1]);
  v = p.view(nowT + 8500, R());  // пока ждут — важное держится вдвое меньше: 16 с / 2 = 8 с
  assert.deepEqual([v.n.title, v.more], ["обычное", 0]);
  assert.equal(p.view(nowT + 16000 + 1, R()), null);
  p = new sc.Popups(); p.push(N("cal", "Срочно"), R({ imp: "plain" }), nowT);
  assert.ok(!p.view(nowT, R()).hot && !p.view(nowT + 8000, R()));
  // только важные; тихие часы (только важные)
  p = new sc.Popups();
  assert.ok(!p.push(N("b", "обычное"), R({ imp: "only" }), nowT));
  assert.ok(p.push(N("b", "срочно"), R({ imp: "only" }), nowT));
  const noon = nowT;  // 12:34
  assert.ok(!new sc.Popups().push(N("b", "обычное"), R({ quiet: "12:00-13:00" }), noon));
  assert.ok(new sc.Popups().push(N("b", "СРОЧНО"), R({ quiet: "12:00-13:00" }), noon));
  assert.ok(new sc.Popups().push(N("b", "обычное"), R({ quiet: "23:00-08:00" }), noon));
  assert.ok(new sc.Popups().push(N("b", "обычное"), R({ quiet: "ерунда" }), noon));
  assert.ok(new sc.Popups().push(N("b", "пример"), R({ imp: "only", quiet: "0-24" }), noon, true), "пример — без фильтров");
  // очередь: по одному; пока ждут — короче (не меньше 3 с); не длиннее 4; важное — вперёд обычных
  p = new sc.Popups();
  const Q = R({ order: "queue", group: false });
  for (let i = 0; i < 7; i++) p.push(N(`app${i}`, `n${i}`), Q, nowT + i);
  assert.deepEqual([p.view(nowT + 10, Q).n.title, p.view(nowT + 10, Q).more], ["n0", 4]);
  p.push(N("x", "срочно!"), Q, nowT + 20);
  assert.equal(p.queue[0].n.title, "срочно!");
  assert.equal(p.view(nowT + 4000, Q).n.title, "срочно!");  // n0 держалось max(3 с, 8 с / 2) = 4 с
  assert.equal(p.idleAt(nowT + 4000) > nowT + 4000, true);
  const end = p.idleAt(nowT + 4000);
  assert.ok(p.view(end - 1, Q) && !p.view(end, Q));
  // «показать сразу», пока на экране важное: ждёт только последнее обычное
  p = new sc.Popups();
  p.push(N("cal", "срочно"), R(), nowT); p.push(N("b", "раз"), R({ group: false }), nowT + 1); p.push(N("c", "два"), R({ group: false }), nowT + 2);
  assert.deepEqual(p.queue.map((x) => x.n.title), ["два"]);
  // приватность
  const nb = { appId: "m", app: "Почта", title: "Счёт", body: "650 ₽", time: nowT };
  for (const [mode, want] of [["all", ["Почта", "Счёт", "650 ₽"]], ["title", ["Почта", "Счёт", ""]], ["app", ["Почта", "Новое уведомление", ""]]]) {
    p = new sc.Popups(); p.push(nb, R({ privacy: mode }), nowT);
    const n = p.view(nowT, R({ privacy: mode })).n;
    assert.deepEqual([n.app, n.title, n.body], want, mode);
  }
  p = new sc.Popups(); p.push({ appId: "", app: "", title: "", body: "только текст", time: 0 }, R(), nowT);
  assert.deepEqual([p.view(nowT, R()).n.app, p.view(nowT, R()).n.title, p.view(nowT, R()).n.time], ["Уведомление", "только текст", nowT]);
  // тихие часы: разбор
  assert.deepEqual(sc.parseQuiet("23:00-08:00"), [1380, 480]);
  assert.deepEqual(sc.parseQuiet(" 9 — 18:30 "), [540, 1110]);
  assert.deepEqual(sc.parseQuiet("0-24"), null);  // одно и то же время
  for (const bad of ["", null, "25:00-01:00", "10:61-11:00", "утро"]) assert.equal(sc.parseQuiet(bad), null, String(bad));
  const at = (h, m) => new Date(2026, 10, 1, h, m).getTime();
  assert.ok(sc.inQuiet(at(23, 30), [1380, 480]) && sc.inQuiet(at(7, 59), [1380, 480]) && !sc.inQuiet(at(8, 0), [1380, 480]));
  assert.ok(sc.inQuiet(at(12, 0), [540, 1110]) && !sc.inQuiet(at(19, 0), [540, 1110]) && !sc.inQuiet(at(1, 0), null));
}

// все скины «Динамических уведомлений» на крайних данных и настройках — внутри экрана
{
  const mm = new Map(), s9 = new sc.Scene({ get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) });
  s9.setSource(sc.POPUP_ID);
  const notes = [];
  for (const t of strings) for (const b of strings) notes.push(mkNote(1, t, b, "Приложение"));
  notes.push(mkNote(2, LONG, LONG, LONG), mkNote(3, "", "", ""), mkNote(4, "Срочно", "x", "A"));
  for (const skin of sc.POPUP_SKINS) {
    s9.setSkin(skin.id);
    const variants = [{}];
    for (const d of skin.params) {
      if (d.type === "bool") variants.push({ [d.key]: !d.def });
      if (d.type === "select") for (const [o] of d.options) variants.push({ [d.key]: o });
      if (d.type === "range") variants.push({ [d.key]: d.min }, { [d.key]: d.max });
    }
    for (const v of variants) {
      s9.resetParams();
      for (const [k, x] of Object.entries(v)) s9.setParam(k, x);
      const p = s9.params(), th = s9.popTheme;
      for (const [W, H] of [[480, 320], [320, 480], [240, 160]]) for (const n of notes) for (const [count, more] of [[1, 0], [12, 3]]) {
        const c = ctx();
        skin.draw(c, { n: { app: sc.clean(n.app) || "Уведомление", title: sc.clean(n.title) || "Новое уведомление", body: sc.clean(n.body), time: n.time },
          count, more, hot: count > 1, k: 1, left: 0.5, progress: true, now: nowT }, p, th, W, H);
        for (const x of c.calls.text) {
          const where = `popup/${skin.id} ${W}x${H} ${JSON.stringify(v)}: «${x.t.slice(0, 20)}» x ${x.x0.toFixed(0)}..${x.x1.toFixed(0)} y ${x.y}`;
          assert.ok(x.x0 >= -1 && x.x1 <= W + 1, `за краем по ширине: ${where}`);
          assert.ok(x.y >= 0 && x.y <= H + 1, `за краем по высоте: ${where}`);
        }
        drawn++;
      }
    }
  }
}
// Telegram в белом списке — заранее, по имени или идентификатору
{
  const tg = [{ id: "1", appId: "Telegram.TelegramDesktop", app: "Telegram Desktop" }, { id: "2", appId: "x!y", app: "Telegram" },
    { id: "3", appId: "TelegramMessengerLLP.TelegramDesktop_t4vj0pshhgkwm!Telegram.TelegramDesktop.Store", app: "" },
    { id: "4", appId: "app.mail", app: "Почта" }];
  assert.deepEqual(sc.allowedNotes(tg, ["preset:telegram"]).map((n) => n.id), ["1", "2", "3"]);
  assert.deepEqual(sc.allowedNotes(tg, ["app.mail"]).map((n) => n.id), ["4"]);
  assert.equal(sc.presetOf(tg[3]), undefined);
}

// конструктор уведомлений: заголовок Telegram без «→ аккаунт», строки капсулы, значок приложения, прежний вид аватара
{
  const tgN = { appId: "com.tdesktop.telegram", app: "Telegram", title: "Йота → gkhmelevtsov_DC", body: "Пп", time: nowT };
  const claude = { appId: "com.anthropic.claudefordesktop", app: "Claude", title: "MR review", body: "Claude ждет вашего ответа", time: nowT };
  assert.equal(sc.tidyTitle(tgN), "Йота");
  assert.equal(sc.tidyTitle({ ...tgN, title: "Анна ➜ Работа ➜ Личный" }), "Анна ➜ Работа");  // отрезается только последнее
  assert.equal(sc.tidyTitle({ ...claude, title: "A → B" }), "A → B", "у остальных приложений стрелка — часть заголовка");
  const R = (x = {}) => ({ secs: 8, order: "replace", group: true, imp: "boost", words: "", quiet: "", privacy: "all", anim: false, progress: true, ...x });
  const viewOf = (n, x) => { const p = new sc.Popups(); p.push(n, R(x), nowT); return p.view(nowT, R(x)).n; };
  // по умолчанию: сверху — от кого / проект, снизу — текст
  assert.deepEqual(sc.popLines(viewOf(tgN), "who", "text"), ["Йота", "Пп"]);
  assert.deepEqual(sc.popLines(viewOf(claude), "who", "text"), ["MR review", "Claude ждет вашего ответа"]);
  assert.deepEqual(sc.popLines(viewOf(claude), "app", "who"), ["Claude", "MR review"], "прежний вид");
  // пустое сдвигается вниз, сверху — приложение; «Что видно» скрыло всё — приложение и «Новое уведомление»
  assert.deepEqual(sc.popLines(viewOf({ ...tgN, title: "" }), "who", "text"), ["Telegram", "Пп"]);
  assert.deepEqual(sc.popLines(viewOf(tgN), "who", "none"), ["Telegram", "Йота"]);
  assert.deepEqual(sc.popLines(viewOf(tgN, { privacy: "title" }), "who", "text"), ["Telegram", "Йота"]);
  assert.deepEqual(sc.popLines(viewOf(tgN, { privacy: "app" }), "who", "text"), ["Telegram", "Новое уведомление"]);
  assert.deepEqual(sc.popLines(viewOf(tgN), "app", "app"), ["Telegram", "Йота"], "повтор не дублируется");
  assert.deepEqual(sc.popLines(viewOf(tgN), "none", "none"), ["Telegram", "Йота"]);
  // шторка: значок есть — drawImage, нет — инициалы; приложение, отправитель и текст; «×N» — в шапке
  const mm = new Map(), s = new sc.Scene({ get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) });
  s.setSource(sc.POPUP_ID); s.setSkin("shade");
  const shade = sc.POPUP_SKINS.find((k) => k.id === "shade"), v = { n: viewOf(tgN), count: 1, more: 0, hot: false, k: 1, left: 1, progress: false, now: nowT };
  let c = ctx();
  shade.draw(c, v, s.params(), s.popTheme, 480, 320);
  let tx = c.calls.text.map((x) => x.t);
  assert.ok(["Й", "Telegram", "Йота", "Пп"].every((x) => tx.includes(x)), `без значка — инициалы: ${tx}`);
  c = ctx();
  shade.draw(c, { ...v, count: 3, more: 1 }, s.params(), s.popTheme, 480, 320);
  assert.ok(c.calls.text.some((x) => /^×3( · ещё 1)?$/.test(x.t)), "×N (и очередь, если влезает) — в шапке");
  sc.appIcons.set("com.tdesktop.telegram", { width: 128, height: 128 });
  c = ctx();
  shade.draw(c, v, s.params(), s.popTheme, 480, 320);
  assert.equal(c.calls.images, 1);
  assert.ok(!c.calls.text.some((x) => x.t === "Й"), "со значком инициалов нет");
  sc.appIcons.clear();
  // прежний флажок «Аватар с инициалами»: true — значок, false — без аватара
  mm.set("espd.scene.popup.shade", JSON.stringify({ avatar: false }));
  assert.equal(s.params().avatar, "none");
  mm.set("espd.scene.popup.shade", JSON.stringify({ avatar: true }));
  assert.equal(s.params().avatar, "icon");
  // превью на настоящих уведомлениях: свежее от каждого приложения, не больше трёх; образцы — по выбору или когда их нет
  assert.equal(s.popReal(), null);
  s.feed("notify", { status: { available: true }, items: [claude, { ...tgN, title: "Старое" }, tgN, { ...claude, appId: "a" }, { ...claude, appId: "b" }] });
  assert.deepEqual(s.popReal().map((n) => n.appId), ["b", "a", "com.tdesktop.telegram"]);
  s.setOverlay({ demo: "sample" });
  assert.equal(s.popReal(), null);
  s.setOverlay({ demo: "real" });
  for (let t = 0; t < 60000; t += 700) { s.draw(ctx(), 480, 320, nowT + t); drawn++; }
}

// цвет и тон экрана: тоновая кривая; умолчания ничего не меняют; свои настройки у каждого экрана; обработка кадра
{
  // тоновая кривая: без настроек — как есть; 0 всегда чёрный; подъём — тёмные не ниже lift; монотонна
  assert.deepEqual([...sc.toneLut()], Array.from({ length: 256 }, (_, i) => i));
  const lut = sc.toneLut(64, 80);
  assert.equal(lut[0], 0); assert.ok(lut[1] >= 64 && lut[1] < 70); assert.equal(lut[255], 255);
  assert.ok(lut.every((v, i) => !i || v >= lut[i - 1]), "монотонна");
  assert.ok(sc.toneLut(0, 50)[64] > 64 && sc.toneLut(0, 150)[64] < 64, "кривая: меньше 100 — светлее");
  const tm = new Map(), ts = { get: (k) => tm.get(k) || "", set: (k, v) => tm.set(k, v) };
  const def = { on: false, lift: 0, curve: 100, contrast: 100, sat: 100, r: 100, g: 100, b: 100 };
  assert.deepEqual(sc.readTone(ts, "clock"), def);
  assert.equal(sc.toneOf(def), null);
  sc.writeTone(ts, "screen", { ...def, lift: 999, sat: -5, curve: "x", bogus: 1 });
  assert.deepEqual(sc.readTone(ts, "screen"), { ...def, lift: 192, sat: 0 });  // границы, лишнее отброшено
  assert.deepEqual(sc.readTone(ts, "clock"), def);  // у другого экрана — свои
  tm.set(sc.toneKey("media"), "{");
  assert.deepEqual(sc.readTone(ts, "media"), def);  // испорчено — умолчания
  // свои у каждого скина: «источник.скин»; у скина без своих — настройки источника (как хранилось раньше)
  assert.equal(sc.toneId("clock", "sun"), "clock.sun");
  assert.equal(sc.toneId("screen", "x"), "screen");
  assert.equal(sc.toneId("clock", undefined), "clock");
  sc.writeTone(ts, "clock", { ...def, lift: 40 });
  assert.equal(sc.readTone(ts, "clock.sun").lift, 40, "без своих — от источника");
  sc.writeTone(ts, "clock.sun", { ...def, lift: 10, curve: 30 });
  assert.deepEqual([sc.readTone(ts, "clock.sun").lift, sc.readTone(ts, "clock.sun").curve, sc.readTone(ts, "clock.big").lift], [10, 30, 40]);
  assert.deepEqual(sc.readTone(ts, "media.vinyl"), def, "источник испорчен — умолчания");
  tm.set(sc.toneKey("clock.flip"), "{");
  assert.equal(sc.readTone(ts, "clock.flip").lift, 40, "свои испорчены — от источника");
  {  // экран сцены для цвета и тона: выбранный скин; у «Динамических уведомлений» — последняя настоящая сцена
    const m = new Map(), z = new sc.Scene({ get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) });
    assert.equal(z.toneId, "clock.big");
    z.setSkin("sun");
    assert.equal(z.toneId, "clock.sun");
    z.setSource("media");
    assert.equal(z.toneId, "media.cover");
    z.setSource(sc.POPUP_ID);
    assert.equal(z.sceneToneId, "media.cover");
  }
  assert.equal(sc.toneOf({ ...def, on: false, lift: 50 }), null);
  assert.equal(sc.toneOf({ ...def, lift: 50 }), null, "по умолчанию выключено — даже со своими значениями");
  const on = { ...def, on: true };
  // обработка кадра: альфа не меняется; кривая без контраста и баланса оставляет 0 и 255; насыщенность 0 — серое
  const f = sc.toneOf({ ...on, lift: 64, curve: 80 });
  const fr = new Uint8ClampedArray([0, 128, 255, 77, 255, 255, 0, 255]);
  sc.applyTone(fr, f);
  assert.deepEqual([fr[0], fr[2], fr[3], fr[4], fr[5], fr[6], fr[7]], [0, 255, 77, 255, 255, 0, 255]);
  assert.equal(fr[1], lut[128]);
  const gray = sc.applyTone(new Uint8ClampedArray([255, 0, 0, 255]), sc.toneOf({ ...on, sat: 0 }));
  assert.ok(gray[0] === gray[1] && gray[1] === gray[2] && gray[0] > 0, "насыщенность 0 — серый");
  const warm = sc.applyTone(new Uint8ClampedArray([255, 255, 255, 255]), sc.toneOf({ ...on, b: 80 }));
  assert.deepEqual([...warm], [255, 255, 204, 255]);
  const hi = sc.applyTone(new Uint8ClampedArray([64, 128, 192, 255]), sc.toneOf({ ...on, contrast: 150 }));
  assert.ok(hi[0] < 64 && hi[1] === 128 && hi[2] > 192, "контраст вокруг середины");
}

// календарь, солнце и луна
{
  assert.equal(sc.isoWeek(new Date(2026, 10, 10)), 46);
  assert.equal(sc.isoWeek(new Date(2021, 0, 3)), 53);   // воскресенье — ещё последняя неделя 2020 года
  assert.equal(sc.isoWeek(new Date(2024, 11, 30)), 1);  // понедельник — уже первая неделя 2025-го
  assert.equal(sc.dayOfYear(new Date(2026, 0, 1)), 1);
  assert.equal(sc.dayOfYear(new Date(2024, 11, 31)), 366);
  const pd = sc.periodsDone(new Date(2026, 10, 9, 0, 0, 0));  // понедельник, полночь
  assert.deepEqual([pd.day, pd.week], [0, 0]);
  assert.ok(Math.abs(sc.periodsDone(new Date(2026, 10, 15, 12)).week - 13 / 14) < 1e-9);  // воскресенье, полдень
  assert.equal(sc.durRu(9 * 3600000 + 45 * 60000), "9 ч 45 мин");
  assert.equal(sc.durRu(5 * 60000), "5 мин");
  assert.deepEqual(sc.parseCoords("55.75, 37.62"), { lat: 55.75, lon: 37.62 });
  assert.deepEqual(sc.parseCoords("-33.9 151.2"), { lat: -33.9, lon: 151.2 });
  assert.equal(sc.parseCoords("Москва"), null);
  assert.equal(sc.parseCoords("95, 10"), null);
  // Москва, 21 июня: восход ~00:44 UTC, закат ~18:17 UTC
  const sun = sc.sunTimes(Date.UTC(2026, 5, 21, 12), 55.75, 37.62), near = (ms, h, m) => Math.abs(ms - Date.UTC(2026, 5, 21, h, m)) < 4 * 60000;
  assert.ok(near(sun.rise, 0, 44), new Date(sun.rise).toISOString());
  assert.ok(near(sun.set, 18, 17), new Date(sun.set).toISOString());
  assert.equal(sc.sunTimes(Date.UTC(2026, 5, 21, 12), 78.2, 15.6).polar, "day");    // Шпицберген
  assert.equal(sc.sunTimes(Date.UTC(2026, 11, 21, 12), 78.2, 15.6).polar, "night");
  const ph = (iso) => sc.moonPhase(Date.parse(iso));
  assert.ok(Math.abs(ph("2024-04-23T23:49Z") - 0.5) < 0.04, "полнолуние");
  assert.ok(ph("2024-04-08T18:21Z") < 0.04 || ph("2024-04-08T18:21Z") > 0.96, "новолуние");
  assert.equal(sc.moonName(0.5), "полнолуние");
  assert.ok(sc.moonLit(0.5) > 0.99 && sc.moonLit(0) < 0.01);
}

// аватары, важные уведомления, цвет обложки
{
  assert.equal(sc.initials("Анна Петрова"), "АП");
  assert.equal(sc.initials("telegram"), "T");
  assert.equal(sc.initials("  @john   doe smith"), "JD");
  assert.equal(sc.initials("😀"), "😀");
  assert.equal(sc.initials(""), "?");
  const words = sc.keywords("Срочно; звонок ,,");
  assert.deepEqual(words, ["срочно", "звонок"]);
  assert.ok(sc.isImportant({ app: "Чат", title: "Анна", body: "СРОЧНО перезвони" }, words));
  assert.ok(!sc.isImportant({ app: "Чат", title: "Анна", body: "привет" }, words));
  assert.ok(!sc.isImportant({ title: "срочно" }, []));
  const img = (f) => { const d = new Uint8ClampedArray(16 * 16 * 4); for (let i = 0; i < 256; i++) d.set([...f(i), 255], i * 4); return d; };
  assert.equal(sc.vividColor(img(() => [200, 10, 10])), "#ff0000");
  assert.equal(sc.vividColor(img(() => [128, 128, 128])), null);  // серая обложка — цвет темы
  assert.equal(sc.vividColor(img(() => [5, 5, 5])), null);
  const blue = sc.vividColor(img((i) => (i < 200 ? [20, 60, 220] : [230, 20, 20])));
  assert.equal(blue.slice(5), "ff", `синий преобладает: ${blue}`);
  for (const col of [sc.vividColor(img(() => [90, 160, 40])), sc.vividColor(img(() => [250, 200, 100]))]) {
    assert.ok(/ff/.test(col.slice(1, 3) + "|" + col.slice(3, 5) + "|" + col.slice(5)), `один канал 255: ${col}`);
  }
}

// ---------- контракт кадра скина: normFrame, mergeFrames, Scene.frame ----------
{
  const t0 = 1_000_000;
  // undefined и 0 — покой по period; число ≥ ANIM_MS — срок, не движение; число < ANIM_MS — движение до следующего кадра
  assert.deepEqual(sc.normFrame(undefined, t0, 985), { next: 985, motion: null, sharp: [], key: false });
  assert.deepEqual(sc.normFrame(0, t0, 985), { next: 985, motion: null, sharp: [], key: false });
  assert.deepEqual(sc.normFrame(120, t0, 985), { next: 120, motion: null, sharp: [], key: false }, "flip: 120 мс — покой");
  assert.equal(sc.normFrame(5000, t0, 985).next, 985, "не позже границы period");
  const n1 = sc.normFrame(1, t0, 985);
  assert.equal(n1.next, 1);
  assert.deepEqual(n1.motion, { until: t0 + sc.ANIM_MS + 1, fps: 30, rect: null, kind: "anim" }, "1 — кадры как можно чаще, 30 fps");
  assert.equal(sc.normFrame(50, t0, 985).motion.fps, 20);
  // объект: движение до until, рамка и sharp массивами или объектами — к {x, y, w, h}, обрезка экраном
  const f = sc.normFrame({ next: 60000, motion: { until: t0 + 400, fps: 60, rect: [-8, 10.5, 100, 300], kind: "transition" },
    sharp: [[0, 200, 120, 30], { x: 230, y: 0, w: 40, h: 20 }, [0, 0, 0, 10], "x"], key: true }, t0, 985, 240, 240);
  assert.deepEqual(f.motion, { until: t0 + 400, fps: 60, rect: { x: 0, y: 10, w: 92, h: 230 }, kind: "transition" });
  assert.deepEqual(f.sharp, [{ x: 0, y: 200, w: 120, h: 30 }, { x: 230, y: 0, w: 10, h: 20 }]);
  assert.equal(f.next, 17, "в движении срок — шаг fps (для старых вызывающих)");
  assert.ok(f.key);
  // until в прошлом — покой; fps по умолчанию 30, вне 1..60 — в пределах; next объекта — не позже period
  assert.equal(sc.normFrame({ motion: { until: t0 } }, t0, 985).motion, null);
  assert.equal(sc.normFrame({ motion: { until: Infinity } }, t0, 985).motion.fps, 30, "петля");
  assert.equal(sc.normFrame({ motion: { until: t0 + 1, fps: 500 } }, t0, 985).motion.fps, 60);
  assert.equal(sc.normFrame({ next: 5000 }, t0, 985).next, 985);
  assert.equal(sc.normFrame({ next: 200 }, t0, 985).next, 200);
  // слияние: срок — ближний, движение — дальний until, рамка — общая (null у одного — null), sharp — оба
  const a = { next: 500, motion: { until: t0 + 100, fps: 30, rect: { x: 0, y: 0, w: 16, h: 16 }, kind: "anim" }, sharp: [{ x: 0, y: 0, w: 1, h: 1 }], key: false };
  const b = { next: 40, motion: { until: t0 + 300, fps: 20, rect: { x: 32, y: 32, w: 16, h: 16 }, kind: "transition" }, sharp: [], key: true };
  assert.deepEqual(sc.mergeFrames(a, b), { next: 40, motion: { until: t0 + 300, fps: 30, rect: { x: 0, y: 0, w: 48, h: 48 }, kind: "transition" },
    sharp: [{ x: 0, y: 0, w: 1, h: 1 }], key: true });
  assert.equal(sc.mergeFrames(a, { ...b, motion: { ...b.motion, rect: null } }).motion.rect, null);
  assert.deepEqual(sc.mergeFrames({ ...a, motion: null }, { ...b, motion: null }).motion, null);

  // Scene.frame: обычные скины — покой, совместимо; p.$motion доходит до скина
  const mm = new Map(), st = { get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) };
  mm.set("espd.scene", JSON.stringify({ source: "clock", skins: { clock: "words" } }));  // «Словами» — без движения
  const s = new sc.Scene(st);
  const tn = new Date(2026, 10, 1, 12, 34, 50).getTime();
  const next = s.draw(ctx(), 240, 240, tn);
  assert.equal(next, s.frame.next);
  assert.ok(!s.frame.motion && !s.frame.key && !s.anim);
  s.draw(ctx(), 240, 240, tn, s.skin, {}, true);
  assert.equal(s.frame.next, next, "миниатюра не трогает кадр сцены на плате");
  const skin = s.skin, orig = skin.draw;
  let seen;
  try {
    skin.draw = function (c, stt, p) { seen = p.$motion; return { motion: { until: tn + 300, rect: [0, 0, 64, 64] }, sharp: [[0, 200, 100, 20]] }; };
    s.motionLevel = "reduced";
    assert.equal(s.draw(ctx(), 240, 240, tn), 34);
    assert.equal(seen, "reduced");
    assert.deepEqual(s.frame.motion, { until: tn + 300, fps: 30, rect: { x: 0, y: 0, w: 64, h: 64 }, kind: "anim" });
    assert.ok(s.anim);
    skin.draw = () => 1;  // старый ответ «следующий кадр как можно скорее»
    assert.equal(s.draw(ctx(), 240, 240, tn), 1);
    assert.ok(s.anim);
  } finally { skin.draw = orig; s.motionLevel = "full"; }

  // уведомление поверх: выезд — движение «transition», встало — key, ушло — key
  s.setOverlay({ on: true, scenes: true, anim: true });
  assert.ok(s.popup(mkNote(1, "Привет", "текст", "Telegram", { recv: tn }), tn));
  s.draw(ctx(), 240, 240, tn + 10);
  assert.equal(s.frame.motion?.kind, "transition", "выезд — переход");
  assert.ok(!s.frame.key);
  let t = tn + 10;
  while (s.frame.motion && t < tn + 2000) { t += 33; s.draw(ctx(), 240, 240, t); }
  assert.ok(!s.frame.motion && s.frame.key, "встало на место — ключевой кадр");
  s.draw(ctx(), 240, 240, t + 500);
  assert.ok(!s.frame.key, "стоит — уже не ключевой");
  let u = t + 500;
  while (s.popping(u)) u += 500;
  s.draw(ctx(), 240, 240, u);
  assert.ok(s.frame.key && !s.frame.motion, "ушло — ключевой: место под ним сразу без потерь");
  s.draw(ctx(), 240, 240, u + 1000);
  assert.ok(!s.frame.key);
  // без анимации выезда — сразу key, движения нет
  s.setOverlay({ anim: false });
  s.popup(mkNote(2, "Ещё", "", "Mail", { recv: u + 1000 }), u + 1000);
  s.draw(ctx(), 240, 240, u + 1100);
  assert.ok(s.frame.key && !s.frame.motion);
}

// ---------- rgb565: точные в RGB565 уровни не дизерятся ----------
{
  const one = (r, g = r, b = r) => { const f = new Uint8ClampedArray(32 * 32 * 4); for (let i = 0; i < f.length; i += 4) f.set([r, g, b, 255], i); return sc.rgb565(f, 32, { x: 0, y: 0, w: 32, h: 32 }); };
  const uniq = (o) => new Set(Array.from({ length: o.length / 2 }, (_, i) => (o[2 * i] << 8) | o[2 * i + 1])).size;
  // 0x52 — уровень 10 у R и B, 0x51 — уровень 20 у G: заливка ровно в один цвет RGB565
  assert.equal(uniq(one(0x52, 0x51, 0x52)), 1, "точный цвет — без зерна");
  assert.deepEqual([...one(0x52, 0x51, 0x52).subarray(0, 2)], [(10 << 3) | (20 >> 3), ((20 & 7) << 5) | 10]);
  assert.ok(uniq(one(0x1c)) > 1, "#1c1c1c не точен — дизер");
  const w = one(255);
  assert.ok([...w].every((b) => b === 0xff), "белый — без переполнения в соседний канал");
}

// ---------- Presenter: режимы, конвейер, откат ----------
{
  const PW = 240, PH = 240;
  const img = (fill = 20) => { const a = new Uint8ClampedArray(PW * PH * 4); for (let i = 0; i < a.length; i += 4) a.set([fill, fill, fill, 255], i); return a; };
  const box = (a, r, v) => { for (let y = r.y; y < r.y + r.h; y++) for (let x = r.x; x < r.x + r.w; x++) a.set([v, 255 - v, v, 255], (y * PW + x) * 4); return a; };
  /** Поддельная связь: окно не ждём, ACK — вручную (acks[fid](статус)). */
  const fake = (o = {}) => {
    const io = { sent: [], acks: new Map(), woke: 0, fid: 0,
      jpeg: async (rgba, w, h) => new Uint8Array(Math.max(200, Math.round(w * h * 0.2))),
      maxPayload: () => 24 * 1024, wake: () => io.woke++,
      async send(part) {
        if (io.off) return null;
        const fid = io.fid++;
        io.sent.push({ ...part, fid });
        return { fid, ack: new Promise((res) => io.acks.set(fid, res)) };
      } };
    return io;
  };
  const tick = () => new Promise((r) => setImmediate(r));
  const okAll = async (io) => { for (const [, res] of io.acks) res(0); io.acks.clear(); await tick(); };

  // покой: первый кадр — весь экран (115 КБ RAW > RAW_SPLIT — JPEG), не ждёт ACK; потом без изменений — ничего
  let io = fake(), p = new sc.Presenter(PW, PH, io);
  let fr = sc.normFrame(undefined, Date.now(), 1000);
  let px = img();
  let r = await p.push(px, fr);
  assert.equal(r.mode, "idle");
  assert.ok(io.sent.length >= 1 && io.sent.every((q) => q.enc === sc.ENC_JPEG), "весь экран — JPEG");
  assert.equal(io.acks.size, io.sent.length, "ACK не ждали — части в полёте");
  assert.ok(r.wake > 0 && r.wake <= sc.JPEG_QUIET, "досылка после затишья");
  await okAll(io);
  io.sent.length = 0;
  r = await p.push(img(), fr);
  assert.equal(io.sent.length, 0, "ничего не изменилось");
  // мелкое изменение — без потерь
  px = box(img(), { x: 100, y: 100, w: 10, h: 10 }, 200);
  await p.push(px, fr);
  assert.deepEqual(io.sent.map((q) => [q.enc, q.r]), [[sc.ENC_RAW565, { x: 96, y: 96, w: 16, h: 16 }]]);
  // DROPPED — откат: следующий кадр с тем же содержимым отправит область снова
  io.acks.get(io.sent[0].fid)(2); io.acks.clear();
  await tick();
  assert.equal(io.woke, 1, "откат будит цикл");
  io.sent.length = 0;
  await p.push(px, fr);
  assert.deepEqual(io.sent.map((q) => q.r), [{ x: 96, y: 96, w: 16, h: 16 }], "ушло снова");
  await okAll(io);
  io.sent.length = 0;
  await p.push(px, fr);
  assert.equal(io.sent.length, 0, "подтверждено — больше не шлём");
  // DECODE_ERROR — откат не сразу, а через REDO_SLOW
  const px2 = box(img(), { x: 0, y: 0, w: 10, h: 10 }, 90);
  box(px2, { x: 100, y: 100, w: 10, h: 10 }, 200);
  await p.push(px2, fr);
  const lastFid = io.sent.at(-1).fid;
  io.acks.get(lastFid)(1); io.acks.clear(); await tick();
  io.sent.length = 0;
  r = await p.push(px2, fr);
  assert.equal(io.sent.length, 0, "сразу не повторяем");
  assert.ok(r.wake > 0 && r.wake <= sc.REDO_SLOW);

  // движение: одна рамка JPEG на кадр + sharp без потерь; рамка — изменившееся ∪ motion.rect, по сетке 16
  io = fake(); p = new sc.Presenter(PW, PH, io);
  await p.push(img(), fr); await okAll(io);
  io.sent.length = 0;
  const now = Date.now();
  fr = sc.normFrame({ motion: { until: now + 400, rect: [40, 40, 100, 60] }, sharp: [[0, 208, 120, 24]] }, now, 1000, PW, PH);
  px = box(img(), { x: 50, y: 50, w: 30, h: 30 }, 150);
  box(px, { x: 120, y: 60, w: 20, h: 20 }, 150);
  box(px, { x: 4, y: 212, w: 50, h: 10 }, 250);  // текст в sharp
  r = await p.push(px, fr);
  assert.equal(r.mode, "motion");
  assert.deepEqual(r.box, { x: 32, y: 32, w: 112, h: 80 });
  assert.deepEqual(io.sent.map((q) => [q.enc, q.r]), [[sc.ENC_JPEG, { x: 32, y: 32, w: 112, h: 80 }], [sc.ENC_RAW565, { x: 0, y: 208, w: 128, h: 32 }]]);
  // мелкая рамка движения дешевле без потерь (RAW565, ≤ четверти тика)
  io.sent.length = 0;
  const pxs = box(px.slice(), { x: 200, y: 8, w: 8, h: 8 }, 60);
  fr = sc.normFrame(1, Date.now(), 1000);
  await p.push(pxs, fr);
  assert.ok(io.sent.some((q) => q.enc === sc.ENC_RAW565 && q.r.x === 192 && q.r.w === 16), "плитка движения — RAW565");
  await okAll(io);
  // видео: изменилось больше половины — весь кадр одной частью
  io.sent.length = 0;
  r = await p.push(box(img(), { x: 0, y: 0, w: 240, h: 160 }, 77), fr);
  assert.equal(r.mode, "video");
  assert.deepEqual(io.sent.map((q) => [q.enc, q.r, q.scale]), [[sc.ENC_JPEG, { x: 0, y: 0, w: 240, h: 240 }, 0]]);
  // полуразрешение на нижней ступени деградации
  p.step = sc.LADDER.findIndex((s) => s.half);
  io.sent.length = 0;
  await p.push(box(img(), { x: 0, y: 0, w: 240, h: 200 }, 99), fr);
  assert.deepEqual(io.sent.map((q) => [q.w, q.h, q.scale]), [[120, 120, 1]]);
  p.step = 0;
  await okAll(io);
  // оседание: движение кончилось — всё, что на плате JPEG, сразу без потерь (не ждём JPEG_QUIET)
  io.sent.length = 0;
  const fin = box(img(), { x: 0, y: 0, w: 240, h: 200 }, 99);
  r = await p.push(fin, sc.normFrame(undefined, Date.now(), 1000));
  assert.equal(r.mode, "settle");
  assert.ok(io.sent.length && io.sent.every((q) => q.enc === sc.ENC_RAW565), "оседание — без потерь");
  assert.ok(io.sent.reduce((s, q) => s + q.bytes, 0) <= sc.RAW_SETTLE, "в бюджете оседания");
  await okAll(io);
  assert.equal(p.takeStats().settleMs.length, 1, "время оседания измерено по ACK");

  // key — оседание сразу, даже без прошлого движения
  io.sent.length = 0;
  r = await p.push(box(img(), { x: 0, y: 0, w: 32, h: 32 }, 30), { ...sc.normFrame(undefined, Date.now(), 1000), key: true });
  assert.equal(r.mode, "settle");

  // «Сцены как видео»: только JPEG, без оседания и досылки
  io = fake(); p = new sc.Presenter(PW, PH, io);
  await p.push(img(), sc.normFrame(1, Date.now(), 1000), { jpegOnly: true }); await okAll(io);
  io.sent.length = 0;
  r = await p.push(box(img(), { x: 0, y: 0, w: 16, h: 16 }, 9), sc.normFrame(undefined, Date.now(), 1000), { jpegOnly: true });
  assert.equal(r.mode, "idle");
  assert.ok(io.sent.every((q) => q.enc === sc.ENC_JPEG) && r.wake === Infinity);

  // связь пропала посреди кадра — кадр прерван, неотправленное уйдёт потом
  io = fake(); p = new sc.Presenter(PW, PH, io); io.off = true;
  r = await p.push(img(), sc.normFrame(undefined, Date.now(), 1000));
  assert.ok(!r.ok && !io.sent.length);
  io.off = false;
  await p.push(img(), sc.normFrame(undefined, Date.now(), 1000));
  assert.ok(io.sent.length);
  // reset (поворот, переподключение): ACK старых частей не трогают новый экран
  const oldAck = io.acks.get(io.sent[0].fid);
  p.reset();
  oldAck(2); await tick();
  assert.equal(io.woke, 0);

  // деградация: fps → q → полуразрешение → урезать движение; вверх — после 3 с с запасом
  p = new sc.Presenter(PW, PH, fake());
  assert.equal(p.fpsFor({ fps: 30 }), 30);
  assert.equal(p.fpsFor({ fps: 45 }), 30, "класс fps — вниз");
  assert.equal(p.adapt({ motionMs: 1000, ticks: 20, want: 30 }), 0, "одна плохая секунда — не повод");
  assert.equal(p.adapt({ motionMs: 1000, ticks: 20, want: 30 }), 2, "две подряд — ступень вниз (60 и 30 для скина в 30 fps одно и то же)");
  assert.equal(p.fpsFor({ fps: 30 }), 20);
  for (let i = 0; i < 20; i++) p.adapt({ motionMs: 1000, ticks: 1, want: 30 });
  assert.equal(p.ladder.level, "reduced");
  assert.ok(p.ladder.half && p.ladder.q < 80);
  const st0 = p.step;
  p.adapt({ motionMs: 1000, ticks: 15, want: 30, load: 0.2 }); p.adapt({ motionMs: 1000, ticks: 15, want: 30, load: 0.2 });
  assert.equal(p.step, st0);
  p.adapt({ motionMs: 1000, ticks: 15, want: 30, load: 0.2 });
  assert.equal(p.step, st0 - 1, "запас 3 с — ступень вверх");
  assert.equal(p.adapt({ motionMs: 100, ticks: 0, want: 30 }), st0 - 1, "почти без движения — не судим");

  // проба вверх сорвалась — следующая втрое позже: на границе возможностей платы картинка не меняется каждые 5 с
  p = new sc.Presenter(PW, PH, fake());
  p.step = 5;
  let flips = 0;
  for (let i = 0, was = 5; i < 120; i++) {  // полный кадр плате не по силам, вполовину — с запасом
    p.adapt({ motionMs: 1000, ticks: 15, want: 15, load: p.ladder.half ? 0.27 : 1.02 });
    if (p.step !== was) { flips++; was = p.step; }
  }
  assert.ok(flips <= 8, `переключений за 2 минуты: ${flips}`);

  // steady (большой неподвижный фон): под нагрузкой — только fps; качество, разрешение и состав сцены прежние
  const still = sc.normFrame({ motion: { until: Infinity, fps: 20, rect: [32, 16, 176, 192], steady: true } }, Date.now(), 1000, PW, PH);
  assert.equal(still.motion.steady, true);
  assert.equal(sc.mergeFrames(still, sc.normFrame(1, Date.now(), 1000)).motion.steady, true, "уведомление поверх — фон всё равно неподвижен");
  io = fake(); p = new sc.Presenter(PW, PH, io);
  await p.push(img(), still); await okAll(io);
  io.sent.length = 0;
  r = await p.push(box(img(), { x: 32, y: 16, w: 176, h: 192 }, 99), still);
  assert.equal(r.mode, "motion", "в рамке сменилось больше половины плиток экрана — всё равно только рамка");
  assert.deepEqual(r.box, { x: 32, y: 16, w: 176, h: 192 });
  await okAll(io);
  p.adapt({ motionMs: 1000, ticks: 20, want: 20, load: 0.95 }); p.adapt({ motionMs: 1000, ticks: 20, want: 20, load: 0.95 });
  assert.equal(p.fpsFor({ fps: 20 }), 20, "плата занята, но успевает — выбранная частота держится");
  p.adapt({ motionMs: 1000, ticks: 17, want: 20, load: 1 }); p.adapt({ motionMs: 1000, ticks: 17, want: 20, load: 1 });
  assert.equal(p.fpsFor({ fps: 20 }), 15);
  for (let i = 0; i < 60; i++) p.adapt({ motionMs: 1000, ticks: 15, want: 20, load: 0.88 });
  assert.equal(p.fpsFor({ fps: 20 }), 15, "запаса на 20 нет — не пробуем");
  for (let i = 0; i < 60; i++) p.adapt({ motionMs: 1000, ticks: 1, want: 20, load: 1 });
  assert.deepEqual(p.ladder, { fps: 10, q: 80, half: false, level: "full" });
  p.adapt({ motionMs: 1000, ticks: 10, want: 30, load: 1 });
  assert.equal(p.fpsFor({ fps: 30 }), 30, "сменили fps в настройках — начинаем сверху");
  await p.push(img(), sc.normFrame(1, Date.now(), 1000));
  assert.equal(p.ladder, sc.LADDER[p.step], "обычная сцена — обычная лестница");

  // «Разрешение кадра»: картинка на сетке растяжения, уменьшенный кадр восстанавливает её точно
  for (const [w, h, s] of [[240, 240, 1], [240, 240, 2], [480, 320, 3], [320, 480, 3], [480, 320, 2]]) {
    const g = new Uint8ClampedArray(w * h * 4);
    for (let i = 0; i < g.length; i++) g[i] = i % 4 === 3 ? 255 : (i * 7919 + (i >> 9) * 31) & 255;
    sc.scaleGrid(g, w, h, s);
    const d = sc.downRgba(g, w, h, s), src = (n) => (s === 3 ? Math.floor((n * 2) / 3) : n >> s);
    assert.deepEqual([d.w, d.h], [src(w), src(h)]);
    let bad = 0;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) for (let c = 0; c < 4; c++) if (g[(y * w + x) * 4 + c] !== d.rgba[(src(y) * d.w + src(x)) * 4 + c]) bad++;
    assert.equal(bad, 0, `растяжение ${w}×${h}, s = ${s}`);
  }
  const still2 = (rect) => sc.normFrame({ motion: { until: Infinity, fps: 30, rect, steady: true } }, Date.now(), 1000, PW, PH);
  for (const [s, want] of [[1, [32, 0, 192, 224, 96, 112, 1]], [2, [0, 0, 240, 240, 60, 60, 2]], [3, [0, 0, 240, 240, 160, 160, 3]]]) {
    io = fake(); p = new sc.Presenter(PW, PH, io);
    const o = { jpegOnly: true, scale: s }, f = still2([32, 16, 176, 192]);
    await p.push(sc.scaleGrid(img(), PW, PH, s), f, o); await okAll(io);
    io.sent.length = 0;
    await p.push(sc.scaleGrid(box(img(), { x: 40, y: 24, w: 160, h: 176 }, 99), PW, PH, s), f, o);
    assert.deepEqual(io.sent.map((q) => [q.r.x, q.r.y, q.r.w, q.r.h, q.w, q.h, q.scale]), [want], `рамка при s = ${s}`);
    await okAll(io);
  }
  io = fake(); p = new sc.Presenter(PW, PH, io);  // мелкая рамка при ×1.5 — в полном размере: частями плата его не растягивает
  await p.push(img(), still2([32, 32, 64, 64]), { jpegOnly: true, scale: 3 }); await okAll(io);
  io.sent.length = 0;
  await p.push(box(img(), { x: 40, y: 40, w: 30, h: 30 }, 99), still2([32, 32, 64, 64]), { jpegOnly: true, scale: 3 });
  assert.deepEqual(io.sent.map((q) => [q.r, q.scale]), [[{ x: 32, y: 32, w: 64, h: 64 }, 0]]);
  await okAll(io);
  p.step = 3;
  await p.push(img(), still2([32, 32, 64, 64]), { jpegOnly: true, scale: 1 });
  assert.equal(p.step, 0, "сменили разрешение — частоту подбираем заново");

  // замер: байты на кадр движения (RAW565 и прикидка JPEG ~0,2 Б/px) — для сводки
  const cm = new sc.CostModel();
  assert.ok(cm.cost([{ enc: sc.ENC_JPEG, px: 240 * 240, bytes: 8000 }]) > cm.cost([{ enc: sc.ENC_JPEG, px: 64 * 64, bytes: 800 }]));
  cm.observeDecode(sc.ENC_JPEG, 57600, 30000);
  assert.ok(cm.usPx[sc.ENC_JPEG] < 0.85, "модель платы учится по ACK.decode_us");
}

console.log(`OK: dirtyRects, RGB565, настройки сцены, источники и скины (${drawn} отрисовок), обложка, белый список, динамические уведомления (очередь, правила, скины), цвет и тон, контракт кадра, Presenter`);
