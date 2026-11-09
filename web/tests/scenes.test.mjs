// Сцены без браузера: что слать на плату (dirtyRects, RGB565), часы словами, настройки, источники «Сейчас играет» и
// «Уведомления» (скины на заглушке 2D-контекста, обработка обложки, белый список). node web/tests/scenes.test.mjs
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
// вырезка и копирование области
const big = frame();
poke(big, 10, 20, 77);
const crop = sc.cropRgba(big, W, { x: 8, y: 20, w: 4, h: 2 });
assert.equal(crop[2 * 4], 77);
const dst = frame();
sc.copyRect(dst, big, W, { x: 8, y: 20, w: 4, h: 2 });
assert.equal(dst[(20 * W + 10) * 4], 77);

// часы словами
const cases = [[17, 15, "четверть шестого вечера"], [17, 30, "половина шестого вечера"], [17, 40, "без двадцати шесть вечера"],
  [17, 45, "без четверти шесть вечера"], [5, 50, "без десяти шесть утра"], [13, 0, "ровно час дня"], [12, 0, "полдень"],
  [23, 58, "полночь"], [23, 50, "без десяти полночь"], [0, 15, "четверть первого ночи"], [9, 5, "пять минут десятого утра"],
  [9, 25, "двадцать пять минут десятого утра"], [9, 35, "без двадцати пяти десять утра"]];
for (const [h, m, want] of cases) assert.equal(sc.phrase(h, m, 5, true), want, `${h}:${m}`);
assert.equal(sc.phrase(10, 20, 15), "четверть одиннадцатого");
assert.equal(sc.phrase(10, 7, 5), "пять минут одиннадцатого");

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
s.setSkin("words");
assert.equal(s.params().step, 5);
const exp = JSON.parse(JSON.stringify({ ...s.exportObj(), skin: "big", params: { size: 70, color: "", bogus: 1 } }));
const s2 = new sc.Scene(store);
assert.deepEqual([s2.skinId, s2.themeId], ["words", "amber"]);  // выбор запомнился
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
  a.setSource("sensors");  // later — не переключает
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
  assert.deepEqual(JSON.parse(JSON.stringify(c.exportObj())), { espdisp: "scene", version: 1, source: "notify", skin: "feed", theme: "amber", params: {},
    overlay: { on: true, secs: 8, style: "bottom" } });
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
      const w = this.measureText(t).width, a = this.textAlign;
      calls.text.push({ t, x0: a === "center" ? x - w / 2 : a === "right" ? x - w : x, x1: a === "center" ? x + w / 2 : a === "right" ? x : x + w, y });
    },
    drawImage() { calls.images = (calls.images || 0) + 1; },
  };
  for (const m of ["fillRect", "beginPath", "arc", "roundRect", "rect", "clip", "save", "restore", "translate", "scale", "transform", "moveTo",
    "lineTo", "closePath", "fill", "stroke", "strokeText", "strokeRect", "putImageData"]) c[m] = () => {};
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
for (const [id, datas] of [["media", mediaData], ["notify", noteData]]) {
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
    }
    variants.push(Object.fromEntries(skin.params.filter((d) => d.type === "bool").map((d) => [d.key, false])));
    for (const v of variants) {
      s4.resetParams();
      for (const [k, x] of Object.entries(v)) s4.setParam(k, x);
      for (const [W, H] of [[480, 320], [320, 480]]) for (const data of datas) {
        s4.feed(id, data);
        const c = ctx();
        const next = s4.draw(c, W, H, nowT, skin, {});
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

// ---------- уведомления поверх сцены ----------
{
  const mm = new Map(), st = { get: (k) => mm.get(k) || "", set: (k, v) => mm.set(k, v) };
  const s6 = new sc.Scene(st);
  assert.deepEqual(s6.overlay, { on: true, secs: 8, style: "bottom" });  // по умолчанию включено, полосой снизу
  s6.setOverlay({ secs: 1000 }); assert.equal(s6.overlay.secs, 120);
  s6.setOverlay({ secs: 0 }); assert.equal(s6.overlay.secs, 3);
  s6.setOverlay({ secs: 10, on: "да", style: "сбоку" }); assert.deepEqual(s6.overlay, { on: true, secs: 10, style: "bottom" });  // неверное — не меняет
  s6.setOverlay({ style: "full" });
  assert.deepEqual(new sc.Scene(st).overlay, { on: true, secs: 10, style: "full" });  // запомнилось, общее для всех экземпляров
  assert.deepEqual(sc.readOverlay(st), s6.overlay);
  // часы; приходит уведомление — 10 с рисуется карточка, потом снова часы
  const note = { status: { available: true }, allowed: 1, items: [mkNote(1, "Новое сообщение", "Привет", "Telegram", { recv: nowT })] };
  s6.feed("notify", note);
  const texts = (c) => c.calls.text.map((x) => x.t).join(" | ");
  let c = ctx(), next = s6.draw(c, 480, 320, nowT);
  assert.ok(!texts(c).includes("Новое сообщение"), "без popup — часы");
  s6.popup(nowT);
  assert.ok(s6.popping(nowT + 9999) && !s6.popping(nowT + 10000));
  c = ctx(); next = s6.draw(c, 480, 320, nowT + 500);
  assert.ok(texts(c).includes("Новое сообщение"), `поверх сцены — уведомление: ${texts(c)}`);
  assert.ok(next <= 9515, `вернуться к часам вовремя: ${next}`);
  c = ctx(); s6.draw(c, 480, 320, nowT + 10001);
  assert.ok(!texts(c).includes("Новое сообщение"), "показ кончился — снова часы");
  // карточка с «держать 5 с» при показе 10 с не гаснет раньше
  s6.sourceId = "notify"; s6.setParam("hold", 5); s6.sourceId = "clock";
  s6.popup(nowT); c = ctx(); s6.draw(c, 480, 320, nowT + 8000);
  assert.ok(texts(c).includes("Новое сообщение"), "hold меньше показа — всё равно видно");
  // миниатюры скинов во время показа рисуют свой образец, а не уведомление
  c = ctx(); s6.draw(c, 480, 320, nowT + 500, s6.skin, {}, true);
  assert.ok(!texts(c).includes("Новое сообщение"));
  // выключено — popup ничего не делает; у источника «Уведомления» — тоже (он и так их показывает)
  s6.setOverlay({ on: false }); s6.popup(nowT); assert.ok(!s6.popping(nowT + 1));
  s6.setOverlay({ on: true }); s6.setSource("notify"); s6.popup(nowT); assert.ok(!s6.popping(nowT + 1));
  // полоса: часы остаются, уведомление внизу или вверху, текст внутри полосы
  s6.setSource("clock");
  for (const [style, top] of [["bottom", false], ["top", true]]) {
    s6.setOverlay({ style }); s6.popup(nowT);
    for (const [W, H] of [[480, 320], [320, 480]]) {
      c = ctx(); s6.draw(c, W, H, nowT + 500);
      const t = c.calls.text, mine = t.filter((x) => x.t.includes("Новое сообщение"));
      assert.equal(mine.length, 1, `${style}: заголовок в полосе`);
      assert.ok(t.some((x) => /^\d$/.test(x.t)), `${style}: часы под полосой остались`);  // цифры часов — по одной
      const h = Math.max(36, Math.min(W, H) * 0.32);
      assert.ok(top ? mine[0].y <= h : mine[0].y >= H - h, `${style} ${W}x${H}: заголовок в своей полосе (y ${mine[0].y})`);
      for (const x of t) assert.ok(x.x0 >= -1 && x.x1 <= W + 1, `${style}: за краем «${x.t}»`);
    }
  }
  // длинные и пустые строки в полосе не вылезают
  for (const n of [mkNote(1, LONG, LONG, LONG), mkNote(2, "", "", ""), mkNote(3, "😀".repeat(50), "", "A")]) {
    c = ctx(); sc.drawNoteStrip(c, n, sc.THEMES.night, 480, 320, false, nowT);
    for (const x of c.calls.text) assert.ok(x.x0 >= -1 && x.x1 <= 481 && x.y >= 320 - 103, `полоса: «${x.t.slice(0, 20)}»`);
  }
  // трансляция экрана: отдельный экземпляр показывает поверх при любом выбранном источнике, рисует поверх кадра
  const s8 = new sc.Scene(st, { stream: true });
  s8.setSource("notify"); s8.feed("notify", note); s8.setOverlay({ on: true, style: "bottom" });
  s8.popup(nowT); assert.ok(s8.popping(nowT + 1));
  c = ctx(); s8.drawPopup(c, 320, 213, nowT + 100);
  assert.ok(c.calls.text.some((x) => x.t.includes("Новое сообщение")), "поверх кадра трансляции");
  c = ctx(); s8.drawPopup(c, 320, 213, nowT + 20000);
  assert.equal(c.calls.text.length, 0, "показ кончился — кадр не трогаем");
  s8.setOverlay({ style: "full" }); s8.popup(nowT);
  c = ctx(); s8.drawPopup(c, 480, 320, nowT + 100);
  assert.ok(c.calls.text.some((x) => x.t.includes("Новое сообщение")), "карточкой поверх кадра");
  // экспорт и импорт переносят настройку
  s6.setSource("clock"); s6.setOverlay({ on: false, secs: 20, style: "top" });
  const e = s6.exportObj(), mm2 = new Map(), s7 = new sc.Scene({ get: (k) => mm2.get(k) || "", set: (k, v) => mm2.set(k, v) });
  s7.importObj(JSON.parse(JSON.stringify(e)));
  assert.deepEqual(s7.overlay, { on: false, secs: 20, style: "top" });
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

// цвет и тон экрана: тоновая кривая; умолчания ничего не меняют; свои настройки у каждого экрана; обработка кадра
{
  // тоновая кривая: без настроек — как есть; 0 всегда чёрный; подъём — тёмные не ниже lift; монотонна
  assert.deepEqual([...sc.toneLut()], Array.from({ length: 256 }, (_, i) => i));
  const lut = sc.toneLut(64, 80);
  assert.equal(lut[0], 0); assert.ok(lut[1] >= 64 && lut[1] < 70); assert.equal(lut[255], 255);
  assert.ok(lut.every((v, i) => !i || v >= lut[i - 1]), "монотонна");
  assert.ok(sc.toneLut(0, 50)[64] > 64 && sc.toneLut(0, 150)[64] < 64, "кривая: меньше 100 — светлее");
  const tm = new Map(), ts = { get: (k) => tm.get(k) || "", set: (k, v) => tm.set(k, v) };
  const def = { on: true, lift: 0, curve: 100, contrast: 100, sat: 100, r: 100, g: 100, b: 100 };
  assert.deepEqual(sc.readTone(ts, "clock"), def);
  assert.equal(sc.toneOf(def), null);
  sc.writeTone(ts, "screen", { ...def, lift: 999, sat: -5, curve: "x", bogus: 1 });
  assert.deepEqual(sc.readTone(ts, "screen"), { ...def, lift: 192, sat: 0 });  // границы, лишнее отброшено
  assert.deepEqual(sc.readTone(ts, "clock"), def);  // у другого экрана — свои
  tm.set(sc.toneKey("media"), "{");
  assert.deepEqual(sc.readTone(ts, "media"), def);  // испорчено — умолчания
  assert.equal(sc.toneOf({ ...def, on: false, lift: 50 }), null);
  // обработка кадра: альфа не меняется; кривая без контраста и баланса оставляет 0 и 255; насыщенность 0 — серое
  const f = sc.toneOf({ ...def, lift: 64, curve: 80 });
  const fr = new Uint8ClampedArray([0, 128, 255, 77, 255, 255, 0, 255]);
  sc.applyTone(fr, f);
  assert.deepEqual([fr[0], fr[2], fr[3], fr[4], fr[5], fr[6], fr[7]], [0, 255, 77, 255, 255, 0, 255]);
  assert.equal(fr[1], lut[128]);
  const gray = sc.applyTone(new Uint8ClampedArray([255, 0, 0, 255]), sc.toneOf({ ...def, sat: 0 }));
  assert.ok(gray[0] === gray[1] && gray[1] === gray[2] && gray[0] > 0, "насыщенность 0 — серый");
  const warm = sc.applyTone(new Uint8ClampedArray([255, 255, 255, 255]), sc.toneOf({ ...def, b: 80 }));
  assert.deepEqual([...warm], [255, 255, 204, 255]);
  const hi = sc.applyTone(new Uint8ClampedArray([64, 128, 192, 255]), sc.toneOf({ ...def, contrast: 150 }));
  assert.ok(hi[0] < 64 && hi[1] === 128 && hi[2] > 192, "контраст вокруг середины");
}

console.log(`OK: dirtyRects, RGB565, ${cases.length} фраз, настройки сцены, источники и скины (${drawn} отрисовок), обложка, белый список, уведомления поверх сцены, цвет и тон`);
