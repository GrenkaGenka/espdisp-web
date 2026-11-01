// Сцены без браузера: что слать на плату (dirtyRects, RGB565), часы словами, настройки. node web/tests/scenes.test.mjs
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
console.log(`OK: dirtyRects, RGB565, ${cases.length} фраз, настройки сцены`);
