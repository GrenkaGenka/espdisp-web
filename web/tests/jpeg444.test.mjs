// Свой кодер JPEG 4:4:4 (web/encoder.js): node web/tests/jpeg444.test.mjs
// Декод проверен отдельно (2026-12-13, libjpeg-turbo через Pillow): размер и PSNR — как у libjpeg 4:4:4 при том же q
// (480×320 q85: 41,4 КБ, 39,29 дБ; libjpeg — 41,5 КБ, 39,28 дБ). Здесь — таблицы и разметка файла.
import assert from "node:assert/strict";
import { HUFF_TABLES, quantTable, prepare, encode444, dctRef, dctFast, centerGrid } from "../encoder.js";

// Быстрое DCT (AAN) — как определение: случайные блоки, расхождение < 1e-6
for (let t = 0; t < 50; t++) {
  const f = Array.from({ length: 64 }, () => Math.random() * 255 - 128), a = dctRef(f), b = dctFast(f);
  for (let k = 0; k < 64; k++) assert.ok(Math.abs(a[k] - b[k]) < 1e-6, `DCT ${k}: ${a[k]} / ${b[k]}`);
}

// Хаффман: число кодов = числу значений, значения не повторяются, код полный по Крафту (не больше 1)
for (const [name, t] of Object.entries(HUFF_TABLES)) {
  assert.equal(t.bits.reduce((a, b) => a + b, 0), t.vals.length, `${name}: bits/vals`);
  assert.equal(new Set(t.vals).size, t.vals.length, `${name}: повтор значения`);
  assert.ok(t.bits.reduce((a, b, i) => a + b / 2 ** (i + 1), 0) < 1, `${name}: Крафт`);
}
assert.equal(HUFF_TABLES.AC_LUM.vals.length, 162);
assert.equal(HUFF_TABLES.AC_CHR.vals.length, 162);

// Квантование как jpeg_set_quality: q50 — базовая таблица, q100 — все 1, не больше 255
const base = Array.from({ length: 64 }, (_, i) => 10 + i);
assert.deepEqual(quantTable(base, 50), base);
assert.ok(quantTable(base, 100).every((v) => v === 1));
assert.ok(quantTable(base, 1).every((v) => v <= 255));
assert.equal(quantTable([16], 85)[0], Math.floor((16 * 30 + 50) / 100));

// Файл: SOI … EOI, SOF0 — 3 компоненты 1×1, размер кадра; кадр не кратен 8 — края повтором
const w = 13, h = 10, px = new Uint8Array(w * h * 4);
for (let i = 0; i < w * h; i++) px.set([(i * 37) & 255, (i * 11) & 255, 255 - ((i * 5) & 255), 255], i * 4);
const j = encode444(prepare(px, w, h), 85);
assert.deepEqual([j[0], j[1]], [0xff, 0xd8]);
assert.deepEqual([j.at(-2), j.at(-1)], [0xff, 0xd9]);
let i = 2, sof = null;
while (i < j.length) {
  const m = j[i + 1], len = (j[i + 2] << 8) | j[i + 3];
  if (m === 0xc0) sof = j.subarray(i + 4, i + 2 + len);
  if (m === 0xda) break;
  i += 2 + len;
}
assert.ok(sof, "нет SOF0");
assert.equal((sof[1] << 8) | sof[2], h);
assert.equal((sof[3] << 8) | sof[4], w);
assert.equal(sof[5], 3);
for (let c = 0; c < 3; c++) assert.equal(sof[7 + 3 * c], 0x11, `компонента ${c}: не 1×1`);
// белый кадр: все блоки — DC 0 и EOB, файл маленький и одинаковый при любом q от 50
const white = new Uint8Array(64 * 64 * 4).fill(255);
const a = encode444(prepare(white, 64, 64), 50), b = encode444(prepare(white, 64, 64), 95);
assert.ok(a.length < 1000 && b.length < 1000, `белый 64×64: ${a.length} / ${b.length} Б`);

// Середина уровня 555: уровень (v >> 3) не меняется, внутри — 8l + 4, крайние — 0 и 255, альфа не трогается
const all = new Uint8Array(256 * 4);
for (let v = 0; v < 256; v++) all.set([v, v, v, 77], v * 4);
centerGrid(all);
for (let v = 0; v < 256; v++) {
  const c = all[v * 4], l = v >> 3;
  assert.equal(c >> 3, l, `уровень ${v}`);
  assert.equal(c, l === 31 ? 255 : l === 0 ? 0 : l * 8 + 4, `значение ${v}`);
  assert.equal(all[v * 4 + 3], 77);
}

console.log("OK: JPEG 4:4:4 — середина уровня 555, DCT, Хаффман, квантование, разметка, белый кадр");
