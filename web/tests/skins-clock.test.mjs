// Скины часов без браузера: каждый рисуется без ошибок на заглушке 2D-контекста (с матрицей преобразований
// и проверками, как у настоящего canvas), отвечает по контракту движения, не выходит за экран; движение — событие,
// а не фон. Плюс хронопалитра и время словами. node web/tests/skins-clock.test.mjs
import assert from "node:assert/strict";
import * as sc from "../scenes.js";

const SKINS = sc.SOURCES.find((s) => s.id === "clock").skins;
const COLOR = /^(#[0-9a-f]{6}|rgba?\([\d.,\s]+\))$/i;

/** Заглушка 2D-контекста: ведёт матрицу (save/restore, translate, scale, rotate, transform), падает там, где падает
 *  canvas (отрицательный радиус, неверный цвет градиента), ловит NaN и запоминает текст и прямоугольники в пикселях экрана. */
function ctx() {
  let m = [1, 0, 0, 1, 0, 0], clip = null, path = null;  // clip и path — рамки [x0, y0, x1, y1] в пикселях экрана
  const stack = [], text = [], rects = [], bad = [];
  const grow = (x, y, r = 0) => {
    const ps = r ? [pt(x - r, y - r), pt(x + r, y - r), pt(x - r, y + r), pt(x + r, y + r)] : [pt(x, y)];
    for (const [X, Y] of ps) path = path ? [Math.min(path[0], X), Math.min(path[1], Y), Math.max(path[2], X), Math.max(path[3], Y)] : [X, Y, X, Y];
  };
  /** Видимая часть рамки b (с учётом clip); невидимое — null. */
  const seen = (b) => {
    if (!clip) return b;
    const v = [Math.max(b[0], clip[0]), Math.max(b[1], clip[1]), Math.min(b[2], clip[2]), Math.min(b[3], clip[3])];
    return v[0] < v[2] && v[1] < v[3] ? v : null;
  };
  const mul = (a, b, c, d, e, f) => { const [A, B, C, D, E, F] = m; m = [A * a + C * b, B * a + D * b, A * c + C * d, B * c + D * d, A * e + C * f + E, B * e + D * f + F]; };
  const pt = (x, y) => [m[0] * x + m[2] * y + m[4], m[1] * x + m[3] * y + m[5]];
  const num = (name, ...v) => { if (v.some((x) => typeof x !== "number" || Number.isNaN(x))) bad.push(`${name}(${v.join(", ")})`); };
  const radius = (name, ...r) => { for (const x of r.flat()) if (x < 0) throw new RangeError(`${name}: отрицательный радиус ${x}`); };
  const gradient = () => ({ addColorStop(o, col) {
    if (!(o >= 0 && o <= 1)) throw new RangeError(`addColorStop: доля ${o}`);
    if (!COLOR.test(col)) throw new SyntaxError(`addColorStop: цвет ${col}`);
  } });
  const c = {
    text, rects, bad, font: "10px sans", fillStyle: "#000", strokeStyle: "#000", lineWidth: 1, lineCap: "butt", lineJoin: "miter",
    textAlign: "left", textBaseline: "alphabetic", globalAlpha: 1, shadowBlur: 0, shadowColor: "#000",
    measureText(t) {
      const px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10;
      return { width: [...String(t)].length * px * 0.55, actualBoundingBoxAscent: px * 0.7, actualBoundingBoxDescent: 0 };
    },
    fillText(t, x, y) {
      num("fillText", x, y);
      const w = this.measureText(t).width, a = this.textAlign, px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10;
      const x0 = a === "center" ? x - w / 2 : a === "right" ? x - w : x;
      const ps = [pt(x0, y), pt(x0 + w, y), pt(x0, y - px * 0.7), pt(x0 + w, y - px * 0.7)];
      const v = seen([Math.min(...ps.map((q) => q[0])), Math.min(...ps.map((q) => q[1])), Math.max(...ps.map((q) => q[0])), Math.max(...ps.map((q) => q[1]))]);
      if (v && this.globalAlpha > 0) text.push({ t, px: px * Math.hypot(m[0], m[1]), x0: v[0], y0: v[1], x1: v[2], y1: v[3] });
    },
    fillRect(x, y, w, h) {
      num("fillRect", x, y, w, h);
      const a = pt(x, y), b = pt(x + w, y + h), v = seen([Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[0], b[0]), Math.max(a[1], b[1])]);
      if (v) rects.push(v);
    },
    save() { stack.push([m.slice(), clip]); },
    restore() { if (stack.length) [m, clip] = stack.pop(); },
    beginPath() { path = null; },
    clip() { clip = path ? (clip ? seen(path) ?? [0, 0, 0, 0] : path) : [0, 0, 0, 0]; },
    translate(x, y) { num("translate", x, y); mul(1, 0, 0, 1, x, y); },
    scale(x, y) { num("scale", x, y); mul(x, 0, 0, y, 0, 0); },
    rotate(a) { num("rotate", a); mul(Math.cos(a), Math.sin(a), -Math.sin(a), Math.cos(a), 0, 0); },
    transform(a, b, c2, d, e, f) { num("transform", a, b, c2, d, e, f); mul(a, b, c2, d, e, f); },
    arc(x, y, r) { num("arc", x, y, r); radius("arc", r); grow(x, y, r); },
    ellipse(x, y, rx, ry) { num("ellipse", x, y, rx, ry); radius("ellipse", rx, ry); grow(x, y, Math.max(rx, ry)); },
    roundRect(x, y, w, h, r) { num("roundRect", x, y, w, h); radius("roundRect", r); grow(x, y); grow(x + w, y + h); },
    moveTo(x, y) { num("moveTo", x, y); grow(x, y); }, lineTo(x, y) { num("lineTo", x, y); grow(x, y); },
    rect(x, y, w, h) { num("rect", x, y, w, h); grow(x, y); grow(x + w, y + h); },
    setLineDash(seg) { if (!Array.isArray(seg)) throw new TypeError("setLineDash"); },
    createLinearGradient(...a) { num("createLinearGradient", ...a); return gradient(); },
    createRadialGradient(...a) { num("createRadialGradient", ...a); radius("createRadialGradient", a[2], a[5]); return gradient(); },
    createConicGradient(...a) { num("createConicGradient", ...a); return gradient(); },
  };
  for (const k of ["closePath", "fill", "stroke", "strokeText", "strokeRect", "drawImage"]) c[k] = () => {};
  return c;
}

/** Параметры по схеме: умолчания, цвета — из темы. */
function params(skin, th, over = {}) {
  const p = { $motion: over.$motion ?? "full" };
  for (const d of skin.params) { const v = d.key in over ? over[d.key] : d.def; p[d.key] = d.type === "color" ? v || th[d.theme] : v; }
  return p;
}

const state = (now) => { const d = new Date(now); return { now, d, H: d.getHours(), M: d.getMinutes(), S: d.getSeconds(), ms: d.getMilliseconds() }; };

/** Ответ draw допустим по контракту; возвращает его в виде объекта. */
function checkReply(r, now, W, H, where) {
  if (r === undefined) return { next: undefined };
  if (typeof r === "number") { assert.ok(r > 0 && r <= 61000, `${where}: срок ${r}`); return { next: r }; }
  assert.equal(typeof r, "object", `${where}: ответ ${r}`);
  const known = new Set(["next", "motion", "sharp", "key"]);
  for (const k of Object.keys(r)) assert.ok(known.has(k), `${where}: лишнее поле ${k}`);
  if ("next" in r) assert.ok(Number.isFinite(r.next) && r.next >= 1 && r.next <= 61000, `${where}: next ${r.next}`);
  const okRect = (q, what) => {
    assert.ok(Array.isArray(q) && q.length === 4 && q.every(Number.isInteger), `${where}: ${what} ${JSON.stringify(q)}`);
    assert.ok(q[0] >= 0 && q[1] >= 0 && q[2] > 0 && q[3] > 0 && q[0] + q[2] <= W && q[1] + q[3] <= H, `${where}: ${what} за экраном ${q}`);
  };
  if (r.motion) {
    const mo = r.motion;
    assert.ok(mo.until > now && (mo.until === Infinity || mo.until - now <= 10000), `${where}: motion.until через ${mo.until - now} мс`);
    assert.ok(mo.fps === undefined || (mo.fps >= 1 && mo.fps <= 30), `${where}: fps ${mo.fps}`);
    assert.ok(mo.kind === undefined || mo.kind === "anim" || mo.kind === "transition", `${where}: kind ${mo.kind}`);
    if (mo.rect != null) okRect(mo.rect, "motion.rect");
  }
  if (r.sharp) { assert.ok(Array.isArray(r.sharp)); r.sharp.forEach((q) => okRect(q, "sharp")); }
  if ("key" in r) assert.equal(typeof r.key, "boolean");
  return r;
}

/** Текст и заливки — в пределах экрана; кегль текста скинов «живых сцен» — не меньше 18 px (масштаб 240 → экран). */
function checkBounds(c, W, H, where, minPx) {
  assert.deepEqual(c.bad, [], `${where}: NaN в координатах`);
  for (const x of c.text) {
    const w = `${where}: «${x.t}» ${x.x0.toFixed(1)}..${x.x1.toFixed(1)} × ${x.y0.toFixed(1)}..${x.y1.toFixed(1)}`;
    assert.ok(x.x0 >= -1 && x.x1 <= W + 1 && x.y0 >= -1 && x.y1 <= H + 1, `за экраном: ${w}`);
    if (minPx) assert.ok(x.px >= minPx - 0.01, `мельче ${minPx.toFixed(1)} px: ${w} (${x.px.toFixed(1)} px)`);
  }
  for (const [x0, y0, x1, y1] of c.rects) assert.ok(x0 >= -1 && y0 >= -1 && x1 <= W + 1 && y1 <= H + 1, `${where}: заливка за экраном ${[x0, y0, x1, y1].map((v) => v.toFixed(1))}`);
}

const LIVE = new Set(["big", "seg", "analog", "flip", "nixie", "matrix", "sun", "mercury", "orbits", "words", "tide", "radar", "swarm"]);
const AMBIENT = new Set(["tide"]);  // вечное движение по умолчанию (у «Роя» по умолчанию — только волна раз в 10 с)
const LONG = "Очень длинное название без пробелов ".repeat(6);

// ---------- 13 живых скинов на месте ----------
assert.deepEqual(SKINS.map((k) => k.id), ["big", "seg", "analog", "flip", "nixie", "matrix", "sun", "mercury", "orbits", "words", "tide", "radar", "swarm", "world", "info", "stack"]);
assert.equal(new Set(SKINS.map((k) => k.id)).size, SKINS.length, "id без повторов");

// ---------- все варианты настроек, темы, размеры и моменты: без ошибок, по контракту, в пределах экрана ----------
const times = [
  new Date(2026, 10, 1, 12, 34, 56, 120).getTime(), new Date(2026, 11, 31, 23, 59, 59, 990).getTime(), new Date(2026, 0, 5, 3, 0, 0, 5).getTime(),
  new Date(2026, 5, 21, 0, 0, 1, 400).getTime(), new Date(2026, 2, 1, 21, 0, 0, 0).getTime(), new Date(2026, 8, 22, 6, 15, 30, 700).getTime(),
  new Date(2026, 3, 10, 19, 45, 0, 250).getTime(),
];
let drawn = 0;
for (const skin of SKINS) {
  assert.ok([1000, 60000].includes(skin.period(params(skin, sc.THEMES.night))), `${skin.id}: period`);
  const variants = [{}];
  for (const d of skin.params) {
    if (d.type === "bool") variants.push({ [d.key]: !d.def });
    if (d.type === "select") for (const [o] of d.options) variants.push({ [d.key]: o });
    if (d.type === "range") variants.push({ [d.key]: d.min }, { [d.key]: d.max });
    if (d.type === "text") variants.push({ [d.key]: "" }, { [d.key]: LONG }, { [d.key]: "78.2, 15.6" }, { [d.key]: "-33.9, 151.2" });
    if (d.type === "color") variants.push({ [d.key]: "#123456" });
  }
  variants.push(Object.fromEntries(skin.params.filter((d) => d.type === "bool").map((d) => [d.key, false])));
  variants.push(Object.fromEntries(skin.params.filter((d) => d.type === "select").map((d) => [d.key, d.options.at(-1)[0]])));
  variants.push({ $motion: "reduced" }, { $motion: "reduced", ...Object.fromEntries(skin.params.filter((d) => d.type === "bool").map((d) => [d.key, true])) });
  for (const v of variants) for (const thId of ["night", "paper", "term"]) for (const [W, H] of [[240, 240], [480, 320], [320, 480]]) {
    const th = sc.THEMES[thId], p = params(skin, th, v), mem = {};
    for (const at of times) for (const dt of [0, 40, 400]) {  // тот же mem: смена значения и кадры перехода
      const now = at + dt, c = ctx(), where = `${skin.id} ${thId} ${W}x${H} ${JSON.stringify(v)} ${new Date(now).toISOString()}`;
      c.save();
      const r = skin.draw(c, state(now), p, th, W, H, mem);
      c.restore();
      if (LIVE.has(skin.id)) checkReply(r, now, W, H, where);
      checkBounds(c, W, H, where, LIVE.has(skin.id) ? 18 * Math.min(W, H) / 240 : 0);
      drawn++;
    }
  }
}

// ---------- движение — событие: минута на 240×240 так, как её прошла бы страница ----------
/** Прогон скина от t0 до t1 по его же ответам: в движении — кадры по fps, в покое — через next. */
function run(skin, t0, t1, over = {}) {
  const th = sc.THEMES.night, p = params(skin, th, over), mem = {}, log = [];
  for (let now = t0, n = 0; now < t1 && n < 20000; n++) {
    const r = skin.draw(ctx(), state(now), p, th, 240, 240, mem);
    const o = checkReply(r, now, 240, 240, `${skin.id} прогон`);
    const step = o.motion ? Math.max(1, Math.round(1000 / (o.motion.fps ?? 30))) : Math.max(1, Math.min(o.next ?? 1000, t1 - now));
    log.push({ now, step: Math.min(step, t1 - now), ...o });
    now += step;
  }
  return log;
}
const area = (q) => (q ? q[2] * q[3] : 240 * 240) / (240 * 240);
const share = (log) => log.reduce((s, x) => s + (x.motion ? area(x.motion.rect) * x.step : 0), 0) / log.reduce((s, x) => s + x.step, 0);

const T = new Date(2026, 10, 27, 14, 34, 50, 0).getTime();  // день, за 10 с до смены минуты
for (const skin of SKINS.filter((k) => LIVE.has(k.id))) {
  // покой: середина минуты — движется мало и в малой рамке
  const quiet = run(skin, T + 20000, T + 60000), q = share(quiet);
  assert.ok(q <= (AMBIENT.has(skin.id) ? 0.25 : 0.08), `${skin.id}: в покое движется ${(q * 100).toFixed(1)} % экрана`);
  for (const x of quiet) if (x.motion && !AMBIENT.has(skin.id) && skin.id !== "swarm") assert.ok(area(x.motion.rect) <= 0.15, `${skin.id}: рамка движения в покое ${x.motion.rect}`);
  // смена минуты: у анимированных скинов — движение, оно кончается кадром key
  const flip = run(skin, T + 9000, T + 18000);
  const moved = flip.some((x) => x.motion && x.now >= T + 10000), keyed = flip.some((x) => x.key && x.now >= T + 10000);
  if (!["sun", "tide", "analog"].includes(skin.id)) assert.ok(moved, `${skin.id}: смена минуты без движения`);
  if (moved && !AMBIENT.has(skin.id)) assert.ok(keyed, `${skin.id}: переход не закончился кадром key`);
  // кадры перехода — не дольше 10 с подряд
  let streak = 0;
  for (const x of flip) { streak = x.motion ? streak + x.step : 0; assert.ok(AMBIENT.has(skin.id) || streak <= 10000, `${skin.id}: движение без конца`); }
}
// у «Прилива» на смене часа вода стекает: переход на весь экран
{
  const tide = SKINS.find((k) => k.id === "tide"), H0 = new Date(2026, 10, 27, 14, 59, 59, 0).getTime();
  const log = run(tide, H0, H0 + 4000, { waves: false });
  assert.ok(log.some((x) => x.motion?.kind === "transition"), "прилив: слив на новом часе");
  assert.ok(log.some((x) => x.key), "прилив: слив кончается кадром key");
}
// без анимации (где она выключается) — смена минуты без движения
for (const [id, over] of [["big", { anim: false, blink: false, seconds: "no" }], ["flip", { anim: false, seconds: false }], ["nixie", { anim: false, seconds: false }],
  ["matrix", { anim: false, seconds: "no" }], ["analog", { seconds: false }], ["seg", { seconds: false }], ["radar", { sweep: "always" }]]) {
  const log = run(SKINS.find((k) => k.id === id), T + 9000, T + 12000, over);
  if (id === "radar") assert.ok(log.every((x) => x.motion), "радар «всё время»: луч движется");
  else if (id === "seg") assert.ok(log.filter((x) => x.motion).length < 40, "ВЛИ без секунд: только вспышка сегментов минут");
  else assert.ok(!log.some((x) => x.motion), `${id}: без анимации движется`);
}

// под нагрузкой (p.$motion = "reduced"): ни одного вечного движения и не чаще 15 кадров/с — даже с «постоянными» настройками
for (const skin of SKINS.filter((k) => LIVE.has(k.id))) {
  const all = { $motion: "reduced", sweep: skin.id === "radar" ? "always" : true, waves: true, glide: true, blink: true, wave: "1" };
  for (const x of run(skin, T + 9000, T + 18000, all)) if (x.motion) {
    assert.ok(x.motion.until !== Infinity, `${skin.id}: вечное движение под нагрузкой`);
    assert.ok(x.motion.fps <= 15, `${skin.id}: ${x.motion.fps} кадров/с под нагрузкой`);
  }
}
// у одного перехода одна рамка: пока движение идёт без перерыва, rect не меняется (кроме вечного фона)
for (const skin of SKINS.filter((k) => LIVE.has(k.id) && !AMBIENT.has(k.id))) {
  let prev = null;
  for (const x of run(skin, T + 9000, T + 18000)) {
    if (x.motion && prev?.motion && prev.motion.until !== Infinity) {
      const a = prev.motion.rect, b = x.motion.rect, inside = !a || (b && b[0] >= a[0] && b[1] >= a[1] && b[0] + b[2] <= a[0] + a[2] && b[1] + b[3] <= a[1] + a[3]);
      assert.ok(inside || JSON.stringify(a) === JSON.stringify(b), `${skin.id}: рамка перехода растёт ${a} -> ${b}`);
    }
    prev = x;
  }
}

// цвета тем и хронопалитры — точные уровни RGB565: плоские заливки не дизерятся
{
  const exact = (h) => { const [r, g, b] = [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16)); return r === (((r >> 3) << 3) | (r >> 5)) && g === (((g >> 2) << 2) | (g >> 6)) && b === (((b >> 3) << 3) | (b >> 5)); };
  for (const th of Object.values(sc.THEMES)) for (const [k, v] of Object.entries(th)) if (/^#/.test(v)) assert.ok(exact(v), `тема ${th.name}.${k} = ${v}`);
  for (let h = 0; h < 48; h++) { const v = sc.chrono(Date.UTC(2026, 2, 20, 0, h * 30)); assert.ok(exact(v.acc) && exact(v.acc2), `хронопалитра ${v.acc} ${v.acc2}`); }
}

// ---------- хронопалитра: индиго ночью, роза в сумерки, золото днём ----------
{
  const msk = { lat: 55.75, lon: 37.62 }, at = (h, m = 0) => Date.UTC(2026, 5, 21, h - 3, m);  // Москва, UTC+3
  const night = sc.chrono(at(1, 30), msk), day = sc.chrono(at(13), msk);
  const ch = (h) => [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16));
  const [nr, ng, nb] = ch(night.acc), [dr, dg, db] = ch(day.acc);
  assert.ok(nb === 255 && nr < 160 && ng < 120, `ночь — индиго: ${night.acc}`);
  assert.ok(dr === 255 && dg > 150 && db < 40, `день — золото: ${day.acc}`);
  assert.ok(night.night > 0.9 && day.night === 0);
  // сразу после заката (синий час) — роза: красный 255, синий заметен
  const sun = sc.sunTimes(at(12), msk.lat, msk.lon), dusk = sc.chrono(sun.set + 10 * 60000, msk), [ur, , ub] = ch(dusk.acc);
  assert.ok(ur === 255 && ub > 60, `сумерки — роза: ${dusk.acc}`);
  for (const v of [night, day, dusk]) for (const col of [v.acc, v.acc2]) assert.ok(ch(col).includes(255), `насыщенный цвет: ${col}`);
  assert.equal(sc.chrono(at(13)).acc, day.acc, "без координат — Москва");
  assert.equal(sc.solar(at(13), msk).f > 0.4, true);
}

// ---------- время словами ----------
{
  const say = (h, m) => sc.timeWords(h, m).map((x) => x[0]).join(" ");
  assert.equal(say(0, 0), "полночь");
  assert.equal(say(12, 0), "полдень");
  assert.equal(say(13, 0), "ровно час");
  assert.equal(say(9, 45), "без четверти десять");
  assert.equal(say(17, 20), "двадцать минут шестого");
  assert.equal(say(17, 21), "двадцать одна минута шестого");
  assert.equal(say(17, 12), "двенадцать минут шестого");
  assert.equal(say(17, 33), "тридцать три минуты шестого");
  assert.equal(say(10, 40), "без двадцати одиннадцать");
  assert.equal(say(11, 59), "без минуты двенадцать");
  assert.equal(say(23, 30), "половина двенадцатого");
  assert.equal(say(12, 15), "четверть первого");
  for (let h = 0; h < 24; h++) for (let m = 0; m < 60; m++) assert.ok(sc.timeWords(h, m).every(([s]) => s && !s.includes("undefined")), `${h}:${m}`);
}

console.log(`OK: скины часов — ${SKINS.length} (${drawn} отрисовок): контракт движения, границы экрана, кегли, движение — событие; хронопалитра, время словами`);
