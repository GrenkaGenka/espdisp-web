// Живые скины из прототипов 240×240: «Сейчас играет» (Аура, Винил, Кассета, Спектр, Караоке), экран «Уведомлений»
// (Стопка, Хроника, Значки, Важное), «Динамические уведомления» (Остров, Тост с кольцом, Группа ×N, Важное поверх),
// новые источники (Сенсоры, Погода, Календарь, Статус, Заставки) и переходы TRANSITIONS. Каждый скин рисуется без данных
// и с данными на заглушке 2D-контекста (она учитывает translate и scale) и отвечает по контракту движения:
// число мс или {next, motion: {until, fps, rect, kind}, sharp, key}. Тайминги Popups: пружина появления, уход, ~30 кадров/с.
// node --test web/tests/
import assert from "node:assert/strict";
import { test } from "node:test";
import * as sc from "../scenes.js";

/** Заглушка 2D-контекста: ничего не рисует, но знает translate/scale (поворот — нет), измеряет текст и запоминает,
 *  где стоит текст (в пикселях экрана) и что рисовали drawImage. */
function ctx() {
  const calls = { text: [], images: [] };
  const c = {
    calls, font: "10px sans", fillStyle: "#000", strokeStyle: "#000", lineWidth: 1, lineCap: "butt", lineJoin: "miter", textAlign: "left",
    textBaseline: "alphabetic", globalAlpha: 1, globalCompositeOperation: "source-over", letterSpacing: "0px", shadowBlur: 0, shadowColor: "",
    imageSmoothingEnabled: true, imageSmoothingQuality: "low",
    _m: { a: 1, d: 1, e: 0, f: 0 }, _st: [],
    save() { this._st.push({ ...this._m }); },
    restore() { this._m = this._st.pop() ?? { a: 1, d: 1, e: 0, f: 0 }; },
    translate(x, y) { assert.ok(Number.isFinite(x) && Number.isFinite(y), "translate"); this._m.e += this._m.a * x; this._m.f += this._m.d * y; },
    scale(x, y) { this._m.a *= x; this._m.d *= y; },
    measureText(t) {
      const px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10;
      return { width: [...String(t)].length * px * 0.55, actualBoundingBoxAscent: px * 0.7, actualBoundingBoxDescent: 0 };
    },
    fillText(t, x, y) {
      assert.ok(Number.isFinite(x) && Number.isFinite(y), `fillText «${t}» в ${x},${y}`);
      const w = this.measureText(t).width, a = this.textAlign, m = this._m, x0 = a === "center" ? x - w / 2 : a === "right" ? x - w : x;
      calls.text.push({ t: String(t), x0: m.e + m.a * x0, x1: m.e + m.a * (x0 + w), y: m.f + m.d * y, alpha: this.globalAlpha });
    },
    drawImage(img) { calls.images.push(img); },
    createImageData(w, h) { return { width: w, height: h, data: new Uint8ClampedArray(w * h * 4) }; },
    getImageData(x, y, w, h) { return { width: w, height: h, data: new Uint8ClampedArray(w * h * 4).fill(90) }; },
    createLinearGradient() { return { addColorStop() {} }; },
    createRadialGradient() { return { addColorStop() {} }; },
    createConicGradient() { return { addColorStop() {} }; },
  };
  for (const m of ["fillRect", "beginPath", "arc", "roundRect", "rect", "clip", "transform", "moveTo", "lineTo", "closePath", "fill", "stroke",
    "strokeText", "strokeRect", "putImageData", "ellipse", "quadraticCurveTo", "bezierCurveTo", "setLineDash"]) c[m] = () => {};
  return c;
}
/** Заглушка без того, чего нет в ctx() web/tests/scenes.test.mjs (градиенты, кривые, пиксели): скины обязаны обходиться. */
function bareCtx() {
  const c = ctx();
  for (const m of ["createLinearGradient", "createRadialGradient", "createConicGradient", "quadraticCurveTo", "bezierCurveTo", "createImageData", "getImageData", "setLineDash"]) delete c[m];
  return c;
}

const TH = sc.THEMES.night;
const nowT = new Date(2026, 10, 27, 14, 34, 56).getTime();
const LONG = "Очень длинное название без пробелов и с эмодзи 😀🎵 ".repeat(6) + "Ы".repeat(80);
const SIZES = [[240, 240], [480, 320], [320, 480], [160, 128]];
const NEW = {
  media: ["aura", "vinyl", "tape", "spectrum", "karaoke"],
  notify: ["pile", "chronicle", "orbs", "urgent"],
  sensors: ["sweep", "gauge"],
  ambient: ["warp", "fire", "plasma", "pet", "firtree", "star", "lampsnow", "lampyard", "lampfield"],
};

/** Параметры по схеме: умолчания, цвета из темы, поверх — v. */
const paramsOf = (skin, v = {}, th = TH) => {
  const p = {};
  for (const d of skin.params) p[d.key] = d.type === "color" ? th[d.theme] : d.def;
  return { ...p, ...v };
};
/** Варианты настроек: умолчания, каждый bool наоборот, каждый select, края range, «reduced». */
function variants(skin) {
  const out = [{}, { $motion: "reduced" }];
  for (const d of skin.params) {
    if (d.type === "bool") out.push({ [d.key]: !d.def });
    if (d.type === "select") for (const [o] of d.options) out.push({ [d.key]: o });
    if (d.type === "range") out.push({ [d.key]: d.min }, { [d.key]: d.max });
    if (d.type === "text") out.push({ [d.key]: "" }, { [d.key]: LONG });
  }
  return out;
}

const okRect = (r, W, H) => Array.isArray(r) && r.length === 4 && r.every(Number.isFinite) && r[0] >= 0 && r[1] >= 0 && r[2] >= 0 && r[3] >= 0 &&
  r[0] + r[2] <= W && r[1] + r[3] <= H;
/** Ответ draw по контракту движения. */
function checkRet(r, where, now, W, H, popup = false) {
  if (r === undefined) return;
  if (typeof r === "number") { assert.ok(Number.isFinite(r) && r > 0, `${where}: число ${r}`); return; }
  assert.ok(r && typeof r === "object", `${where}: ответ ${r}`);
  for (const k of Object.keys(r)) assert.ok(["next", "motion", "sharp", "key"].includes(k), `${where}: лишнее поле ${k}`);
  if ("next" in r) assert.ok(Number.isFinite(r.next) && r.next >= 1 && r.next <= 3600000, `${where}: next ${r.next}`);
  if (r.motion) {
    const m = r.motion;
    assert.ok((popup && m.until === undefined) || m.until === Infinity || (Number.isFinite(m.until) && m.until >= now), `${where}: until ${m.until} < now`);
    assert.ok(m.fps === undefined || (m.fps >= 1 && m.fps <= 60), `${where}: fps ${m.fps}`);
    assert.ok(m.rect == null || okRect(m.rect, W, H), `${where}: motion.rect ${JSON.stringify(m.rect)} вне ${W}x${H}`);
    assert.ok(m.kind === undefined || m.kind === "anim" || m.kind === "transition", `${where}: kind ${m.kind}`);
    if (m.rect && "next" in r) assert.ok(r.next <= Math.ceil(1000 / (m.fps || 30)) + 1, `${where}: next ${r.next} реже fps ${m.fps}`);
  }
  if (r.sharp !== undefined) {
    assert.ok(Array.isArray(r.sharp), `${where}: sharp`);
    for (const s of r.sharp) assert.ok(okRect(s, W, H), `${where}: sharp ${JSON.stringify(s)} вне ${W}x${H}`);
  }
  if ("key" in r) assert.equal(typeof r.key, "boolean", `${where}: key`);
}
/** Текст внутри экрана (видимый: прозрачный не в счёт). */
function checkText(c, where, W, H) {
  for (const x of c.calls.text) {
    if (x.alpha <= 0.02) continue;
    const at = `${where}: «${x.t.slice(0, 24)}» x ${x.x0.toFixed(0)}..${x.x1.toFixed(0)} y ${x.y.toFixed(0)}`;
    assert.ok(x.x0 >= -1 && x.x1 <= W + 1, `за краем по ширине: ${at}`);
    assert.ok(x.y >= 0 && x.y <= H + 1, `за краем по высоте: ${at}`);
  }
}

// ---------- данные для каждого источника: без данных, мусор, нормальные, крайние ----------
const cover = { width: 300, height: 200 };
const track = (title, extra = {}) => ({ available: true, app: "Spotify", title, artist: "Исполнитель", album: "Альбом", playing: true, position: 83, duration: 215, at: nowT, ...extra });
const note = (i, title, body, app, extra = {}) => ({ id: String(i), appId: `app${i % 3}`, app, title, body, time: nowT - i * 60000, recv: nowT - 500 - i * 100, ...extra });
const DATA = {
  media: [undefined, { status: { available: false, reason: LONG } }, { status: { available: true }, media: null },
    { status: { available: true }, media: track("") },
    { status: { available: true }, media: track("Короткий") },
    { status: { available: true }, media: track(LONG, { artist: LONG, album: LONG }), cover, coverId: "c1" },
    { status: { available: true }, media: track("Пауза", { playing: false }) },
    { status: { available: true }, media: track("Поток", { duration: 0 }) },
    { status: { available: true }, media: track("Уровни", { bands: Array.from({ length: 16 }, (_, i) => i / 15) }) },
    { status: { available: true }, media: track("Уровни криво", { bands: [2, "x", null, -1], colors: ["#ff0000", "nope", "#00ff00"] }) },
    { status: { available: true }, media: { title: "Мусор", position: "x", duration: null, at: "y" } }],
  notify: [undefined, { status: { available: false, reason: "нет" } }, { status: { available: true }, items: [], allowed: 0 },
    { status: { available: true }, items: [], allowed: 2 },
    { status: { available: true }, allowed: 3, items: [note(4, "Старое", "из центра", "Почта", { recv: 0 }), note(3, "Анна", "Привет", "Telegram"), note(1, "Срочно", LONG, LONG)] },
    { status: { available: true }, allowed: 3, items: [note(2, "", "", ""), note(1, LONG, LONG, "A", { important: true, appId: "espdisp.notify", local: true })] },
    { status: { available: true }, allowed: 9, items: Array.from({ length: 60 }, (_, i) => note(60 - i, `Заголовок ${i}`, `Текст ${i}`, `Прил ${i % 7}`)) }],
  sensors: [undefined, null, "мусор", { status: { available: false, reason: "нет счётчиков" } }, { cpu: "x", ram: null },
    { cpu: 37, ram: 62, netDown: 4.2, netUp: 0.4, time: nowT },
    { cpu: 99, ram: 100, gpu: 87, cpuTemp: 91, gpuTemp: 72, netDown: 840, netUp: 30, time: nowT - 1000 },
    { cpu: -5, ram: 250, gpu: "x", cpuTemp: null, netDown: -3, netUp: "y", time: nowT },
    { cpu: 50, ram: 50, netDown: 1, netUp: 1, time: nowT - 120000 }],
  ambient: [undefined],
};
// кадры подряд: с той же памятью, вперёд по времени (появление, движение, покой, через минуту и через полчаса)
const STEPS = [0, 33, 66, 400, 1200, 3100, 9000, 31000, 65000, 30 * 60000];

for (const [srcId, ids] of Object.entries(NEW)) {
  test(`${srcId}: новые скины рисуются без данных и с данными, отвечают по контракту`, () => {
    const src = sc.SOURCES.find((s) => s.id === srcId);
    assert.ok(src && !src.later, `источник ${srcId}`);
    let n = 0;
    for (const id of ids) {
      const skin = src.skins.find((k) => k.id === id);
      assert.ok(skin, `${srcId}/${id}`);
      assert.ok(skin.name && Array.isArray(skin.params));
      for (const d of skin.params) assert.ok(d.type === "color" ? d.theme in TH : d.def !== undefined, `${id}.${d.key}: умолчание`);
      for (const v of variants(skin)) for (const data of DATA[srcId]) for (const [W, H] of v.$motion ? [[240, 240]] : SIZES) {
        const mem = {}, p = paramsOf(skin, v);
        for (const dt of STEPS) {
          const now = nowT + dt, st = src.state(now, data), c = ctx(), where = `${srcId}/${id} ${W}x${H} ${JSON.stringify(v)} +${dt}`;
          c.save(); const r = skin.draw(c, st, p, TH, W, H, mem); c.restore();
          checkRet(r, where, now, W, H);
          checkText(c, where, W, H);
          n++;
        }
      }
      // миниатюра: образец данных, свежая память
      if (src.sample) { const c = ctx(); checkRet(skin.draw(c, src.sample(nowT), paramsOf(skin), TH, 240, 240, {}), `${id}: образец`, nowT, 240, 240); checkText(c, `${id}: образец`, 240, 240); }
      // и в каждой теме
      for (const th of Object.values(sc.THEMES)) skin.draw(ctx(), src.sample ? src.sample(nowT) : src.state(nowT), paramsOf(skin, {}, th), th, 240, 240, {});
    }
    assert.ok(n > 100);
  });
}

test("новые скины не зовут то, чего нет в заглушке scenes.test.mjs (градиенты, кривые, пиксели)", () => {
  for (const srcId of ["media", "notify"]) {
    const src = sc.SOURCES.find((s) => s.id === srcId);
    for (const id of NEW[srcId]) for (const data of DATA[srcId]) {
      const skin = src.skins.find((k) => k.id === id), mem = {};
      for (const dt of STEPS) skin.draw(bareCtx(), src.state(nowT + dt, data), paramsOf(skin), TH, 480, 320, mem);
    }
  }
  for (const skin of sc.POPUP_SKINS) skin.draw(bareCtx(), popView(), paramsOf(skin), TH, 240, 160);
});

/** Заглушка, запоминающая все заливки (цвет и прямоугольник) — по ним сравниваются кадры. */
function recCtx() {
  const c = ctx(), rec = [], fr = c.fillRect;
  c.fillRect = function (...a) { rec.push(`${this.fillStyle}|${a.map((v) => +v.toFixed(2)).join(",")}`); fr.apply(this, a); };
  c.arc = function (...a) { rec.push(`arc|${this.fillStyle}|${a.map((v) => +v.toFixed(2)).join(",")}`); };
  c.fill = function () { rec.push(`fill|${this.fillStyle}`); };
  for (const m of ["moveTo", "lineTo"]) c[m] = function (...a) { rec.push(`${m}|${a.map((v) => +v.toFixed(2)).join(",")}`); };
  return Object.assign(c, { rec });
}

test("Камин: «назад» — те же кадры наоборот, «туда и обратно» разворачивается на границе, кадр зависит только от времени", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "fire");
  const frame = (v, now, mem = {}) => { const c = recCtx(); c.save(); skin.draw(c, src.state(now, undefined), paramsOf(skin, { clock: "no", ...v }), TH, 240, 240, mem); c.restore(); return c.rec.join(";"); };
  for (const T of [0, 1234, 40000, 123456]) {
    assert.equal(frame({ dir: "back" }, -(nowT + T)), frame({ dir: "fwd" }, nowT + T), `назад в −${T} = вперёд в +${T}`);
  }
  assert.equal(frame({ dir: "fwd" }, nowT + 777, {}), frame({ dir: "fwd" }, nowT + 777, { lt: 5, f: [1] }), "память не влияет на кадр");
  assert.notEqual(frame({ dir: "fwd" }, nowT), frame({ dir: "fwd" }, nowT + 400), "огонь идёт");
  const P = 8000, base = 2 * P * 1000;  // начало периода «туда и обратно» (полпериода 8 с)
  for (const x of [300, 2500, 7000]) {
    assert.equal(frame({ dir: "ping", swing: 8 }, base + x), frame({ dir: "fwd" }, x), "до разворота — вперёд");
    assert.equal(frame({ dir: "ping", swing: 8 }, base + P + x), frame({ dir: "fwd" }, P - x), "после разворота время идёт назад");
  }
});

test("Камин: языки, пиксель, кадры и часы — любые сочетания в пределах экрана и по контракту", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "fire");
  const d = (k) => skin.params.find((x) => x.key === k);
  assert.deepEqual(d("fps").options.map((o) => o[0]), [10, 15, 20, 30]);
  assert.ok(d("tongues").min === 3 && d("tongues").max === 12 && d("csize").min === 16 && d("csize").max === 64);
  assert.ok(d("fsize").min === 40 && d("fsize").max === 130 && d("fsize").def === 100, "размер пламени: 100 % — как было");
  assert.deepEqual(d("clock").options.map((o) => o[0]), ["no", "text", "swarm", "nixie", "seg"]);
  for (const old of [true, "top", "mid", "bottom"]) assert.equal(d("clock").compat[String(old)], "text", `прежнее ${old} — текстовые часы`);
  assert.equal(d("clock").compat.false, "no");
  assert.deepEqual(skin.pull, { src: "clock", skins: ["swarm", "nixie", "seg"] });
  for (const [W, H] of [[240, 240], [480, 320]]) for (const clock of ["no", "text", "swarm", "nixie", "seg"]) for (const csize of [16, 22, 64]) for (const tongues of [3, 7, 12]) {
    const v = { clock, csize, tongues, csec: csize === 64, cdate: csize !== 22, h24: csize !== 16, cell: csize === 22 ? 2 : 3, fps: [10, 15, 20, 30][tongues % 4], dir: ["fwd", "back", "ping"][csize % 3], ccolor: "fg",
      cx: [0, 50, 100][tongues % 3], cy: [100, 0, 50][csize % 3], cscale: [25, 40, 100][tongues % 3], fsize: [40, 100, 130][csize % 3] };
    const mem = {};
    for (const dt of [0, 66, 1000, 9000]) {
      const now = nowT + dt, c = ctx(), where = `fire ${W}x${H} ${JSON.stringify(v)} +${dt}`;
      c.save(); const r = skin.draw(c, src.state(now), paramsOf(skin, v), TH, W, H, mem); c.restore();
      checkRet(r, where, now, W, H); checkText(c, where, W, H);
      assert.equal(r.motion.fps, v.fps, `${where}: fps`);
      assert.equal(!!r.sharp, clock === "text", `${where}: sharp — только у текстовых часов (прозрачный блок над огнём шёл бы без потерь каждый кадр)`);
    }
  }
});

test("Камин: размер пламени меняет только пламя; 100 % — прежний кадр без часов; часы-скины рисуют чужие скины без анимаций", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "fire");
  const frame = (v, now = nowT + 3000) => { const c = recCtx(); c.save(); skin.draw(c, src.state(now), paramsOf(skin, { clock: "no", ...v }), TH, 240, 240, {}); c.restore(); return c.rec; };
  const flameRows = (rec) => rec.filter((x) => /,3,3$|,\d+,3$/.test(x) && !x.startsWith("#2b170d")).length;
  const a = frame({ fsize: 100 }), small = frame({ fsize: 40 }), big = frame({ fsize: 130 });
  assert.notDeepEqual(a, small); assert.notDeepEqual(a, big);
  assert.ok(flameRows(small) < flameRows(a) && flameRows(a) < flameRows(big), `заливок пламени ${flameRows(small)} < ${flameRows(a)} < ${flameRows(big)}`);
  const wall = (rec) => rec.slice(0, rec.findIndex((x) => /,3,3$/.test(x)));  // кирпичи идут до первой клетки пламени
  assert.deepEqual(wall(small), wall(a), "кирпичи не зависят от размера пламени");
  // часы-скины: кадр идёт и без анимаций — без меняющихся долей секунды двух кадров одной секунды одинаковы
  const base = new Date(2026, 10, 27, 14, 34, 56).getTime();
  const part = (clock, now) => frame({ clock }, now).slice(frame({ clock: "no" }, now).length);  // заливки самих часов: идут последними
  for (const clock of ["swarm", "nixie", "seg"]) {
    assert.ok(part(clock, base).length > 20, `${clock}: часы нарисованы`);
    assert.deepEqual(part(clock, base + 100), part(clock, base + 800), `${clock}: внутри секунды часы не меняются (без анимаций)`);
    assert.notDeepEqual(part(clock, base), part(clock, base + 60000), `${clock}: через минуту цифры другие`);
  }
});

test("Камин: у часов-скинов нет своего фона — сквозь них виден костёр (и без OffscreenCanvas, и с ним, с кэшем на секунду)", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "fire");
  const now = new Date(2026, 10, 27, 14, 34, 56).getTime();
  for (const clock of ["swarm", "nixie", "seg"]) {  // без OffscreenCanvas: скину не дают залить квадрат
    const c = recCtx(); c.save(); skin.draw(c, src.state(now), paramsOf(skin, { clock, cscale: 100 }), TH, 240, 240, {}); c.restore();
    assert.equal(c.rec.filter((x) => /\|0,0,240,240$/.test(x)).length, 0, `${clock}: чёрный квадрат не рисуется`);
  }
  let made = 0;
  globalThis.OffscreenCanvas = class { constructor(w, h) { made++; this.width = w; this.height = h; this._c = ctx(); } getContext() { return this._c; } };
  try {
    for (const clock of ["swarm", "nixie", "seg"]) {
      const mem = {}, c = ctx(), p = paramsOf(skin, { clock, cscale: 60 });
      c.save(); skin.draw(c, src.state(now), p, TH, 240, 240, mem); c.restore();
      assert.equal(c.calls.images.length, 3, `${clock}: ореол и сам рисунок — три drawImage`);
      assert.equal(c.calls.images[0].width, 144, `${clock}: холст по размеру блока`);
      const n = made;
      const c2 = ctx(); c2.save(); skin.draw(c2, src.state(now + 400), p, TH, 240, 240, mem); c2.restore();
      assert.equal(made, n, `${clock}: внутри секунды кадр часов из кэша`);
      const c3 = ctx(); c3.save(); skin.draw(c3, src.state(now + 1500), p, TH, 240, 240, mem); c3.restore();
      assert.equal(made, n + 1, `${clock}: через секунду перерисован`);
    }
  } finally { delete globalThis.OffscreenCanvas; }
});

test("Камин: нагрузка на канал — рамка движения уже 70 % экрана, мерцание только в полосе, «reduced» не режет кадры", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "fire");
  const run = (v, now) => { const c = recCtx(); c.save(); const r = skin.draw(c, src.state(now), paramsOf(skin, { clock: "no", ...v }), TH, 240, 240, {}); c.restore(); return { rec: c.rec, r }; };
  const { r } = run({}, nowT);
  const [rx, , rw, rh] = r.motion.rect;
  assert.ok(rw * rh <= 0.7 * 240 * 240, `рамка ${rw}×${rh} — не больше 70 % экрана, иначе страница шлёт «видео» на весь экран`);
  assert.ok(rx >= 16 && rx + rw <= 224, `рамка по бокам: ${rx}…${rx + rw}`);
  const wall = (rec) => rec.slice(0, rec.findIndex((x) => /,3,3$/.test(x)));  // кирпичи идут до первой клетки пламени
  const a = wall(run({}, nowT).rec), b = wall(run({}, nowT + 4000).rec);
  assert.equal(a.length, b.length);
  let changed = 0;
  a.forEach((x, i) => {
    if (x === b[i]) return;
    changed++;
    const [X, , w] = x.split("|")[1].split(",").map(Number);
    assert.ok(X >= rx && X + w <= rx + rw, `кирпич ${x} мерцает за полосой ${rx}…${rx + rw}`);
  });
  assert.ok(changed > 0, "кирпичи внутри полосы мерцают");
  // reduced: те же кадры в секунду (страница сама решает, сколько можно), но стенка стоит, шума по краю нет
  for (const fps of [10, 15, 30]) assert.equal(run({ fps, $motion: "reduced" }, nowT).r.motion.fps, fps, `reduced: ${fps} кадров/с не режутся пополам`);
  const w1 = wall(run({ $motion: "reduced" }, nowT).rec), w2 = wall(run({ $motion: "reduced" }, nowT + 4000).rec);
  assert.deepEqual(w1, w2, "reduced: свет на кирпичах не мерцает");
  assert.ok(run({ $motion: "reduced" }, nowT).rec.length < run({}, nowT).rec.length, "reduced: заливок меньше");
});

test("Ёлка: свет горит весь цикл — и в рое, и на переходах; весь экран уходит, только когда свет перетекает; «каждый раз другой» — по кругу", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "firtree"), C = 24900, T0 = Math.floor(nowT / C) * C;  // начало цикла: ёлка рассыпается
  const kinds = ["star", "aurora", "dawn", "ice", "shape"];
  assert.deepEqual(skin.params.find((x) => x.key === "light").options.map((o) => o[0]), [...kinds, "mix", "round"]);
  // полные кадры за второй из двух циклов (первый — разгон памяти)
  const fullAt = (v, W, H) => {
    const mem = {}, full = [];
    for (let t = 0; t < 2 * C; t += 50) {
      const c = ctx(); c.save(); const r = skin.draw(c, src.state(T0 + t), paramsOf(skin, v), TH, W, H, mem); c.restore();
      checkRet(r, `firtree ${JSON.stringify(v)} +${t}`, T0 + t, W, H);
      if (t >= C && r.motion.rect[2] * r.motion.rect[3] === W * H) full.push(t - C);
    }
    return full;
  };
  // переходов за цикл: разбор и сборка; у полярного сияния — только новый рисунок, зарево неподвижно
  for (const [light, moves] of [["star", 2], ["ice", 2], ["shape", 2], ["aurora", 1], ["dawn", 0]]) for (const [W, H, n] of [[240, 240, 5], [480, 320, 1]]) {
    const full = fullAt({ light }, W, H);
    assert.equal(full.length, moves * n, `${light} ${W}×${H}: полных кадров ${full}`);
    assert.ok(full.every((t) => t <= 1700 || (t >= 12700 && t <= 16950)), `${light} ${W}×${H}: полные кадры — только на переходах: ${full}`);
  }
  for (const v of [{ light: "round" }, { halo: "no" }, { power: 0 }]) assert.deepEqual(fullAt(v, 240, 240), [], `${JSON.stringify(v)}: полных кадров нет`);
  // фон — заливки до снежного поля: со светом их больше, чем без него, в любой момент цикла
  const back = (v, t, W = 240, H = 240) => { const c = recCtx(); c.save(); skin.draw(c, src.state(T0 + t), paramsOf(skin, v), TH, W, H, {}); c.restore(); return c.rec; };
  for (const light of [...kinds, "mix"]) for (const [W, H] of [[240, 240], [480, 320]]) for (let t = 100; t < C; t += 700) {
    assert.ok(back({ light }, t, W, H).length > back({ halo: "no" }, t, W, H).length, `${light} ${W}×${H} +${t}: света нет`);
  }
  const head = (v, t) => back({ floor: "no", ...v }, t).slice(0, 60).join(";");  // без пола: он рисуется первым и у всех одинаков
  assert.equal(new Set([0, 1, 2, 3, 4].map((i) => head({ light: "mix" }, 20000 + i * C))).size, 5, "пять циклов — пять разных видов света");
  for (const t of [8000, 20000]) assert.equal(head({ light: "mix" }, t), head({ light: "mix" }, t + 1500), "между переходами свет неподвижен");
});

test("Ёлка: пол — свои вид и яркость, неподвижен, не зависит от света; «не выделять» и 0 % — без пола", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "firtree");
  const T = Math.floor(nowT / 24900) * 24900 + 20000;  // ёлка стоит
  for (const [W, H] of [[240, 240], [480, 320], [320, 480]]) for (const light of ["star", "dawn", "round"]) {
    const draw = (v, dt = 0) => { const c = recCtx(); c.save(); skin.draw(c, src.state(T + dt), paramsOf(skin, { light, ...v }), TH, W, H, {}); c.restore(); return c.rec; };
    const none = draw({ floor: "no" }), where = `${light} ${W}×${H}`;
    assert.deepEqual(draw({ fpower: 0 }), none, `${where}: 0 % — как «не выделять»`);
    // пол — это то, что добавилось к кадру без него, одним куском; линии во всю ширину на горизонте нет
    const floorOf = (rec, base) => { let i = 0; while (i < base.length && rec[i] === base[i]) i++; return rec.slice(i, i + rec.length - base.length); };
    for (const floor of ["snow", "flat"]) {
      const f = (v = {}, dt = 0) => floorOf(draw({ floor, ...v }, dt), draw({ floor: "no", ...v }, dt)), a = f();
      assert.ok(a.length > 10, `${where} ${floor}: пол нарисован`);
      assert.ok(!draw({ floor }).some((x) => new RegExp(`\\|0,\\d+,${W},[1-4]$`).test(x)), `${where} ${floor}: линии горизонта нет`);
      assert.deepEqual(f({}, 1500), a, `${where} ${floor}: пол неподвижен`);
    }
  }
});

test("Камин: настройки скинов часов берутся у источника «Часы» и применяются к ним", () => {
  const m = new Map(), s = new sc.Scene({ get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) });
  s.setSource("ambient"); s.setSkin("fire");
  s.setParam("clock", "seg"); s.setParam("cscale", 100); s.setParam("cx", 0); s.setParam("cy", 0);
  const fire = s.skin, texts = (now) => { const c = ctx(); s.draw(c, 240, 240, now); return c.calls.text.map((x) => x.t); };
  let pulled;
  const orig = fire.draw; fire.draw = (c, st, p, ...r) => { pulled = p.$pull; return orig(c, st, p, ...r); };
  try {
    const now = new Date(2026, 10, 27, 14, 34, 56).getTime();
    assert.ok(texts(now).includes("пт"), "по умолчанию у ВЛИ есть строка дней недели");
    assert.deepEqual(Object.keys(pulled), ["swarm", "nixie", "seg"]);
    assert.equal(pulled.seg.date, true); assert.equal(pulled.seg.h24, true);
    // меняем настройки ВЛИ в источнике «Часы»: камин подхватывает
    s.setSource("clock"); s.setSkin("seg"); s.setParam("date", false); s.setParam("h24", false); s.setParam("tint", "theme");
    s.setSource("ambient");
    assert.ok(!texts(now).includes("пт"), "«Число, месяц и день недели» выключено в «Часы» — строки нет и в камине");
    assert.equal(pulled.seg.date, false); assert.equal(pulled.seg.h24, false); assert.equal(pulled.seg.tint, "theme");
    assert.equal(pulled.nixie.date, true, "остальные скины — по умолчанию");
  } finally { fire.draw = orig; }
});

test("Караоке: смена трека — переход на ~1,5 с, потом покой; первый кадр без анимации", () => {
  const src = sc.SOURCES.find((s) => s.id === "media"), skin = src.skins.find((k) => k.id === "karaoke"), mem = {}, p = paramsOf(skin);
  const r0 = skin.draw(ctx(), src.state(nowT, { status: {}, media: track("Первый") }), p, TH, 240, 240, mem);
  assert.ok(!r0.motion, "первый кадр — без анимации (миниатюры)");
  const r1 = skin.draw(ctx(), src.state(nowT + 1000, { status: {}, media: track("Второй трек") }), p, TH, 240, 240, mem);
  assert.ok(r1.motion && r1.motion.until > nowT + 1000 && r1.motion.until <= nowT + 1000 + 2000, JSON.stringify(r1));
  const r2 = skin.draw(ctx(), src.state(nowT + 4000, { status: {}, media: track("Второй трек") }), p, TH, 240, 240, mem);
  assert.ok(!r2.motion && r2.next <= 1000);
  const r3 = skin.draw(ctx(), src.state(nowT + 4000, { status: {}, media: track("Второй трек", { playing: false }) }), { ...p, $motion: "reduced" }, TH, 240, 240, mem);
  assert.ok(!r3.motion && r3.next >= 1000);
});

test("Спектр без уровней — спокойная волна (15 кадров/с), с уровнями — 30; пауза — столбики опадают и кадр встаёт", () => {
  const src = sc.SOURCES.find((s) => s.id === "media"), skin = src.skins.find((k) => k.id === "spectrum"), p = paramsOf(skin);
  assert.equal(skin.draw(ctx(), src.state(nowT, DATA.media[4]), p, TH, 240, 240, {}).motion.fps, 15);
  assert.equal(skin.draw(ctx(), src.state(nowT, DATA.media[8]), p, TH, 240, 240, {}).motion.fps, 30);
  const mem = {};
  skin.draw(ctx(), src.state(nowT, DATA.media[8]), p, TH, 240, 240, mem);
  let r, t = nowT;
  for (let i = 0; i < 100 && (!r || r.motion); i++) { t += 50; r = skin.draw(ctx(), src.state(t, DATA.media[6]), p, TH, 240, 240, mem); }
  assert.ok(!r.motion && r.key, "на паузе всё опало — покой");
});

test("состояния живых источников: нет данных — wait, недоступно — off, старые — stale, мусор не ломает", () => {
  const st = (id, data, now = nowT) => sc.SOURCES.find((s) => s.id === id).state(now, data);
  for (const id of ["sensors"]) {
    const src = sc.SOURCES.find((s) => s.id === id);
    assert.ok(src.live && typeof src.sample === "function", `${id}: live и образец`);
    assert.equal(st(id, undefined).mode, "wait");
    assert.equal(st(id, { status: { available: false, reason: "x" } }).mode, "off");
    assert.equal(src.sample(nowT).mode, "ok");
  }
  assert.equal(st("sensors", { cpu: 5, ram: 5, time: nowT - 60000 }).mode, "stale");
  assert.equal(st("sensors", { cpu: 150, ram: 5, time: nowT }).cpu, 100);
  assert.equal(st("sensors", { cpu: 5, ram: 5, time: nowT }).gpu, null, "необязательного нет — null");
  assert.equal(sc.SOURCES.find((x) => x.id === "ambient").live, undefined, "заставки — без данных");
});

test("Солнце: настоящий рендер — диск не пуст, кадр зависит только от времени; весь экран уходит лишь на шаг неба и падающую звезду", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient"), skin = src.skins.find((k) => k.id === "star"), had = globalThis.OffscreenCanvas;
  globalThis.OffscreenCanvas = class {  // помнит последний putImageData: по нему видно, что нарисовано солнце
    constructor(w, h) { this.width = w; this.height = h; this._c = { ...ctx(), putImageData: (im) => { this.im = im.data.slice(); } }; }
    getContext() { return this._c; }
  };
  try {
    const draw = (v, now, W, H, mem = {}) => {
      const c = ctx(), p = { ...paramsOf(skin, v), $share: 1 };
      c.save(); const r = skin.draw(c, src.state(now), p, TH, W, H, mem); c.restore();
      checkRet(r, `star ${W}x${H} ${JSON.stringify(v)}`, now, W, H);
      return { r, px: c.calls.images.at(-1).im };
    };
    for (const [W, H] of SIZES) for (const v of [{}, { size: 50 }, { size: 250, flares: 300, loops: 8, every: 5 }, { hue: "own", bright: 10 }, { area: "all", planet: "moon", psize: 300 }, { sky: "turn", bright: 200 }, { bgspeed: 0, flares: 0, spots: 200, tilt: 60 }]) {
      const { r, px } = draw(v, nowT, W, H);
      assert.ok(r.motion.steady, "фон вокруг рамки неподвижен");
      let lit = 0;
      for (let i = 0; i < px.length; i += 4) lit += Math.max(px[i], px[i + 1], px[i + 2]) > 40;
      assert.ok(lit > 0.12 * (px.length / 4), `${W}x${H} ${JSON.stringify(v)}: солнца не видно (${lit} px)`);
    }
    assert.deepEqual(draw({}, nowT, 240, 240).px, draw({}, nowT, 240, 240).px, "одно время — один кадр");
    assert.notDeepEqual(draw({}, nowT, 240, 240).px, draw({}, nowT + 1000, 240, 240).px, "солнце движется");
    // сколько подряд уходит весь экран: шаг неба — один кадр, звезда — не дольше 1,5 с; без звезды — только шаги
    for (const [W, H] of [[240, 240], [480, 320]]) for (const meteor of [true, false]) {
      let run = 0, top = 0, full = 0, n = 0;
      for (let now = nowT, mem = {}; now < nowT + 21000; n++) {
        const { motion: m, next } = draw({ meteor, mevery: 10, size: 50 }, now, W, H, mem).r, all = m.rect[2] === W && m.rect[3] === H;
        run = all ? run + next : 0; top = Math.max(top, run); full += all; now += next;
      }
      assert.ok(meteor ? top > 600 && top <= 1500 : top <= 110, `${W}x${H}, звёзды ${meteor}: весь экран ${top} мс подряд`);
      assert.ok(meteor || full / n < 0.2, `${W}x${H}: полных кадров ${full} из ${n}`);
    }
  } finally { if (had) globalThis.OffscreenCanvas = had; else delete globalThis.OffscreenCanvas; }
});

test("Фонари: кадр зависит только от времени, снег по всему экрану — в бюджете платы, «только у фонаря» — в рамке; скорость событий 0 — без моргания", () => {
  const src = sc.SOURCES.find((s) => s.id === "ambient");
  /** Что нарисовано: все координаты и цвета подряд. */
  const draw = (skin, v, now, W, H, mem = {}) => {
    const c = ctx(), rec = [];
    for (const k of ["moveTo", "lineTo", "rect", "fillRect", "arc", "ellipse"]) { const f = c[k]; c[k] = function (...a) { rec.push(`${k} ${a.map((x) => (typeof x === "number" ? x.toFixed(2) : x))} ${this.fillStyle} ${this.strokeStyle}`); return f?.apply(this, a); }; }
    c.save(); const r = skin.draw(c, src.state(now), { ...paramsOf(skin, v), $share: 1 }, TH, W, H, mem); c.restore();
    checkRet(r, `${skin.id} ${W}x${H} ${JSON.stringify(v)}`, now, W, H);
    return { r, rec: rec.join("\n") };
  };
  for (const id of ["lampsnow", "lampyard", "lampfield"]) {
    const skin = src.skins.find((k) => k.id === id);
    for (const key of ["bright", "hue", "color", "speed", "events"]) assert.ok(skin.params.some((d) => d.key === key), `${id}: настройка ${key}`);
    for (const [W, H, fps] of [[240, 240, 10], [480, 320, 5], [320, 480, 5]]) {
      const mem = {};
      for (const dt of [0, 700, 41000]) draw(skin, {}, nowT + dt, W, H, mem);
      const a = draw(skin, {}, nowT + 5000, W, H, mem), b = draw(skin, {}, nowT + 5000, W, H);
      assert.equal(a.rec, b.rec, `${id} ${W}x${H}: одно время — один кадр, память не влияет`);
      assert.notEqual(a.rec, draw(skin, {}, nowT + 5200, W, H).rec, `${id} ${W}x${H}: снег идёт`);
      assert.deepEqual([a.r.motion.rect, a.r.motion.fps], [[0, 0, W, H], fps], `${id} ${W}x${H}: весь экран и частота «авто»`);
      const part = draw(skin, { area: "lamp", events: 0 }, nowT, W, H).r.motion;
      assert.ok(part.steady && part.rect[2] * part.rect[3] <= 0.7 * W * H && part.fps >= fps, `${id} ${W}x${H}: у фонаря — рамка ${part.rect}, ${part.fps} кадров/с`);
    }
  }
});

test("Scene: новые источники выбираются, скин по умолчанию — первый; исчезнувших источников нет", () => {
  const m = new Map(), s = new sc.Scene({ get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) });
  for (const [id, ids] of Object.entries(NEW)) {
    s.setSource(id);
    assert.equal(s.sourceId, id);
    if (id !== "media" && id !== "notify") assert.equal(s.skinId, ids[0]);
  }
  for (const id of ["weather", "calendar", "status"]) assert.ok(!sc.SOURCES.some((x) => x.id === id), id);
});

test("isImportant: уведомление от скрипта с important — важное без слов", () => {
  assert.ok(sc.isImportant({ app: "x", title: "привет", important: true }, []));
  assert.ok(!sc.isImportant({ app: "x", title: "привет", important: "да" }, []));
});

// ---------- Popups: пружина появления, уход, кадры ~30/с, «×N» ----------
const R = (o = {}) => ({ secs: 8, order: "replace", group: true, imp: "boost", words: "срочно", quiet: "", privacy: "all", anim: true, progress: true, ...o });
const N = (app, title, body = "") => ({ appId: app, app, title, body, time: nowT });
function popView(o = {}) {
  const p = new sc.Popups();
  p.push(N("a", "Анна", "Перезвони, как освободишься"), R(), nowT);
  return { ...p.view(nowT + 2000, R()), ...o };
}

test("Popups: появление 350–500 мс на пружине, уход 250–320 мс, k — 0..1", () => {
  assert.ok(sc.POP_IN >= 350 && sc.POP_IN <= 500 && sc.POP_OUT >= 250 && sc.POP_OUT <= 320);
  const p = new sc.Popups();
  p.push(N("a", "раз"), R(), nowT);
  const ks = [], ss = [];
  for (let t = 0; t <= sc.POP_IN + 40; t += 5) { const v = p.view(nowT + t, R()); ks.push(v.k); ss.push(v.s); }
  assert.equal(ks[0], 0);
  assert.ok(ks.every((k, i) => k >= 0 && k <= 1 && (!i || k >= ks[i - 1])), "k монотонно растёт в 0..1");
  assert.ok(ks.slice(0, -9).every((k) => k < 1), "до POP_IN — ещё переход");
  assert.equal(p.view(nowT + sc.POP_IN, R()).k, 1);
  assert.ok(Math.max(...ss) > 1.03 && Math.max(...ss) < 1.15, `перелёт пружины ${Math.max(...ss)}`);
  assert.equal(sc.popSpring(sc.POP_IN), 1);
  assert.equal(p.view(nowT + 2000, R()).phase, "read");
  // уход: последние POP_OUT мс k убывает до 0, потом ничего
  const end = nowT + 8000, out = [];
  for (let t = end - sc.POP_OUT + 1; t < end; t += 20) out.push(p.view(t, R()));
  assert.ok(out.every((v) => v.phase === "out" && v.k <= 1) && out.every((v, i) => !i || v.k <= out[i - 1].k));
  assert.ok(out.at(-1).k < 0.25, `к концу ухода почти за краем: ${out.at(-1).k}`);
  assert.equal(p.view(end, R()), null);
  // без анимации — всегда на месте
  const q = new sc.Popups(); q.push(N("a", "раз"), R({ anim: false }), nowT);
  assert.deepEqual([0, 100, 7900].map((t) => q.view(nowT + t, R({ anim: false })).k), [1, 1, 1]);
});

test("Popups.next: ~30 кадров/с только пока движется; при чтении — шаг полоски; важное — вдвое дольше", () => {
  const p = new sc.Popups();
  p.push(N("a", "раз"), R(), nowT);
  assert.equal(p.next(nowT, R()), sc.POP_FRAME);
  assert.equal(p.next(nowT + 200, R()), sc.POP_FRAME);
  assert.deepEqual(p.motion(nowT + 200, R()), { until: nowT + sc.POP_IN, fps: 30, kind: "transition" });
  const rest = p.next(nowT + 1000, R());
  assert.equal(rest, 34 - (1000 % 34), "полоска: шаг 8000/240 ≈ 34 мс");
  assert.equal(p.motion(nowT + 1000, R()), null);
  assert.equal(p.next(nowT + 1000, R({ progress: false })), 8000 - sc.POP_OUT - 1000, "без полоски — до начала ухода");
  assert.equal(p.next(nowT + 7900, R()), sc.POP_FRAME, "уход — кадры");
  assert.equal(p.motion(nowT + 7900, R()).until, nowT + 8000);
  assert.equal(p.next(nowT + 1000, R({ anim: false, progress: false })), 7000);
  const h = new sc.Popups();
  h.push(N("cal", "Срочно: созвон"), R(), nowT);
  const v = h.view(nowT + 1000, R());
  assert.ok(v.hot && v.dur === 16000, `важное вдвое дольше: ${v.dur}`);
});

test("Popups: «×N» — новое в группе, прежние в older, снова движение", () => {
  const p = new sc.Popups();
  p.push(N("a", "раз", "1"), R(), nowT);
  p.push(N("a", "два", "2"), R(), nowT + 3000);
  p.push(N("a", "три", "3"), R(), nowT + 4000);
  const v = p.view(nowT + 4100, R());
  assert.deepEqual([v.count, v.n.title, v.older.map((x) => x.title), v.since, v.phase], [3, "три", ["два", "раз"], 100, "read"]);
  assert.equal(p.next(nowT + 4100, R()), sc.POP_FRAME, "стопка «Группы» падает — кадры");
  assert.equal(p.motion(nowT + 4100 + sc.POP_IN, R()), null);
});

test("скины «Динамических уведомлений»: появление, чтение, уход — внутри экрана, ответ с областями", () => {
  const p = new sc.Popups(), r = R();
  p.push({ ...N("a", "Анна", LONG), app: LONG }, r, nowT);
  p.push(N("a", "Срочно", "второе"), r, nowT + 500);
  for (const skin of sc.POPUP_SKINS) {
    for (const [W, H] of [[240, 240], [480, 320], [320, 480], [240, 160], [320, 213]]) for (const t of [0, 16, 120, 300, 500, 700, 4000, 7900, 8400]) {
      const v = p.view(nowT + t, r);
      if (!v) continue;
      const c = ctx(), where = `popup/${skin.id} ${W}x${H} +${t} ${v.phase}`;
      c.save(); const ret = skin.draw(c, v, paramsOf(skin), TH, W, H); c.restore();
      checkRet(ret, where, nowT + t, W, H, true);
      if (v.phase === "read" && v.since >= sc.POP_IN) checkText(c, where, W, H);  // падение в «Группу» — сверху из-за края
    }
    // как в превью: вид без новых полей (k, left) — рисуется
    skin.draw(ctx(), { n: { app: "A", title: "T", body: "", time: nowT }, count: 1, more: 0, hot: false, k: 1, left: 0.5, progress: true, now: nowT }, paramsOf(skin), TH, 240, 240);
  }
});

// ---------- переходы ----------
/** Холст-заглушка W×H: getContext — с пикселями, или без него (переход обязан обойтись). */
const canvas = (W, H, pixels = true) => (pixels ? { width: W, height: H, getContext: () => ctx() } : { width: W, height: H });

test("TRANSITIONS: каждый рисуется при k 0..1, на краях — ровно from и to", () => {
  assert.ok(Array.isArray(sc.TRANSITIONS) && sc.TRANSITIONS.length === 5);
  assert.deepEqual(sc.TRANSITIONS.map((t) => t.id), ["tiles", "blinds", "bayer", "cube", "dust"]);
  for (const tr of sc.TRANSITIONS) {
    assert.ok(tr.name && tr.dur >= 300 && tr.dur <= 2000 && tr.fps > 0 && tr.fps <= 60, tr.id);
    for (const [W, H] of [[240, 240], [480, 320]]) for (const px of [true, false]) {
      const from = canvas(W, H, px), to = canvas(W, H, px);
      for (const k of [0, 0.01, 0.25, 0.5, 0.75, 0.99, 1]) {
        const c = ctx();
        tr.draw(c, from, to, k, W, H);
        if (k === 0) assert.deepEqual(c.calls.images, [from], `${tr.id}: k = 0 — старая сцена`);
        if (k === 1) assert.deepEqual(c.calls.images, [to], `${tr.id}: k = 1 — новая сцена`);
      }
    }
  }
});

test("плиточная волна: за кадр меняется только фронт, плитки — по сетке 16×16", () => {
  const tr = sc.TRANSITIONS.find((t) => t.id === "tiles"), c = ctx(), rects = [];
  c.drawImage = (img, ...a) => { if (a.length === 8) rects.push(a.slice(4)); };
  tr.draw(c, canvas(240, 240), canvas(240, 240), 0.4, 240, 240);
  assert.ok(rects.length > 0 && rects.length < 225);
  for (const [x, y, w, h] of rects) assert.ok(Math.floor(x / 16) === Math.floor((x + w - 1) / 16) && Math.floor(y / 16) === Math.floor((y + h - 1) / 16), "внутри одной плитки");
});
