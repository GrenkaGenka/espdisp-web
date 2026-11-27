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
  weather: ["sky", "hours"],
  calendar: ["next", "day"],
  status: ["onair", "muted", "dnd", "pomodoro", "fill"],
  ambient: ["lava", "warp", "breathe", "fire", "pet"],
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
  weather: [undefined, { status: { available: false, reason: "нет сети" } }, { temp: "x" }, { temp: 5, code: "мусор", hours: "x" },
    ...["clear", "partly", "cloudy", "fog", "rain", "snow", "storm"].flatMap((code) => [true, false].map((isDay) => ({
      temp: -4, feels: -9, code, wind: 5, humidity: 82, hi: -2, lo: -8, hours: [-4, -4, -5, -5, -6, -6, -7, -7, -6, -5, -3, -2], isDay, sunrise: nowT - 3e7, sunset: nowT + 1e7, place: "Москва", time: nowT }))),
    { temp: -42.4, feels: -55, code: "snow", wind: 31, humidity: 100, hi: -40, lo: -48, hours: [1], place: LONG, time: nowT },
    { temp: 45, code: "clear", hours: Array.from({ length: 24 }, (_, i) => 30 + i), time: nowT - 5 * 3600000 }],
  calendar: [undefined, { status: { available: false } }, { events: "x" }, { events: [] },
    { events: [{ start: nowT - 7200000, end: nowT - 3600000, title: "Прошло" }] },
    { events: [{ start: nowT + 180000, end: nowT + 2e6, title: "Через 3 минуты", where: "Переговорная 2" }, { start: nowT + 4e6, end: nowT + 5e6, title: LONG }] },
    { events: [{ start: nowT - 600000, end: nowT + 1200000, title: "Идёт" }, { start: nowT - 1e8, end: nowT + 1e8, title: "Отпуск", allDay: true }] },
    { events: [{ start: nowT + 5 * 3600000, title: "Без конца" }, { title: "Без начала" }, null, { start: "x" }] },
    { events: [{ start: nowT - 1e5, end: nowT + 1e8, title: "Весь день", allDay: true }] }],
  status: [undefined, { status: { available: false } }, {}, "мусор", { onair: true }, { mic: "on" }, { mic: "muted", onair: true, since: nowT - 4e6 }, { mic: "off" },
    { dnd: true }, { dnd: false, mic: "x" },
    { timer: { start: nowT - 60000, dur: 25 * 60000, kind: "pomodoro", label: "отчёт" } },
    { timer: { start: nowT - 30 * 60000, dur: 25 * 60000, kind: "pomodoro" } },
    { timer: { start: nowT - 1000, dur: 600000, kind: "timer", label: LONG } },
    { timer: { start: "x", dur: -5 } }],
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

test("в покое кадр стоит: нет движения — key, и следующий кадр не раньше границы", () => {
  const src = sc.SOURCES.find((s) => s.id === "weather"), skin = src.skins.find((k) => k.id === "hours"), mem = {};
  const r = skin.draw(ctx(), src.state(nowT, DATA.weather[5]), paramsOf(skin), TH, 240, 240, mem);
  assert.ok(!r.motion && r.key === true && r.next > 1000, JSON.stringify(r));
  // новый прогноз — прорисовка линией: движение в области графика, затем снова покой
  const d2 = { ...DATA.weather[5], hours: DATA.weather[5].hours.map((x) => x + 3) };
  const r2 = skin.draw(ctx(), src.state(nowT + 100, d2), paramsOf(skin), TH, 240, 240, mem);
  assert.ok(r2.motion && r2.motion.until === nowT + 1500 && r2.key === false, JSON.stringify(r2));
  assert.ok(r2.motion.rect[3] < 120, "движется только график");
  const r3 = skin.draw(ctx(), src.state(nowT + 1600, d2), paramsOf(skin), TH, 240, 240, mem);
  assert.ok(!r3.motion && r3.key);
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

test("Помодоро без таймера идёт своим циклом от выбора скина; смена фазы — переворот", () => {
  const src = sc.SOURCES.find((s) => s.id === "status"), skin = src.skins.find((k) => k.id === "pomodoro"), p = paramsOf(skin), mem = {};
  const texts = (c) => c.calls.text.map((x) => x.t);
  let c = ctx(); skin.draw(c, src.state(nowT, undefined), p, TH, 240, 240, mem);
  assert.ok(texts(c).includes("25:00") && texts(c).includes("фокус"), texts(c).join("|"));
  c = ctx(); skin.draw(c, src.state(nowT + 60000, undefined), p, TH, 240, 240, mem);
  assert.ok(texts(c).includes("24:00"));
  const flip = skin.draw(ctx(), src.state(nowT + 25 * 60000 + 100, undefined), p, TH, 240, 240, mem);
  assert.ok(flip.motion && flip.motion.rect[3] > 150, "переворот — движение");
  c = ctx(); skin.draw(c, src.state(nowT + 26 * 60000, undefined), p, TH, 240, 240, mem);
  assert.ok(texts(c).includes("перерыв") && texts(c).includes("04:00"), texts(c).join("|"));
  // таймер с ПК
  c = ctx(); skin.draw(c, src.state(nowT, { timer: { start: nowT - 90000, dur: 600000, label: "отчёт", kind: "pomodoro" } }), p, TH, 240, 240, {});
  assert.ok(texts(c).includes("08:30") && texts(c).includes("отчёт"), texts(c).join("|"));
});

test("состояния живых источников: нет данных — wait, недоступно — off, старые — stale, мусор не ломает", () => {
  const st = (id, data, now = nowT) => sc.SOURCES.find((s) => s.id === id).state(now, data);
  for (const id of ["sensors", "weather", "calendar", "status"]) {
    const src = sc.SOURCES.find((s) => s.id === id);
    assert.ok(src.live && typeof src.sample === "function", `${id}: live и образец`);
    assert.equal(st(id, undefined).mode, "wait");
    assert.equal(st(id, { status: { available: false, reason: "x" } }).mode, "off");
    assert.equal(src.sample(nowT).mode, "ok");
  }
  assert.equal(st("sensors", { cpu: 5, ram: 5, time: nowT - 60000 }).mode, "stale");
  assert.equal(st("sensors", { cpu: 150, ram: 5, time: nowT }).cpu, 100);
  assert.equal(st("sensors", { cpu: 5, ram: 5, time: nowT }).gpu, null, "необязательного нет — null");
  assert.equal(st("weather", { temp: 1, code: "град" }).code, "cloudy");
  assert.equal(st("weather", { temp: 1, code: "snow", time: nowT - 4 * 3600000 }).mode, "stale");
  assert.equal(st("weather", { temp: 1, sunrise: nowT - 1000, sunset: nowT + 1000 }).isDay, true);
  const ev = st("calendar", { events: [{ start: nowT + 2, title: "б" }, { start: nowT + 1, end: nowT, title: "а" }, { title: "x" }] }).events;
  assert.deepEqual(ev.map((e) => [e.title, e.end - e.start]), [["а", 3600000], ["б", 3600000]], "без конца — час, по порядку");
  assert.equal(st("calendar", { events: [{ start: nowT, title: "о", allDay: true }] }).events[0].end, nowT + 86400000);
  const s = st("status", { mic: "loud", timer: { start: nowT, dur: 0 } });
  assert.deepEqual([s.mic, s.timer, s.onair, s.dnd], [null, null, false, false]);
  assert.equal(sc.SOURCES.find((x) => x.id === "ambient").live, undefined, "заставки — без данных");
});

test("Scene: новые источники выбираются, скин по умолчанию — первый; у погоды есть coords", () => {
  const m = new Map(), s = new sc.Scene({ get: (k) => m.get(k) || "", set: (k, v) => m.set(k, v) });
  for (const [id, ids] of Object.entries(NEW)) {
    s.setSource(id);
    assert.equal(s.sourceId, id);
    if (id !== "media" && id !== "notify") assert.equal(s.skinId, ids[0]);
  }
  for (const skin of sc.SOURCES.find((x) => x.id === "weather").skins) assert.ok(skin.params.some((d) => d.key === "coords" && d.type === "text"), skin.id);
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
