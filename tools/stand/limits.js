// Модели плат и пороги приёмки сцены — одни для стенда (stand.js), проверки (check.mjs) и DESIGN.md.
// Время платы: fixedMs + пиксели · usPx мкс, канал: байты / bytesPerMs. Числа — те же оценки, что в CostModel
// (web/scenes.js); на плате не замерены. Есть замер («Подключение → Замер канала» в пульте) — поправить здесь.
export const BOARDS = [
  { id: "st7789-240", name: "ST7789 240×240 · IPS 1,3\"", W: 240, H: 240, mm: [23.4, 23.4], b555: false, s444: false, q: 60,
    tn: false, fixedMs: 1.5, usPx: { 0: 0.4, 1: 0.85 }, bytesPerMs: 600, maxPayload: 24 * 1024, window: 2 },
  { id: "ili9486-480", name: "ILI9486 480×320 · TN 3,5\"", W: 480, H: 320, mm: [73.4, 49.0], b555: true, s444: true, q: 85,
    tn: true, fixedMs: 1.5, usPx: { 0: 0.4, 1: 0.85 }, bytesPerMs: 600, maxPayload: 24 * 1024, window: 2 },
];

export const LIMITS = {
  load: 0.7,          // занятость платы и канала, среднее за худшие 2 секунды подряд
  fps: 0.9,           // доля обещанных кадров/с
  transitionMs: 1500, // движение на весь экран («видео») — только переход и не дольше
  clockIdle: 0.08,    // часы в покое: доля экрана в движении, среднее по времени
  clockLoop: 0.25,    // … и предел, если движение — смысл сцены (волны, луч)
  leak: 0.2,          // доля кадров движения, где менялось что-то вне motion.rect
  minText: 18,        // кегль на 240 px короткой стороны; на 480×320 — в 4/3 раза больше
};

// Источники, для которых стенд принимает черновики
export const DRAFT_SOURCES = ["clock", "ambient"];

/** Строка, которую стенд и проверка дописывают к web/scenes.js: черновик видит помощники модуля (lvEnter, reply,
 *  tones, label …), как будто он уже вставлен в файл. Номера строк в ошибках — строки черновика. */
export const HOOK = "\nexport const __draft = (__code) => eval(__code);\n";
export const wrapDraft = (code, name) => `(() => { "use strict"; ${code}\n;return DRAFT; })()\n//# sourceURL=${name}`;

/** Сколько пикселей можно двигать при fps, чтобы плата была занята не больше load (рамка уходит одним JPEG). */
export const motionBudget = (b, fps, load = LIMITS.load) =>
  Math.min(b.W * b.H, Math.max(0, Math.floor(((load * 1000) / fps - b.fixedMs) * 1000 / b.usPx[1])));
