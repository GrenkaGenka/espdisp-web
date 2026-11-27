// JPEG-кодирование в Worker: на основном потоке convertToBlob ждёт «простоя» страницы,
// а у фоновой вкладки (пока пользователь смотрит захватываемую) простой и таймеры — раз в секунду.
// Вход: {id, w, h, q, pixels: ArrayBuffer RGBA, maxBytes?, qMin?}; выход: {id, jpeg: ArrayBuffer, ms, q, tries}.
// maxBytes — подобрать q под размер на том же кадре: JPEG больше maxBytes перекодируется с меньшим q (прогноз по
// наклону ln(размер) от q, уточняется по двум последним попыткам), не ниже qMin и не больше FIT_TRIES кодирований.
// Кадр не выбрасывается и q не «качается» между кадрами. Не влез и при qMin — ответ с jpeg больше maxBytes,
// решает вызывающий. Одно кодирование 240×240 — 0,5–1 мс.
// {id, sleep: мс} — таймер: ответ {id} через sleep мс. В Worker таймеры не урезаются, как у фоновой вкладки
// (раз в секунду, а через ~5 минут скрытия — раз в минуту): так спят сцены и цикл захвата.

let canvas = null, ctx = null;
let queue = Promise.resolve();  // кодирования по очереди: canvas один на все
const FIT_TRIES = 5, FIT_K = 0.025, FIT_MARGIN = 0.97;

const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

async function encode({ id, w, h, q, pixels, maxBytes = 0, qMin = 30 }) {
  const t0 = performance.now();
  if (!canvas || canvas.width !== w || canvas.height !== h) {
    canvas = new OffscreenCanvas(w, h);
    ctx = canvas.getContext("2d", { willReadFrequently: true });
  }
  ctx.putImageData(new ImageData(new Uint8ClampedArray(pixels), w, h), 0, 0);
  const enc = (qq) => canvas.convertToBlob({ type: "image/jpeg", quality: qq / 100 });
  let blob = await enc(q), tries = 1, k = FIT_K;
  while (maxBytes > 0 && blob.size > maxBytes && q > qMin && tries < FIT_TRIES) {
    const qn = clamp(Math.floor(q - Math.log(blob.size / (maxBytes * FIT_MARGIN)) / k), qMin, q - 1);
    const b = await enc(qn);
    tries++;
    if (b.size < blob.size) k = clamp(Math.log(blob.size / b.size) / (q - qn), 0.008, 0.06);  // наклон этого кадра
    blob = b; q = qn;
  }
  const jpeg = await blob.arrayBuffer();
  self.postMessage({ id, jpeg, ms: performance.now() - t0, q, tries }, [jpeg]);
}

self.onmessage = ({ data }) => {
  if (data.sleep !== undefined) { setTimeout(() => self.postMessage({ id: data.id }), data.sleep); return; }
  queue = queue.then(() => encode(data)).catch((e) => self.postMessage({ id: data.id, error: String(e) }));
};
