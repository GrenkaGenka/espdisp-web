// JPEG-кодирование в Worker: на основном потоке convertToBlob ждёт «простоя» страницы,
// а у фоновой вкладки (пока пользователь смотрит захватываемую) простой и таймеры — раз в секунду.
// Вход: {id, w, h, q, pixels: ArrayBuffer RGBA}; выход: {id, jpeg: ArrayBuffer, ms}.
// {id, sleep: мс} — таймер сцен: ответ {id} через sleep мс. В Worker таймеры не урезаются, как у фоновой вкладки
// (раз в секунду, а через ~5 минут скрытия — раз в минуту): часы с секундами иначе вставали бы.

let canvas = null, ctx = null;

self.onmessage = async ({ data: { id, w, h, q, pixels, sleep } }) => {
  if (sleep !== undefined) { setTimeout(() => self.postMessage({ id }), sleep); return; }
  const t0 = performance.now();
  if (!canvas || canvas.width !== w || canvas.height !== h) {
    canvas = new OffscreenCanvas(w, h);
    ctx = canvas.getContext("2d", { willReadFrequently: true });
  }
  ctx.putImageData(new ImageData(new Uint8ClampedArray(pixels), w, h), 0, 0);
  const blob = await canvas.convertToBlob({ type: "image/jpeg", quality: q / 100 });
  const jpeg = await blob.arrayBuffer();
  self.postMessage({ id, jpeg, ms: performance.now() - t0 }, [jpeg]);
};
