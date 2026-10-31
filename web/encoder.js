// JPEG-кодирование в Worker: на основном потоке convertToBlob ждёт «простоя» страницы,
// а у фоновой вкладки (пока пользователь смотрит захватываемую) простой и таймеры — раз в секунду.
// Вход: {id, w, h, q, pixels: ArrayBuffer RGBA}; выход: {id, jpeg: ArrayBuffer, ms}.

let canvas = null, ctx = null;

self.onmessage = async ({ data: { id, w, h, q, pixels } }) => {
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
