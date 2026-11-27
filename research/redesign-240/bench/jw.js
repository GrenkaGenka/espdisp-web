let cv = null, cx = null;
self.onmessage = async ({ data: { id, w, h, q, px } }) => {
  if (!cv || cv.width !== w || cv.height !== h) { cv = new OffscreenCanvas(w, h); cx = cv.getContext("2d"); }
  cx.putImageData(new ImageData(new Uint8ClampedArray(px), w, h), 0, 0);
  const b = await cv.convertToBlob({ type: "image/jpeg", quality: q / 100 });
  self.postMessage({ id, size: b.size });
};
