// QOI-565: потоковый декодер (описание — qoi565.h и docs/protocol.md, «QOI-565»)
#include "qoi565.h"

#include <string.h>

void qoi565_begin(qoi565_dec *d, const uint8_t *src, uint32_t len, uint32_t npx) {
  d->src = src;
  d->end = src + len;
  d->left = npx;
  d->prev = 0;  // начальный «прошлый пиксель» — чёрный, индекс — нули
  d->run = 0;
  d->lit = 0;
  d->err = QOI565_OK;
  memset(d->index, 0, sizeof d->index);
}

#define PUT(o, v) ((o)[0] = (uint8_t)((v) >> 8), (o)[1] = (uint8_t)(v), (o) += 2)

int32_t qoi565_read(qoi565_dec *d, uint8_t *out, uint32_t n) {
  if (d->err) return d->err;
  if (n > d->left) return d->err = QOI565_E_ARG;
  // Горячий цикл — на локальных переменных, в d — только при выходе
  const uint8_t *p = d->src, *const end = d->end;
  uint16_t *const index = d->index;
  uint32_t prev = d->prev, run = d->run, lit = d->lit, todo = n;
  int err = QOI565_OK;

  while (todo) {
    if (run) {  // серия (в том числе начатая в прошлой порции)
      uint32_t k = run < todo ? run : todo;
      run -= k;
      todo -= k;
      while (k--) PUT(out, prev);
      continue;
    }
    if (lit) {  // литералы группы; наличие всех байт группы проверено при разборе тега
      prev = (uint32_t)p[0] << 8 | p[1];
      p += 2;
      index[QOI565_HASH(prev)] = (uint16_t)prev;
      PUT(out, prev);
      lit--;
      todo--;
      continue;
    }
    if (p >= end) { err = QOI565_E_TRUNC; break; }
    const uint32_t b = *p++;
    if (b < 0x40) {  // INDEX
      prev = index[b];
    } else if (b < 0x80) {  // DIFF: по модулю 32/64/32
      uint32_t r = ((prev >> 11) + ((b >> 4) & 3) - 2) & 31;
      uint32_t g = (((prev >> 5) & 63) + ((b >> 2) & 3) - 2) & 63;
      uint32_t bl = ((prev & 31) + (b & 3) - 2) & 31;
      prev = r << 11 | g << 5 | bl;
      index[QOI565_HASH(prev)] = (uint16_t)prev;
    } else if (b < 0xC0) {  // LUMA: ⌊dg/2⌋ = (G >> 1) − 16 — без сдвига отрицательного числа.
      // Беззнаковое переполнение идёт по модулю 2^32 и потому верно по модулю 32/64
      if (p >= end) { err = QOI565_E_TRUNC; break; }
      const uint32_t b2 = *p++, G = b & 63, half = (G >> 1) - 16;
      uint32_t r = ((prev >> 11) + half + (b2 >> 4) - 8) & 31;
      uint32_t g = (((prev >> 5) & 63) + G - 32) & 63;
      uint32_t bl = ((prev & 31) + half + (b2 & 15) - 8) & 31;
      prev = r << 11 | g << 5 | bl;
      index[QOI565_HASH(prev)] = (uint16_t)prev;
    } else {
      // RUN / RUNL / LIT: проверить, что всё влезает в остаток кадра (d->left − выданное в этой порции)
      const uint32_t rem = d->left - (n - todo);
      uint32_t cnt;
      if (b < 0xE0) {
        cnt = (b & 31) + 1;
      } else if (b < 0xF0) {
        if (p >= end) { err = QOI565_E_TRUNC; break; }
        cnt = 33 + ((b & 15) << 8 | *p++);
      } else {
        cnt = (b & 15) + 1;
        if (cnt > rem) { err = QOI565_E_OVERRUN; break; }
        if ((uint32_t)(end - p) < 2 * cnt) { err = QOI565_E_TRUNC; break; }
        lit = cnt;
        continue;
      }
      if (cnt > rem) { err = QOI565_E_OVERRUN; break; }
      run = cnt;
      continue;
    }
    PUT(out, prev);
    todo--;
  }

  if (err) return d->err = (int8_t)err;
  d->src = p;
  d->prev = (uint16_t)prev;
  d->run = (uint16_t)run;
  d->lit = (uint8_t)lit;
  d->left -= n;
  return (int32_t)n;
}

int qoi565_end(const qoi565_dec *d) {
  if (d->err) return d->err;
  if (d->left) return QOI565_E_ARG;  // кадр дочитан не до конца
  if (d->src != d->end) return QOI565_E_TRAILING;
  return QOI565_OK;
}

int qoi565_decode(const uint8_t *src, uint32_t len, uint16_t w, uint16_t h, uint8_t *strip, uint16_t strip_rows,
                  qoi565_rows_fn fn, void *user) {
  if (!strip_rows || (!strip && w && h)) return QOI565_E_ARG;
  qoi565_dec d;
  qoi565_begin(&d, src, len, (uint32_t)w * h);
  for (uint32_t y = 0; y < h; y += strip_rows) {
    const uint16_t rows = (uint16_t)(h - y < strip_rows ? h - y : strip_rows);
    const int32_t r = qoi565_read(&d, strip, (uint32_t)rows * w);
    if (r < 0) return r;
    if (fn && fn(user, (uint16_t)y, rows, strip)) return QOI565_E_ARG;
  }
  return qoi565_end(&d);
}
