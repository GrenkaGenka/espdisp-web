// Пакетный FRAME — разбор (описание в espd_batch.h)
#include "espd_batch.h"

#include <string.h>

static uint32_t scaled(uint16_t n, uint8_t flags) { return (uint32_t)n << (flags & ESPD_FRAME_SCALE_MASK); }

int espd_batch_check(const uint8_t *p, uint32_t len, uint8_t enc_mask, uint16_t scr_w, uint16_t scr_h) {
  if (len < sizeof(EspdBatchHdr)) return 1;
  EspdBatchHdr bh;
  memcpy(&bh, p, sizeof bh);
  if (bh.count == 0 || bh.count > ESPD_BATCH_MAX_RECTS) return 2;
  const uint32_t table = sizeof(EspdBatchHdr) + (uint32_t)bh.count * sizeof(EspdBatchRect);
  if (len < table) return 3;
  uint32_t sum = 0;
  for (uint8_t i = 0; i < bh.count; i++) {
    EspdBatchRect r;
    memcpy(&r, p + sizeof(EspdBatchHdr) + i * sizeof(EspdBatchRect), sizeof r);
    if (r.enc == ESPD_ENC_BATCH || r.enc > 7 || !(enc_mask & (1u << r.enc))) return 4;  // не объявлена / вложенный
    if ((r.flags & ESPD_FRAME_SCALE_MASK) > ESPD_FRAME_SCALE_MAX || (r.flags & ~ESPD_FRAME_SCALE_MASK)) return 5;
    if (!r.w || !r.h || r.x + scaled(r.w, r.flags) > scr_w || r.y + scaled(r.h, r.flags) > scr_h) return 6;
    if (r.enc == ESPD_ENC_RAW565 && r.len != (uint32_t)r.w * r.h * 2) return 7;
    if (r.len > len - table - sum) return 8;  // без переполнения суммы
    sum += r.len;
  }
  return table + sum == len ? 0 : 9;
}

void espd_batch_begin(EspdBatchIter *it, const uint8_t *p, uint32_t len) {
  it->p = p;
  it->len = len;
  it->count = len ? p[0] : 0;
  it->i = 0;
  it->data_off = sizeof(EspdBatchHdr) + (uint32_t)it->count * sizeof(EspdBatchRect);
}

bool espd_batch_next(EspdBatchIter *it, EspdBatchRect *r, const uint8_t **data) {
  if (it->i >= it->count) return false;
  memcpy(r, it->p + sizeof(EspdBatchHdr) + it->i * sizeof(EspdBatchRect), sizeof *r);
  *data = it->p + it->data_off;
  it->data_off += r->len;
  it->i++;
  return true;
}

uint8_t espd_batch_frame(const uint8_t *p, uint32_t len, uint8_t enc_mask, uint16_t scr_w, uint16_t scr_h,
                         espd_rect_fn draw, void *user) {
  if (espd_batch_check(p, len, enc_mask, scr_w, scr_h)) return ESPD_ACK_DECODE_ERROR;
  EspdBatchIter it;
  EspdBatchRect r;
  const uint8_t *data;
  bool ok = true;
  espd_batch_begin(&it, p, len);
  while (espd_batch_next(&it, &r, &data)) ok = draw(user, &r, data) && ok;  // остальные области — всё равно
  return ok ? ESPD_ACK_OK : ESPD_ACK_DECODE_ERROR;
}
