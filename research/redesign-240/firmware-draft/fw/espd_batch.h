// ============================================================
// Пакетный FRAME (enc = ESPD_ENC_BATCH): разбор и проверка до рисования.
// payload = EspdBatchHdr | EspdBatchRect[count] | данные областей подряд (reference/proto.h, docs/protocol.md).
//
// Порядок на плате:
//   1. espd_batch_check — весь пакет: счётчик, кодировки из CAPS.enc_mask, геометрия, сумма длин. Ошибка —
//      ACK DECODE_ERROR, на экран ничего не попало.
//   2. espd_batch_next по очереди — каждую область тем же кодом, что одиночный FRAME (renderFrame прошивки).
//   3. Один ACK: OK, если все области выведены; DECODE_ERROR, если хоть одна не декодировалась (остальные
//      всё равно выводятся — страница перешлёт весь пакет). decode_us — сумма.
// Вытеснение (DROPPED) — пакетом целиком, как одиночный FRAME.
// ============================================================
#pragma once

#include <stdint.h>

#include "proto.h"

struct EspdBatchIter {
  const uint8_t *p;   // payload
  uint32_t len;
  uint8_t count, i;
  uint32_t data_off;  // смещение данных следующей области
};

// 0 — пакет годен; иначе — номер проверки, которая не прошла (для журнала), ACK DECODE_ERROR.
// scr_w/scr_h — экран с учётом поворота (CAPS.width/height)
int espd_batch_check(const uint8_t *p, uint32_t len, uint8_t enc_mask, uint16_t scr_w, uint16_t scr_h);

void espd_batch_begin(EspdBatchIter *it, const uint8_t *p, uint32_t len);

// Следующая область: true, *r — копия подзаголовка (через memcpy: таблица не выровнена), *data — её данные
bool espd_batch_next(EspdBatchIter *it, EspdBatchRect *r, const uint8_t **data);

// Вывод одной области — тот же путь, что одиночный FRAME: true — выведена
typedef bool (*espd_rect_fn)(void *user, const EspdBatchRect *r, const uint8_t *data);

// Пример целиком (шаги 1–3): статус для ACK
uint8_t espd_batch_frame(const uint8_t *p, uint32_t len, uint8_t enc_mask, uint16_t scr_w, uint16_t scr_h,
                         espd_rect_fn draw, void *user);
