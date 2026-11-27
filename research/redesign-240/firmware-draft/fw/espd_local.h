// ============================================================
// Дежурный экран LOCAL: набросок рендера без буфера кадра. Экран 240×240 рисуется полосами 240×40
// (19 200 Б, две полосы — 38 400 Б): пока DMA шлёт полосу N, процессор рисует N+1. Каждая полоса заново
// заливается фоном, на неё кладутся только пересекающие её примитивы (прямоугольник, текст 5×7 с масштабом,
// цифра 7-сегментника). Буфер кадра 115 КБ не нужен.
//
// Экраны: "status" — версия, канал, IP, «жду ПК»; "clock7" — часы ЧЧ:ММ 7-сегментными цифрами, дата, полоса секунд.
// Часы перерисовывают только изменившиеся полосы (strip_mask): смена секунды — одна полоса 40 строк.
// Новый экран — функция build_*, которая кладёт примитивы в список (≤ ESPD_LOCAL_MAX_ITEMS).
// ============================================================
#pragma once

#include <stdint.h>

#define ESPD_LCD_W 240
#define ESPD_LCD_H 240
#define ESPD_STRIP_H 40
#define ESPD_STRIPS (ESPD_LCD_H / ESPD_STRIP_H)
#define ESPD_STRIP_BYTES (ESPD_LCD_W * ESPD_STRIP_H * 2)
#define ESPD_LOCAL_MAX_ITEMS 48

struct EspdPanelHooks {
  void *user;
  // Начать вывод полосы (окно x, y, w, h + RAMWR, DMA). px — RGB565 big-endian; буфер нельзя трогать до wait
  void (*write)(void *user, uint16_t x, uint16_t y, uint16_t w, uint16_t h, const uint8_t *px);
  void (*wait)(void *user);  // дождаться конца прошлого write
};

struct EspdLocalInfo {
  const char *firmware;  // "0.9.0"
  const char *ip;        // "192.168.1.77" или ""
  const char *ssid;
  uint8_t link;          // 0 — нет ПК, 1 — USB, 2 — Wi-Fi
  bool time_valid;       // EspdState.time_state != NONE
  uint8_t hh, mm, ss;    // местное время (localtime_r после TIME_SET / SNTP)
  uint8_t day, month;
  uint8_t wday;          // 0 — воскресенье
};

// Нарисовать screen ("status" / "clock7"; неизвестный — status) в полосах strip_mask (бит i — полоса i,
// 0x3F — весь экран). strips — два буфера по ESPD_STRIP_BYTES (из общего пула LOCAL)
void espd_local_render(const char *screen, const EspdLocalInfo *info, uint8_t strip_mask, uint8_t *strips[2],
                       const EspdPanelHooks *panel);

// Какие полосы изменились между двумя состояниями экрана (для часов: секунды, минуты)
uint8_t espd_local_dirty(const char *screen, const EspdLocalInfo *a, const EspdLocalInfo *b);

bool espd_local_known(const char *screen);
