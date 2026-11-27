// ============================================================
// Офлайн-режим: машина состояний STREAM -> HOLD -> LOCAL (+ BOOT, SLEEP). Чистая логика без железа:
// время приходит параметром now (мс, millis()), всё остальное — через EspdOfflineHooks.
//
//   BOOT ──1.5 с──▶ LOCAL ◀── тишина local_after ── HOLD ◀── тишина hold_after ── STREAM
//                     │  ▲                            │                            ▲  ▲
//                     │  └─ MODE_SET(LOCAL) ──────────┼────────────────────────────┘  │
//                     │                               └── любой пакет ПК ─────────────┘ (экран не трогался)
//                     └── FRAME: затухание → экран отдаётся потоку → (чёрный, если кадр не на весь экран) →
//                         кадр → разгорание; ACK SCREEN_RESET, если страница согласилась (MF_SCREEN_RESET)
//
// «Связь жива» — любой корректный пакет от ПК (FRAME, PING, HELLO, …): страница со сценами шлёт PING раз в 1–2 с.
// HOLD ничего не рисует: экран остаётся страницы, и возврат из HOLD бесшовный.
// Старый сеанс (HELLO без MODE_SET с MF_SCREEN_RESET): в LOCAL — через ESPD_LOCAL_AFTER_LEGACY_S, потому что
// старая страница не шлёт PING в сценах и не перерисует экран после LOCAL. Пропажа USB-хоста (link_lost)
// отменяет эту поблажку.
// ============================================================
#pragma once

#include <stdint.h>

#include "proto.h"

struct EspdOfflineHooks {
  void *user;
  void (*backlight)(void *user, uint8_t level, uint16_t fade_ms);  // начать переход (espd_bl_set)
  void (*wait_ms)(void *user, uint32_t ms);                        // дождаться затухания (delay / vTaskDelay)
  // LOCAL: забрать пул памяти у потока (приёмные буферы сверх одного, JPEGDEC) и нарисовать дежурный экран
  void (*local_begin)(void *user, const char *screen);
  void (*local_end)(void *user);   // вернуть пул потоку (до вывода кадра)
  void (*fill_black)(void *user);  // залить экран (полосами, без буфера кадра)
  void (*send_state)(void *user, const EspdState *st);  // STATE последнему собеседнику (USB или UDP)
  bool (*screen_known)(void *user, const char *name);   // есть ли такой дежурный экран
  void (*persist)(void *user, const EspdModeSet *ms);   // NVS: mode/тайм-ауты/экран (MF_PERSIST)
};

struct EspdOffline {
  EspdOfflineHooks h;
  uint8_t active, mode, reason, screen_epoch, time_state;
  uint8_t level;          // рабочий уровень подсветки (BACKLIGHT), к нему разгораемся
  uint8_t sleep_from;     // состояние до SLEEP
  bool pc_screen;         // на экране — картинка от ПК (STREAM/HOLD или SLEEP из них)
  bool hello_seen;        // был HELLO с загрузки
  bool page_new;          // страница этого сеанса прислала MODE_SET с MF_SCREEN_RESET
  bool link_lost;         // USB-хост пропал — уходить в LOCAL без поблажки старому сеансу
  bool fade_in_pending;   // после кадра разгореться
  uint16_t hold_s, local_s, fade_ms;
  uint32_t last_rx_ms, since_ms;
  char screen[32];
};

#define ESPD_BOOT_SPLASH_MS 1500

// saved — из NVS (MF_PERSIST) или NULL — значения по умолчанию
void espd_off_init(EspdOffline *o, const EspdOfflineHooks *h, uint8_t level, const EspdModeSet *saved, uint32_t now);

// Любой корректный пакет от ПК (до разбора по типу). HELLO начинает новый сеанс
void espd_off_packet(EspdOffline *o, uint8_t type, uint32_t now);

// Перед выводом FRAME (после проверки CRC, до декода). full_screen — кадр покрывает весь экран.
// true — после вывода ответить ACK SCREEN_RESET вместо OK
bool espd_off_frame_begin(EspdOffline *o, bool full_screen, uint32_t now);
void espd_off_frame_end(EspdOffline *o, uint32_t now);  // после вывода: разгорание, если было затухание

// MODE_SET: статус для RESULT; при успехе — STATE через send_state
uint8_t espd_off_mode_set(EspdOffline *o, const uint8_t *p, uint32_t len, bool via_usb, uint32_t now);

void espd_off_link_lost(EspdOffline *o, uint32_t now);  // USB-хост пропал (usb_serial_jtag_is_connected)
void espd_off_display(EspdOffline *o, bool on, uint8_t reason, uint32_t now);  // SLEEP / выход из него
void espd_off_set_level(EspdOffline *o, uint8_t level);  // BACKLIGHT: новый рабочий уровень
void espd_off_set_time_state(EspdOffline *o, uint8_t ts);
void espd_off_tick(EspdOffline *o, uint32_t now);  // из loop, раз в 10–100 мс
void espd_off_state(const EspdOffline *o, EspdState *st);
uint32_t espd_off_local_after_ms(const EspdOffline *o);  // действующий HOLD -> LOCAL с учётом старого сеанса
