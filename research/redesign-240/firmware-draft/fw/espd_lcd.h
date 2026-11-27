// ============================================================
// LCD_CMD: команды ST7789 со страницы по белому списку ESPD_LCD_WHITELIST (reference/proto.h).
// Плата сама проверяет код, длину и значения: страница не может сломать окно вывода, формат пикселей или
// поворот. Сохранённые (ESPD_LCD_SAVE) команды повторяются после инициализации панели — калибровка гаммы,
// FRCTRL2, инверсия, зеркало переживают перезагрузку. Сброс панели по RES возвращает заводское.
// ============================================================
#pragma once

#include <stdint.h>

#include "proto.h"

struct EspdLcdHooks {
  void *user;
  // Команда в панель (по SPI, D/C = 0 для cmd, затем данные). Вызывается между кадрами — не во время DMA кадра
  void (*write)(void *user, uint8_t cmd, const uint8_t *data, uint8_t n);
  void (*delay_ms)(void *user, uint32_t ms);
  // NVS: сохранить команду (заменяет прежнюю с тем же cmd) / стереть все. false — ошибка NVS
  bool (*save)(void *user, uint8_t cmd, const uint8_t *data, uint8_t n);
  bool (*forget)(void *user);
};

struct EspdLcdState {
  uint8_t madctl_base;    // MADCTL текущего поворота (ставит код поворота прошивки)
  uint8_t madctl_mirror;  // биты ESPD_LCD_MADCTL_MIRROR от страницы — XOR с базой
};

const EspdLcdRule *espd_lcd_rule(uint8_t cmd);

// Проверка payload LCD_CMD (cmd, flags, data[len-2]): EspdResStatus. via_usb — пакет пришёл по USB
uint8_t espd_lcd_check(const uint8_t *p, uint32_t len, bool via_usb);

// Проверить и выполнить; статус — в RESULT (arg0 = cmd)
uint8_t espd_lcd_apply(const EspdLcdHooks *h, EspdLcdState *st, const uint8_t *p, uint32_t len, bool via_usb);

// MADCTL для панели: при смене поворота (CONFIG) прошивка ставит madctl_base и пишет это значение.
// У 240×240 в GRAM 240×320 смещение окна (80 строк) зависит от итоговых MY/MV — считать от результата
static inline uint8_t espd_lcd_madctl(const EspdLcdState *st) { return st->madctl_base ^ st->madctl_mirror; }
