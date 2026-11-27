// ============================================================
// QOI-565 — декодер для прошивки (ESPD 2.1, FRAME enc = ESPD_ENC_QOI565 = 3).
// Битовый поток — docs/protocol.md, «QOI-565»; кодер — encodeQoi565 в web/espd.js.
//
// Потоковый: payload лежит в приёмном буфере целиком (после проверки CRC), пиксели выходят порциями в буфер
// вызывающего — строку, полосу или половину двойного буфера DMA. Кадр целиком в RAM не нужен, malloc нет.
// Состояние — 64 пикселя индекса + прошлый пиксель + счётчики, ≈ 150 Б (можно на стеке).
// Выход — RGB565 big-endian (2 Б на пиксель, старший первым): как ST7789 ждёт по SPI, без перестановки байт.
//
// Чистый C99, компилируется и как C++ (Arduino .cpp). Проверка на ПК: reference/fw/test/run.sh
// ============================================================
#pragma once

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Байт-тег операции (старшие биты)
#define QOI565_OP_INDEX 0x00  // 00iiiiii           пиксель = index[i]
#define QOI565_OP_DIFF 0x40   // 01rrggbb           dr, dg, db ∈ −2..1
#define QOI565_OP_LUMA 0x80   // 10gggggg rrrrbbbb  dg ∈ −32..31; dr−⌊dg/2⌋, db−⌊dg/2⌋ ∈ −8..7
#define QOI565_OP_RUN 0xC0    // 110nnnnn           повтор прошлого n+1 раз (1..32)
#define QOI565_OP_RUNL 0xE0   // 1110nnnn mmmmmmmm  повтор 33 + (n<<8 | m) раз (33..4128)
#define QOI565_OP_LIT 0xF0    // 1111nnnn + (n+1)×2 Б big-endian литералов (1..16)

// Хеш индекса: (r·3 + g·5 + b·7) mod 64, r/g/b — 5/6/5 бит
#define QOI565_HASH(v) ((((v) >> 11) * 3 + (((v) >> 5) & 63) * 5 + ((v) & 31) * 7) & 63)

enum {
  QOI565_OK = 0,
  QOI565_E_TRUNC = -1,     // данные кончились раньше w·h пикселей
  QOI565_E_OVERRUN = -2,   // серия или литералы за концом кадра
  QOI565_E_TRAILING = -3,  // после w·h пикселей остались байты
  QOI565_E_ARG = -4,       // неверные аргументы / ошибка из обработчика строк
};

typedef struct {
  const uint8_t *src, *end;
  uint32_t left;   // пикселей до конца кадра
  uint16_t prev;   // прошлый пиксель (RGB565 как число)
  uint16_t run;    // остаток незаконченной серии
  uint8_t lit;     // остаток литералов незаконченной группы
  int8_t err;      // первая ошибка (QOI565_E_*), дальше qoi565_read возвращает её же
  uint16_t index[64];
} qoi565_dec;

// Начать кадр: src/len — payload FRAME, npx = w·h
void qoi565_begin(qoi565_dec *d, const uint8_t *src, uint32_t len, uint32_t npx);

// Следующие n пикселей (n ≤ остатка кадра) — в out, 2·n байт big-endian. Возвращает n или код ошибки < 0.
// Серии и группы литералов могут пересекать границы порций: состояние хранится в d
int32_t qoi565_read(qoi565_dec *d, uint8_t *out, uint32_t n);

// После последнего qoi565_read: QOI565_OK, если кадр полный и все байты payload израсходованы
int qoi565_end(const qoi565_dec *d);

// Обработчик полосы: rows строк ширины w с экранной строки y (относительно кадра), px — rows·w·2 байт.
// Ненулевой ответ прерывает декод (QOI565_E_ARG)
typedef int (*qoi565_rows_fn)(void *user, uint16_t y, uint16_t rows, const uint8_t *px);

// Весь кадр w×h полосами по strip_rows строк через буфер strip (strip_rows·w·2 байт).
// Для двойного буфера DMA — qoi565_read напрямую (см. reference/fw/README.md)
int qoi565_decode(const uint8_t *src, uint32_t len, uint16_t w, uint16_t h, uint8_t *strip, uint16_t strip_rows,
                  qoi565_rows_fn fn, void *user);

#ifdef __cplusplus
}
#endif
