// Дежурный экран полосами 240×40 (описание в espd_local.h)
#include "espd_local.h"

#include <stdio.h>
#include <string.h>

// ---- Цвета (RGB565) ----
static const uint16_t C_BG = 0x0000, C_FG = 0xFFFF, C_ACC = 0xFD20 /* янтарь */, C_DIM = 0x2104, C_MUTED = 0x8410;

// ---- Шрифт 5×7: строки по 5 бит (старший — левый столбец), 7 строк; строчные рисуются заглавными ----
static const char FONT_CHARS[] = " 0123456789.:-/ABCDEFGHIJKLMNOPQRSTUVWXYZ";
static const uint8_t FONT[][7] = {
    {0, 0, 0, 0, 0, 0, 0},                                                      // пробел
    {0b01110, 0b10001, 0b10011, 0b10101, 0b11001, 0b10001, 0b01110},           // 0
    {0b00100, 0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110},           // 1
    {0b01110, 0b10001, 0b00001, 0b00010, 0b00100, 0b01000, 0b11111},           // 2
    {0b11111, 0b00010, 0b00100, 0b00010, 0b00001, 0b10001, 0b01110},           // 3
    {0b00010, 0b00110, 0b01010, 0b10010, 0b11111, 0b00010, 0b00010},           // 4
    {0b11111, 0b10000, 0b11110, 0b00001, 0b00001, 0b10001, 0b01110},           // 5
    {0b00110, 0b01000, 0b10000, 0b11110, 0b10001, 0b10001, 0b01110},           // 6
    {0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b01000, 0b01000},           // 7
    {0b01110, 0b10001, 0b10001, 0b01110, 0b10001, 0b10001, 0b01110},           // 8
    {0b01110, 0b10001, 0b10001, 0b01111, 0b00001, 0b00010, 0b01100},           // 9
    {0, 0, 0, 0, 0, 0b01100, 0b01100},                                         // .
    {0, 0b01100, 0b01100, 0, 0b01100, 0b01100, 0},                             // :
    {0, 0, 0, 0b11111, 0, 0, 0},                                               // -
    {0, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0},                       // /
    {0b01110, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001},           // A
    {0b11110, 0b10001, 0b10001, 0b11110, 0b10001, 0b10001, 0b11110},           // B
    {0b01110, 0b10001, 0b10000, 0b10000, 0b10000, 0b10001, 0b01110},           // C
    {0b11100, 0b10010, 0b10001, 0b10001, 0b10001, 0b10010, 0b11100},           // D
    {0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b11111},           // E
    {0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b10000},           // F
    {0b01110, 0b10001, 0b10000, 0b10111, 0b10001, 0b10001, 0b01111},           // G
    {0b10001, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001},           // H
    {0b01110, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110},           // I
    {0b00111, 0b00010, 0b00010, 0b00010, 0b00010, 0b10010, 0b01100},           // J
    {0b10001, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010, 0b10001},           // K
    {0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b11111},           // L
    {0b10001, 0b11011, 0b10101, 0b10101, 0b10001, 0b10001, 0b10001},           // M
    {0b10001, 0b10001, 0b11001, 0b10101, 0b10011, 0b10001, 0b10001},           // N
    {0b01110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110},           // O
    {0b11110, 0b10001, 0b10001, 0b11110, 0b10000, 0b10000, 0b10000},           // P
    {0b01110, 0b10001, 0b10001, 0b10001, 0b10101, 0b10010, 0b01101},           // Q
    {0b11110, 0b10001, 0b10001, 0b11110, 0b10100, 0b10010, 0b10001},           // R
    {0b01111, 0b10000, 0b10000, 0b01110, 0b00001, 0b00001, 0b11110},           // S
    {0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100},           // T
    {0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110},           // U
    {0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100},           // V
    {0b10001, 0b10001, 0b10001, 0b10101, 0b10101, 0b10101, 0b01010},           // W
    {0b10001, 0b10001, 0b01010, 0b00100, 0b01010, 0b10001, 0b10001},           // X
    {0b10001, 0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b00100},           // Y
    {0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b11111},           // Z
};

static const uint8_t *glyph(char c) {
  if (c >= 'a' && c <= 'z') c = (char)(c - 32);
  const char *p = strchr(FONT_CHARS, c);
  return FONT[p && c ? p - FONT_CHARS : 0];
}

// ---- Список примитивов экрана ----
enum { IT_RECT, IT_TEXT, IT_SEG };

struct Item {
  uint8_t kind, scale;
  int16_t x, y, w, h;  // для текста и цифры w/h считаются при добавлении — для отсечения по полосе
  uint16_t color, dim;
  char text[24];       // IT_TEXT; IT_SEG: text[0] — маска сегментов gfedcba
};

struct Scene {
  Item items[ESPD_LOCAL_MAX_ITEMS];
  int n;
};

static void add_rect(Scene *s, int x, int y, int w, int h, uint16_t c) {
  if (s->n >= ESPD_LOCAL_MAX_ITEMS) return;
  Item &it = s->items[s->n++];
  it.kind = IT_RECT;
  it.x = (int16_t)x, it.y = (int16_t)y, it.w = (int16_t)w, it.h = (int16_t)h, it.color = c;
}

static int text_w(const char *t, int scale) { int n = (int)strlen(t); return n ? (n * 6 - 1) * scale : 0; }

// x < 0 — по центру экрана
static void add_text(Scene *s, int x, int y, int scale, uint16_t c, const char *t) {
  if (s->n >= ESPD_LOCAL_MAX_ITEMS) return;
  Item &it = s->items[s->n++];
  it.kind = IT_TEXT;
  it.scale = (uint8_t)scale;
  snprintf(it.text, sizeof it.text, "%s", t);
  it.w = (int16_t)text_w(it.text, scale), it.h = (int16_t)(7 * scale);
  it.x = (int16_t)(x < 0 ? (ESPD_LCD_W - it.w) / 2 : x), it.y = (int16_t)y, it.color = c;
}

// Цифра 7-сегментника 48×96, толщина 10; digit < 0 — прочерк (только g)
static const uint8_t SEG_MASK[10] = {0x3F, 0x06, 0x5B, 0x4F, 0x66, 0x6D, 0x7D, 0x07, 0x7F, 0x6F};  // gfedcba
#define SEG_W 48
#define SEG_H 96
#define SEG_T 10

static void add_digit(Scene *s, int x, int y, int digit, uint16_t on, uint16_t off) {
  if (s->n >= ESPD_LOCAL_MAX_ITEMS) return;
  Item &it = s->items[s->n++];
  it.kind = IT_SEG;
  it.x = (int16_t)x, it.y = (int16_t)y, it.w = SEG_W, it.h = SEG_H, it.color = on, it.dim = off;
  it.text[0] = (char)(digit < 0 ? 0x40 : SEG_MASK[digit % 10]);
}

// ---- Растр в полосу: buf — 240×40, y0 — экранная строка начала полосы ----
static void fill(uint8_t *buf, int y0, int x, int y, int w, int h, uint16_t c) {
  int x1 = x + w, y1 = y + h;
  if (x < 0) x = 0;
  if (x1 > ESPD_LCD_W) x1 = ESPD_LCD_W;
  if (y < y0) y = y0;
  if (y1 > y0 + ESPD_STRIP_H) y1 = y0 + ESPD_STRIP_H;
  const uint8_t hi = (uint8_t)(c >> 8), lo = (uint8_t)c;
  for (int yy = y; yy < y1; yy++) {
    uint8_t *p = buf + ((yy - y0) * ESPD_LCD_W + x) * 2;
    for (int xx = x; xx < x1; xx++) { *p++ = hi; *p++ = lo; }
  }
}

static void draw(const Item &it, uint8_t *buf, int y0) {
  if (it.y >= y0 + ESPD_STRIP_H || it.y + it.h <= y0) return;  // не пересекает полосу
  if (it.kind == IT_RECT) {
    fill(buf, y0, it.x, it.y, it.w, it.h, it.color);
  } else if (it.kind == IT_TEXT) {
    const int sc = it.scale;
    for (int i = 0; it.text[i]; i++) {
      const uint8_t *g = glyph(it.text[i]);
      const int gx = it.x + i * 6 * sc;
      for (int r = 0; r < 7; r++) {
        const int ry = it.y + r * sc;
        if (ry >= y0 + ESPD_STRIP_H || ry + sc <= y0) continue;
        for (int c = 0; c < 5; c++)
          if (g[r] & (0x10 >> c)) fill(buf, y0, gx + c * sc, ry, sc, sc, it.color);
      }
    }
  } else {  // 7 сегментов: a b c d e f g
    const int x = it.x, y = it.y, w = SEG_W, h = SEG_H, t = SEG_T, m = y + h / 2, v = h / 2 - t - t / 2;
    const int seg[7][4] = {
        {x + t, y, w - 2 * t, t},                // a
        {x + w - t, y + t, t, v},                // b
        {x + w - t, m + t / 2, t, v},            // c
        {x + t, y + h - t, w - 2 * t, t},        // d
        {x, m + t / 2, t, v},                    // e
        {x, y + t, t, v},                        // f
        {x + t, m - t / 2, w - 2 * t, t},        // g
    };
    const uint8_t mask = (uint8_t)it.text[0];
    for (int k = 0; k < 7; k++) fill(buf, y0, seg[k][0], seg[k][1], seg[k][2], seg[k][3], mask & (1 << k) ? it.color : it.dim);
  }
}

// ---- Экраны ----
static const char *link_line(const EspdLocalInfo *in, char *out, size_t n) {
  if (in->link == 2) snprintf(out, n, "WI-FI %s", in->ip && in->ip[0] ? in->ip : "");
  else if (in->link == 1) snprintf(out, n, "USB");
  else if (in->ip && in->ip[0]) snprintf(out, n, "IP %s", in->ip);
  else snprintf(out, n, "NO LINK");
  return out;
}

static void build_status(Scene *s, const EspdLocalInfo *in) {
  char b[32];
  add_text(s, -1, 24, 6, C_ACC, "ESPD");
  snprintf(b, sizeof b, "FW %s", in->firmware ? in->firmware : "?");
  add_text(s, -1, 96, 2, C_MUTED, b);
  add_text(s, -1, 126, 2, C_FG, link_line(in, b, sizeof b));
  if (in->ssid && in->ssid[0]) add_text(s, -1, 150, 2, C_MUTED, in->ssid);
  if (in->link == 0) add_text(s, -1, 204, 2, C_FG, "WAITING FOR PC");
}

static const char *WDAY[7] = {"SU", "MO", "TU", "WE", "TH", "FR", "SA"};

static void build_clock7(Scene *s, const EspdLocalInfo *in) {
  char b[32];
  add_text(s, -1, 12, 2, C_MUTED, link_line(in, b, sizeof b));                 // полоса 0
  const int y = 56;                                                            // цифры: строки 56..151 — полосы 1–3
  const bool ok = in->time_valid;
  add_digit(s, 4, y, ok ? in->hh / 10 : -1, C_ACC, C_DIM);
  add_digit(s, 56, y, ok ? in->hh % 10 : -1, C_ACC, C_DIM);
  add_digit(s, 132, y, ok ? in->mm / 10 : -1, C_ACC, C_DIM);
  add_digit(s, 184, y, ok ? in->mm % 10 : -1, C_ACC, C_DIM);
  const uint16_t colon = ok && !(in->ss & 1) ? C_ACC : C_DIM;                  // двоеточие мигает раз в секунду
  add_rect(s, 115, y + 22, 10, 10, colon);
  add_rect(s, 115, y + 64, 10, 10, colon);
  if (ok) {                                                                    // полоса 4
    snprintf(b, sizeof b, "%s %02u.%02u", WDAY[in->wday % 7], in->day, in->month);
    add_text(s, -1, 172, 3, C_FG, b);
  }
  add_rect(s, 0, 224, ESPD_LCD_W, 6, C_DIM);                                   // полоса 5: секунды
  if (ok) add_rect(s, 0, 224, in->ss * 4, 6, C_ACC);
}

bool espd_local_known(const char *screen) { return !strcmp(screen, "status") || !strcmp(screen, "clock7"); }

void espd_local_render(const char *screen, const EspdLocalInfo *info, uint8_t strip_mask, uint8_t *strips[2],
                       const EspdPanelHooks *panel) {
  static Scene s;  // ≈ 2 КБ — не на стеке задачи
  s.n = 0;
  if (!strcmp(screen, "clock7")) build_clock7(&s, info);
  else build_status(&s, info);
  int k = 0;
  bool busy = false;
  for (int i = 0; i < ESPD_STRIPS; i++) {
    if (!(strip_mask & (1 << i))) continue;
    uint8_t *buf = strips[k];
    const int y0 = i * ESPD_STRIP_H;
    fill(buf, y0, 0, y0, ESPD_LCD_W, ESPD_STRIP_H, C_BG);  // пока DMA шлёт прошлую полосу из другого буфера
    for (int j = 0; j < s.n; j++) draw(s.items[j], buf, y0);
    if (busy) panel->wait(panel->user);  // прошлая полоса ушла — её буфер свободен для следующей итерации
    panel->write(panel->user, 0, (uint16_t)y0, ESPD_LCD_W, ESPD_STRIP_H, buf);
    busy = true;
    k ^= 1;
  }
  if (busy) panel->wait(panel->user);
}

uint8_t espd_local_dirty(const char *screen, const EspdLocalInfo *a, const EspdLocalInfo *b) {
  if (strcmp(screen, "clock7")) return memcmp(a, b, sizeof *a) ? 0x3F : 0;
  uint8_t m = 0;
  if (a->link != b->link || a->ip != b->ip || (a->ip && b->ip && strcmp(a->ip, b->ip))) m |= 1 << 0;
  if (a->time_valid != b->time_valid) return 0x3F;
  if (a->hh != b->hh || a->mm != b->mm || (a->ss & 1) != (b->ss & 1)) m |= 0x0E;  // цифры и двоеточие
  if (a->day != b->day || a->month != b->month || a->wday != b->wday) m |= 1 << 4;
  if (a->ss != b->ss) m |= 1 << 5;
  return m;
}
