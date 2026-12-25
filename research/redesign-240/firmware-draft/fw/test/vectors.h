// Чтение web/tests/ext_vectors.json для C-тестов: одна запись на строку, поля — строки hex и числа.
// Не JSON-парсер: формат пишет proto.test.mjs и он фиксирован
#pragma once

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Значение поля "key" в строке: указатель на начало значения (после кавычки у строк) или NULL
static inline const char *vec_field(const char *line, const char *key) {
  char pat[64];
  snprintf(pat, sizeof pat, "\"%s\":", key);
  const char *p = strstr(line, pat);
  if (!p) return NULL;
  p += strlen(pat);
  return *p == '"' ? p + 1 : p;
}

static inline long vec_int(const char *line, const char *key) {
  const char *p = vec_field(line, key);
  return p ? strtol(p, NULL, 10) : -1;
}

static inline int vec_is(const char *line, const char *key, const char *val) {
  const char *p = vec_field(line, key);
  return p && strncmp(p, val, strlen(val)) == 0 && p[strlen(val)] == '"';
}

static inline int hexv(char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; }

// hex-строку поля key — в новый буфер (free), *n — длина в байтах
static inline uint8_t *vec_hex(const char *line, const char *key, uint32_t *n) {
  const char *p = vec_field(line, key);
  if (!p) return NULL;
  const char *e = strchr(p, '"');
  *n = (uint32_t)(e - p) / 2;
  uint8_t *b = (uint8_t *)malloc(*n ? *n : 1);
  for (uint32_t i = 0; i < *n; i++) b[i] = (uint8_t)(hexv(p[2 * i]) << 4 | hexv(p[2 * i + 1]));
  return b;
}

// Весь файл построчно: fn(line, user) для каждой записи
static inline int vec_each(const char *path, void (*fn)(const char *line, void *user), void *user) {
  FILE *f = fopen(path, "rb");
  if (!f) { fprintf(stderr, "нет файла %s\n", path); return -1; }
  size_t cap = 1 << 20, len;
  char *line = (char *)malloc(cap);
  int n = 0;
  for (;;) {
    len = 0;
    int c;
    while ((c = fgetc(f)) != EOF && c != '\n') {
      if (len + 1 >= cap) line = (char *)realloc(line, cap *= 2);
      line[len++] = (char)c;
    }
    line[len] = 0;
    if (strstr(line, "\"kind\":")) { fn(line, user); n++; }
    if (c == EOF) break;
  }
  free(line);
  fclose(f);
  return n;
}

static int g_fail = 0;
#define CHECK(cond, ...)                                              \
  do {                                                                \
    if (!(cond)) {                                                    \
      g_fail++;                                                       \
      fprintf(stderr, "%s:%d: ПРОВАЛ: ", __FILE__, __LINE__);         \
      fprintf(stderr, __VA_ARGS__);                                   \
      fprintf(stderr, "\n");                                          \
    }                                                                 \
  } while (0)
