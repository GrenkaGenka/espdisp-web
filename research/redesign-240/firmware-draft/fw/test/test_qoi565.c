// Декодер платы (reference/fw/qoi565.c) против кодера страницы (web/espd.js encodeQoi565):
// векторы web/tests/ext_vectors.json, побайтное совпадение при любой нарезке на полосы и порции.
// Запуск: reference/fw/test/run.sh
#include <time.h>

#include "../qoi565.h"
#include "vectors.h"

typedef struct {
  uint8_t *img;  // собранный кадр
  uint16_t w;
  uint16_t expect_y;
} sink_t;

static int on_rows(void *user, uint16_t y, uint16_t rows, const uint8_t *px) {
  sink_t *s = (sink_t *)user;
  if (y != s->expect_y) return 1;
  memcpy(s->img + (size_t)y * s->w * 2, px, (size_t)rows * s->w * 2);
  s->expect_y = (uint16_t)(y + rows);
  return 0;
}

static int n_vec = 0, n_runs = 0;
static double worst_ns_px = 0;

static void test_one(const char *line, void *user) {
  (void)user;
  if (!vec_is(line, "kind", "qoi")) return;
  const uint16_t w = (uint16_t)vec_int(line, "w"), h = (uint16_t)vec_int(line, "h");
  uint32_t npx_b, nq;
  uint8_t *px = vec_hex(line, "px", &npx_b), *q = vec_hex(line, "qoi", &nq);
  const uint32_t npx = (uint32_t)w * h;
  CHECK(npx_b == npx * 2, "размер px");
  uint8_t *img = (uint8_t *)calloc(npx * 2 + 2, 1), *strip = (uint8_t *)malloc((size_t)w * h * 2 + 2);
  const char *name = vec_field(line, "name");

  // полосами: 1 строка, 7 строк, 40 строк (240×40 — полоса DMA), весь кадр
  const uint16_t strips[] = {1, 7, 40, h ? h : 1};
  for (unsigned k = 0; k < sizeof strips / sizeof *strips; k++) {
    sink_t s = {img, w, 0};
    memset(img, 0x5a, npx * 2);
    int r = qoi565_decode(q, nq, w, h, strip, strips[k], on_rows, &s);
    CHECK(r == QOI565_OK, "%.40s: полосы по %u: код %d", name, strips[k], r);
    CHECK(memcmp(img, px, npx * 2) == 0, "%.40s: полосы по %u: пиксели не совпали", name, strips[k]);
    n_runs++;
  }
  // произвольные порции (серии и группы литералов рвутся между вызовами)
  for (uint32_t step = 1; step <= 97; step += 12) {
    qoi565_dec d;
    qoi565_begin(&d, q, nq, npx);
    uint32_t done = 0;
    while (done < npx) {
      uint32_t k = npx - done < step ? npx - done : step;
      int32_t r = qoi565_read(&d, img + done * 2, k);
      if (r < 0) { CHECK(0, "%.40s: порции по %u: код %d", name, step, r); break; }
      done += k;
    }
    CHECK(qoi565_end(&d) == QOI565_OK, "%.40s: порции по %u: конец", name, step);
    CHECK(memcmp(img, px, npx * 2) == 0, "%.40s: порции по %u: пиксели", name, step);
    n_runs++;
  }
  // ошибки: обрезанный поток и лишний байт
  if (nq) {
    int r = qoi565_decode(q, nq - 1, w, h, strip, h, NULL, NULL);
    CHECK(r == QOI565_E_TRUNC || r == QOI565_E_OVERRUN, "%.40s: обрезанный поток — код %d", name, r);
  }
  uint8_t *q2 = (uint8_t *)malloc(nq + 1);
  memcpy(q2, q, nq);
  q2[nq] = 0;
  CHECK(qoi565_decode(q2, nq + 1, w, h, strip, h ? h : 1, NULL, NULL) == QOI565_E_TRAILING, "%.40s: лишний байт", name);
  free(q2);

  // скорость на ПК — только для порядка величин (на плате другой процессор)
  if (npx >= 9600) {
    clock_t t0 = clock();
    int reps = 0;
    while (clock() - t0 < CLOCKS_PER_SEC / 20) {
      qoi565_decode(q, nq, w, h, strip, 40 < h ? 40 : h, NULL, NULL);
      reps++;
    }
    double ns = (double)(clock() - t0) / CLOCKS_PER_SEC * 1e9 / reps / npx;
    if (ns > worst_ns_px) worst_ns_px = ns;
    const char *e = strchr(name, '"');
    printf("  %.*s: %u → %u Б, декод на ПК %.2f нс/пиксель\n", (int)(e - name), name, npx * 2, nq, ns);
  }
  free(px); free(q); free(img); free(strip);
  n_vec++;
}

int main(int argc, char **argv) {
  const char *path = argc > 1 ? argv[1] : "web/tests/ext_vectors.json";
  if (vec_each(path, test_one, NULL) < 0) return 2;
  // ручные случаи ошибок
  uint8_t out[16];
  const uint8_t run5[] = {0xC4};  // серия 5 при кадре 2×2
  CHECK(qoi565_decode(run5, 1, 2, 2, out, 2, NULL, NULL) == QOI565_E_OVERRUN, "серия за концом");
  const uint8_t lit2[] = {0xF1, 1, 2, 3, 4};  // 2 литерала при кадре 1×1
  CHECK(qoi565_decode(lit2, 5, 1, 1, out, 1, NULL, NULL) == QOI565_E_OVERRUN, "литералы за концом");
  const uint8_t litshort[] = {0xF1, 1, 2, 3};  // группа из 2, данных на 1.5
  CHECK(qoi565_decode(litshort, 4, 2, 1, out, 1, NULL, NULL) == QOI565_E_TRUNC, "литералы обрезаны");
  CHECK(qoi565_decode(NULL, 0, 0, 0, NULL, 1, NULL, NULL) == QOI565_OK, "пустой кадр");
  // QOI565_HASH против JS: (r·3 + g·5 + b·7) & 63
  CHECK(QOI565_HASH(0xFFFFu) == ((31 * 3 + 63 * 5 + 31 * 7) & 63), "хеш");

  if (g_fail) { fprintf(stderr, "QOI-565: %d провалов\n", g_fail); return 1; }
  printf("OK: QOI-565 C-декодер = JS-кодер: %d векторов, %d прогонов (полосы и порции), ошибки формата; "
         "худший на этом ПК %.2f нс/пиксель\n", n_vec, n_runs, worst_ns_px);
  return 0;
}
