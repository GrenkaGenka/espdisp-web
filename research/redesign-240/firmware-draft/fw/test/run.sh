#!/bin/sh
# Проверка эталонного кода платы на ПК (macOS / Linux): cc и c++ из системы, без ESP-IDF.
#   sh research/redesign-240/firmware-draft/fw/test/run.sh [папка для PPM дежурных экранов]
# Векторы — web/tests/ext_vectors.json (пишет node web/tests/proto.test.mjs с UPDATE_VECTORS=1)
set -e
ROOT=$(cd "$(dirname "$0")/../.." && pwd)  # research/redesign-240/firmware-draft
FW="$ROOT/fw"
OUT=${TMPDIR:-/tmp}/espd-fw-test
mkdir -p "$OUT"
FLAGS="-O2 -Wall -Wextra -Werror"

# декодер QOI-565 — чистый C99 и он же как C++
cc -std=c99 -pedantic $FLAGS -o "$OUT/test_qoi565" "$FW/qoi565.c" "$FW/test/test_qoi565.c"
c++ -std=c++17 $FLAGS -x c++ -fsyntax-only "$FW/qoi565.c"
"$OUT/test_qoi565" "$ROOT/ext_vectors.json"

# остальное — C++17 (как .cpp в Arduino / ESP-IDF), proto.h из reference/
cc -std=c99 $FLAGS -c -o "$OUT/qoi565.o" "$FW/qoi565.c"
c++ -std=c++17 $FLAGS -I "$ROOT/include" -o "$OUT/test_fw" "$OUT/qoi565.o" \
  "$FW/espd_batch.cpp" "$FW/espd_lcd.cpp" "$FW/espd_backlight.cpp" "$FW/espd_input.cpp" \
  "$FW/espd_offline.cpp" "$FW/espd_local.cpp" "$FW/espd_ext.cpp" "$FW/test/test_fw.cpp"
"$OUT/test_fw" "$ROOT/ext_vectors.json" "${1:-}"
