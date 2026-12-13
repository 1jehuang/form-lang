#!/usr/bin/env bash
# Compile an isolated probe against the emitted kernels and pinned driver.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
d=$(realpath "${1:?scratch directory with emitted objects}")
src="$d/experiments/levenshtein"
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
g++ -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$d" -I"$src" -I"$here" "$here/$2.cpp" "$src/matrix/scalar.s" \
  "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/$2"
