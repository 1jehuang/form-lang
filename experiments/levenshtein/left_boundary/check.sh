#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/left-test.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
src=experiments/levenshtein
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$src/Emit.lean" "$d"
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
clang++ -std=c++20 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -mavx2 -mpopcnt -I"$d" -I"$src" -Wl,-z,noexecstack "$src/left_boundary/check.cpp" \
  "$src/matrix/scalar.s" "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/test"
UBSAN_OPTIONS=halt_on_error=1 "$d/test"
