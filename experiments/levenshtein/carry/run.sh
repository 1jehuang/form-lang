#!/usr/bin/env bash
set -euo pipefail
inputs=("$(realpath "${1:?pass both input files}")" "$(realpath "${2:?pass both input files}")")
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-carry.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
src=experiments/levenshtein
lake env lean --run "$src/Emit.lean" "$d"
python3 "$src/carry/generate.py" "$d"
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
"${CXX:-g++}" -O3 -std=c++20 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$d" -I"$src" "$src/carry/time.cpp" "$src/matrix/scalar.s" \
  "$d"/{asm_row.o,sys_row.o,normalized.s,sys_simd.s,asm_simd.s,variants.s} -o "$d/time"
"$d/time" "${inputs[@]}"
