#!/usr/bin/env bash
set -euo pipefail
test=guard
if [[ ${1:-} == --cycles ]]; then
  test=cycles
  shift
  (( $# > 0 )) || exit 2
fi
inputs=()
for f in "$@"; do inputs+=("$(realpath "$f")"); done
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
src=experiments/levenshtein
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/lev-check.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$src/Emit.lean" "$d"
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -I"$d" -I"$src" -Wl,-z,noexecstack \
  "$src/stagger/$test.cpp" "$src/matrix/scalar.s" "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/check"
"$d/check" "${inputs[@]}"
