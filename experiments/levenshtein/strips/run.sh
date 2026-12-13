#!/usr/bin/env bash
set -euo pipefail
: "${1:?supply the word files}"
files=()
for f; do files+=("$(realpath "$f")"); done
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-strips.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
src=experiments/levenshtein
python3 -B "$src/strips/witness.py"
python3 "$src/strips/synthesize.py" > "$d/strip.inc"
# Keep the incumbent functions, not its standalone CLI.
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.inc"
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$src/Emit.lean" "$d"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack -I"$d" -I"$src" \
  "$src/strips/bench.cpp" "$src/matrix/scalar.s" "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/bench"
"$d/bench" "${files[@]}"
