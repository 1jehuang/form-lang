#!/usr/bin/env bash
set -euo pipefail
input=$(realpath "${1:?provide the whitespace-separated fixture}")
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
src=experiments/levenshtein
d=$(realpath "${2:?internal helper, use run.sh FILE --gap}")
lake build FormLang.Hardware.TraceCapacity FormLang.Experiments.MyersLeftEdge FormLang.Experiments.MyersFrontier FormLang.Experiments.MyersLedger FormLang.Experiments.MyersAlphabet FormLang.Experiments.MyersSkew FormLang.Experiments.MyersHamming FormLang.Experiments.MyersGap FormLang.Experiments.MyersOracle FormLang.Experiments.MyersEncoding >&2
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
"${CXX:-g++}" -O3 -std=c++20 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$d" -I"$src" "$src/gap/trace.cpp" "$src/matrix/scalar.s" \
  "$d"/{asm_row.o,sys_row.o,native.o,sys_simd.o,asm_simd.o} -o "$d/trace"
"$d/trace" "$input" --full > "$d/trace.txt"
"$d/trace" "$input" --corridor > "$d/corridor.txt"
"$d/trace" "$input" --fixed-right > "$d/fixed.txt"
"$d/trace" "$input" --equal-only > "$d/equal.txt"
"$d/trace" "$input" --right-only > "$d/right-only.txt"
"$d/trace" "$input" > "$d/active.txt" 2> "$d/slide-slots.txt"
python3 "$src/gap/report.py" "$input" "$d"
lake env lean --run "$src/gap/Assumptions.lean"
