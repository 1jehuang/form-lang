#!/usr/bin/env bash
set -euo pipefail
if [[ -n ${LEV_GAP_REPORT:-} ]]; then export LEV_GAP_REPORT="$(realpath -m "$LEV_GAP_REPORT")"; fi
input=$(realpath "${1:?pass a whitespace-separated words file}")
if [[ -n ${LEV_HISTORY:-} ]]; then export LEV_HISTORY="$(realpath -m "$LEV_HISTORY")"; fi
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-lev.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run experiments/levenshtein/Emit.lean "$d"
# Compare complete text sections before linking any of the three kernels.
for name in native sys_simd asm_simd; do
  "${CXX:-g++}" -c "$d/$name.s" -o "$d/$name.o"
  objcopy -O binary --only-section=.text "$d/$name.o" "$d/$name.bin"
done
for name in sys_simd asm_simd; do
  cmp "$d/native.bin" "$d/$name.bin"
done
printf 'Three identical AVX2 text sections (%s bytes each)\n' "$(wc -c < "$d/native.bin")" >&2
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  experiments/levenshtein/bench.cpp experiments/levenshtein/matrix/scalar.s "$d"/{asm_row.o,sys_row.o,native.o,sys_simd.o,asm_simd.o} -o "$d/bench"
if [[ ${2:-} == --gap || ( $# == 1 && -n ${LEV_GAP_REPORT:-} ) ]]; then
  export LEV_PARENT_RUN="${LEV_PARENT_RUN:-$(python3 -c 'import uuid; print(uuid.uuid4().hex)')}"
  # The untouched benchmark runs before the diagnostic binary is built.
  "$d/bench" "$input" | python3 experiments/levenshtein/lev_history.py "$input" native > "$d/medians"
  if [[ ${2:-} == --gap ]]; then
    cat "$d/medians" >&2
    experiments/levenshtein/gap/run.sh "$input" "$d"
  else
    cat "$d/medians"
    experiments/levenshtein/gap/run.sh "$input" "$d" > "$d/gap.md"
    cp "$d/gap.md" "$LEV_GAP_REPORT"
  fi
else
  "$d/bench" "$input" "${@:2}" | \
    python3 experiments/levenshtein/lev_history.py "$input" "${2:-native}"
fi
