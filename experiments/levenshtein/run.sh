#!/usr/bin/env bash
set -euo pipefail
input=$(realpath "${1:?pass a whitespace-separated words file}")
if [[ -n ${LEV_HISTORY:-} ]]; then export LEV_HISTORY="$(realpath -m "$LEV_HISTORY")"; fi
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-lev.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Experiments.Levenshtein >/dev/null
lake env lean --run experiments/levenshtein/Emit.lean "$d"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  experiments/levenshtein/bench.cpp experiments/levenshtein/matrix/scalar.s "$d"/{asm_row.o,sys_row.o,native.s} -o "$d/bench"
"$d/bench" "$input" "${@:2}" | \
  python3 experiments/levenshtein/lev_history.py "$input" "${2:-native}"
