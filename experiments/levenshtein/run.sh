#!/usr/bin/env bash
set -euo pipefail
input=$(realpath "${1:?pass a whitespace-separated words file}")
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-lev.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Experiments.Levenshtein >/dev/null
lake env lean --run experiments/levenshtein/Emit.lean "$d"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  experiments/levenshtein/bench.cpp experiments/levenshtein/matrix/scalar.s "$d"/{asm_row.o,sys_row.o,native.s} -o "$d/bench"
"$d/bench" "$input" "${@:2}"
