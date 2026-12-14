#!/usr/bin/env bash
set -euo pipefail
out=$(realpath -m "${1:?output binary path}")
cd "$(dirname "$0")/../../../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/matrix.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run experiments/levenshtein/Emit.lean "$d"
# Drop the original benchmark driver and its unused alternate kernels.
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -ffunction-sections -fdata-sections \
  -Wl,--gc-sections,-z,noexecstack experiments/levenshtein/contest/matrix/matrix.cpp \
  "$d/native.s" -o "$out"
