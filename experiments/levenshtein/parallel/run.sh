#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass at least one whitespace-separated words file}"
inputs=()
for file in "$@"; do inputs+=("$(realpath "$file")"); done
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
export OMP_DYNAMIC=false OMP_WAIT_POLICY=ACTIVE OMP_PROC_BIND=true OMP_PLACES=cores
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/parallel-lev.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
src=experiments/levenshtein
git show 04a5b08:experiments/levenshtein/bench.cpp > "$d/baseline.cpp"
mkdir -p "$d/symmetry"
git show 04a5b08:experiments/levenshtein/symmetry/cyclic.hpp > "$d/symmetry/cyclic.hpp"
patch --batch --fuzz=0 -o "$d/parallel.cpp" "$d/baseline.cpp" < "$src/parallel/schedule.patch"
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$src/Emit.lean" "$d"
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -fopenmp -Wall -Wextra -Wl,-z,noexecstack \
  -I"$src" "$d/parallel.cpp" "$src/matrix/scalar.s" \
  "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/bench"
for file in "${inputs[@]}"; do "$d/bench" "$file"; done
