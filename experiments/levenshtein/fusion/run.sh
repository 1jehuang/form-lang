#!/bin/bash
set -eu
src=$(realpath "$(dirname "$0")")
base=${JCODE_SCRATCH_DIR:?}/levopt
mkdir -p "$base/fusion"
mkdir -p "$base/fusion/pinned/symmetry" "$base/fusion/pinned/matrix"
for file in bench.cpp symmetry/cyclic.hpp intrinsics.hpp matrix/scalar.s; do
  git -C "$src" show "a46a1e3:experiments/levenshtein/$file" > "$base/fusion/pinned/$file"
done
cd "$base/fusion"
python3 "$src/generate.py"
g++ -std=c++20 -O3 -mavx2 -mpopcnt -Wl,-z,noexecstack -I. -Ipinned "$src/time.cpp" vertical.s pinned/matrix/scalar.s ../profile/{asm_row.o,sys_row.o,native.s,asm_simd.s,sys_simd.s} -o measure
taskset -c 2 ./measure ../words ../legacy
