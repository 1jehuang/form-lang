#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/frontier.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
src=experiments/levenshtein
lake build FormLang.Experiments.MyersFused >/dev/null
lake env lean --run "$src/Emit.lean" "$d"
sed '/^int main(/,$d' "$src/bench.cpp" > "$d/driver.hpp"
mkdir "$d/band"
for version in normal shortened; do
  flags=()
  if [[ $version == shortened ]]; then
    flags=(-DSHORT_EDGE)
    sed '/hi = min(n,max(previous,p+64+right));/a\      if (p+63==r) --hi;' "$src/band/interval.hpp" > "$d/band/interval.hpp"
    grep -q 'p+63==r' "$d/band/interval.hpp"
  fi
  g++ -std=c++20 -O3 -mavx2 -mpopcnt -I"$d" -I"$src" "${flags[@]}" -Wl,-z,noexecstack \
    "$src/frontier/witness.cpp" "$src/matrix/scalar.s" \
    "$d"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/check"
  echo "$version"
  "$d/check"
done
