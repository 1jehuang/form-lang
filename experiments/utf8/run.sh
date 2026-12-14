#!/usr/bin/env bash
set -euo pipefail
export PATH="$PATH:$HOME/.elan/bin"
cd "$(dirname "$0")/../.."
out=.lake/utf8
mkdir -p "$out"
for f in simdutf.cpp simdutf.h; do
  if [[ ! -f $out/$f ]]; then
    curl -fLsS "https://github.com/simdutf/simdutf/releases/download/v9.5.1/$f" -o "$out/$f.part"
    mv "$out/$f.part" "$out/$f"
  fi
done
(cd "$out" && sha256sum -c <<'HASH'
7d85198adcad139ff51a33ebb8b748e398625435a9408f461bec30bccbbd4a3d  simdutf.cpp
c94903634705d731750963e163ff9a5306693c06a0db34c3d9a713167f399dbf  simdutf.h
HASH
)
lake build FormLang.Experiments.Levenshtein FormLang.Experiments.Utf8Lookup
flags=(-O3 -std=c++20 -march=native -iquote "$out")
g++ "${flags[@]}" -c experiments/utf8/bench.cpp -o "$out/bench.o"
g++ "${flags[@]}" -c "$out/simdutf.cpp" -o "$out/simdutf.o"
# Standard uses the same algorithm with a single group and no unrolling.
lake env lean --run FormLang/Experiments/Utf8.lean 1 1 | sed 's/form_utf8/standard_utf8/g' > "$out/single.s"
measure() {
  lake env lean --run FormLang/Experiments/Utf8.lean "$@" > "$out/kernel.s"
  g++ "$out/bench.o" "$out/kernel.s" "$out/single.s" "$out/simdutf.o" -o "$out/bench"
  taskset -c "${CPU:-3}" "$out/bench"
}
if [[ ${1:-} == --search ]]; then
  for g in 2 3 4 6 8; do
    for u in 1 2 4 8; do
      echo "ASCII groups=$g Unicode unroll=$u"
      measure "$g" "$u"
    done
  done
fi
# Restore and report the default schedule even after the search.
measure
