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
lake build FormLang.Experiments.Levenshtein
lake env lean --run FormLang/Experiments/Utf8.lean > "$out/kernel.s"
flags=(-O3 -std=c++20 -march=native -I"$out")
g++ "${flags[@]}" experiments/utf8/bench.cpp "$out/kernel.s" "$out/simdutf.cpp" -o "$out/bench"
taskset -c "${CPU:-3}" "$out/bench"
