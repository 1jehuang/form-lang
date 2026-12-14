#!/usr/bin/env bash
set -euo pipefail
export PATH="$PATH:$HOME/.elan/bin"
cd "$(dirname "$0")/../../.."
out=.lake/utf8/parallel
mkdir -p "$out"
for f in simdutf.cpp simdutf.h; do
  if [[ ! -f .lake/utf8/$f ]]; then
    curl -fLsS "https://github.com/simdutf/simdutf/releases/download/v9.5.1/$f" -o "$out/$f.part"
    mv "$out/$f.part" ".lake/utf8/$f"
  fi
done
# Share the pinned dependency cache, not generated kernels or benchmark objects.
(cd .lake/utf8 && sha256sum -c <<'HASH'
7d85198adcad139ff51a33ebb8b748e398625435a9408f461bec30bccbbd4a3d  simdutf.cpp
c94903634705d731750963e163ff9a5306693c06a0db34c3d9a713167f399dbf  simdutf.h
HASH
)
lake build FormLang.Experiments.Levenshtein FormLang.Experiments.Utf8Lookup FormLang.Experiments.Utf8Spec
scripts/check-proof.py FormLang/Experiments/Utf8Split.lean
lake env lean --run FormLang/Experiments/Utf8.lean > "$out/kernel.s"
flags=(-O3 -std=c++20 -march=native -iquote .lake/utf8)
g++ "${flags[@]}" -c .lake/utf8/simdutf.cpp -o "$out/simdutf.o"
g++ "${flags[@]}" -fopenmp experiments/utf8/parallel/bench.cpp "$out/kernel.s" "$out/simdutf.o" -o "$out/bench"
OMP_PROC_BIND=close OMP_PLACES=cores "$out/bench" "$@"
