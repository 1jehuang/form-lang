#!/usr/bin/env bash
# Reconstruct the prior release, not an approximation of the old schedule.
set -euo pipefail
export PATH="$PATH:$HOME/.elan/bin"
cd "$(dirname "$0")/../../.."
root=$PWD
out=.lake/utf8/tuning
mkdir -p "$out"
if [[ ! -f .lake/utf8/simdutf.o ]]; then experiments/utf8/run.sh; fi
lake build FormLang.Experiments.Levenshtein FormLang.Experiments.Utf8Lookup
git show 16390c5:FormLang/Experiments/Utf8.lean > "$out/Before.lean"
lake env lean --run "$out/Before.lean" > "$out/before.s"
sed 's/form_utf8/before_utf8/g' "$out/before.s" > "$out/prior.s"
# Exercise plain AVX2 alongside native target on every differential check.
lake env lean --run FormLang/Experiments/Utf8.lean 1 1 | sed 's/form_utf8/standard_utf8/g' > "$out/single.s"
experiments/utf8/emit.sh > "$out/current.s"
g++ -O3 -std=c++20 -march=native -iquote .lake/utf8 -c experiments/utf8/tuning/compare.cpp -o "$out/cmp.o"
cd "$out"
ln -sf ../simdutf.o simdutf.o
gcc -c prior.s single.s
g++ current.s cmp.o prior.o single.o simdutf.o -o compare
taskset -c "${CPU:-3}" ./compare
if [[ ${1:-} == --search ]]; then
  grep -qw gfni /proc/cpuinfo || { echo 'Search needs GFNI' >&2; exit 1; }
  python3 "$root/experiments/utf8/tuning/carry.py"
  python3 "$root/experiments/utf8/tuning/search.py"
  sed 's/form_utf8/before_utf8/g' current.s > control.s
  gcc -c control.s
  uv run --script "$root/experiments/utf8/tuning/schedules.py"
fi
