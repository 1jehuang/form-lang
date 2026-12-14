#!/bin/bash
set -euo pipefail
out=$(realpath -m "${1:-solution}")
cd "$(dirname "$0")/../../.."
lake build FormLang.Experiments.Levenshtein >/dev/null
# One source file for review. The Form x86! macro is the only library dependency.
{
  echo 'import FormLang.Experiments.Levenshtein'
  echo '-- Form x86! / Linux x86-64 BMI1 + POPCNT. From a built FormLang checkout:'
  echo '-- lake env lean --run solution.lean > solution.s'
  echo '-- gcc -nostdlib -static -Wl,--build-id=none -o solution solution.s'
  sed '/^import /d' FormLang/Experiments/LevContest{IO,Kernel}.lean experiments/levenshtein/contest/Emit.lean
} > "$out.lean"
lake env lean --run "$out.lean" > "$out.s"
gcc -nostdlib -static -Wl,--build-id=none -o "$out" "$out.s"
