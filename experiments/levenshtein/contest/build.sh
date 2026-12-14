#!/bin/bash
set -euo pipefail
out=${1:-solution}
cd "$(dirname "$0")/../../.."
lake build FormLang.Experiments.LevContestIO FormLang.Experiments.LevContestKernel >/dev/null
lake env lean --run experiments/levenshtein/contest/Emit.lean > "$out.s"
gcc -nostdlib -static -Wl,--build-id=none -o "$out" "$out.s"
