#!/usr/bin/env bash
# Run pinned screen on an idle AVX2 CPU with user-space PMU access.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
root=$(git -C "$here" rev-parse --show-toplevel)
if (( $# == 0 )); then echo 'usage: taskset -c CORE weighted/run.sh WORDS [LEGACY ...]' >&2; exit 2; fi
export PATH="$HOME/.elan/bin:$PATH"
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/lev-weighted.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Capture driver and emitter sources at the same revision. Avoid changes to
# the working tree or sharing modified runtime code with the control.
git -C "$root" archive def5ee3 -- experiments/levenshtein FormLang/Experiments/{Levenshtein,MyersSimd,MyersFused}.lean | tar -x -C "$d"
(
  cd "$root"
  lake build FormLang.Asm FormLang.Sys.Core FormLang.Backend.X64 >/dev/null
  for dep in .lake/build/lib/lean/FormLang/*; do
    if [[ ${dep##*/} != Experiments ]]; then ln -s "$root/$dep" "$d/FormLang/"; fi
  done
  export LEAN_PATH="$d"
  cd "$d"
  for mod in Levenshtein MyersSimd MyersFused; do
    lean -o "FormLang/Experiments/$mod.olean" "FormLang/Experiments/$mod.lean"
  done
  lean --run experiments/levenshtein/Emit.lean .
)
"$here/build.sh" "$d" calibrate
"$d/calibrate" | python3 "$here/fit.py"
python3 "$here/probe.py" "$d" "$@"
