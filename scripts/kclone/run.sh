#!/usr/bin/env bash
# Form-only KClone gate: references are Form-evaluated (scripts/kclone/reference.py
# over KCloneEmit, proved by kce_img_clone), no Lean or lake.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-$PWD/scripts/kclone}/kclone.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
./form --check FormLang/KCloneEmit.form >/dev/null
mkdir "$work/reference"
emit=(python3 -B scripts/kclone/reference.py "$work/reference")
if [[ $# == 0 ]]; then
  args=(268439552 16384 test)
else
  [[ $# == 3 ]] || { echo 'usage: run.sh [DIR GP WORDS]' >&2; exit 2; }
  args=("$2" "$3")
fi
"${emit[@]}" "${args[@]}"
python3 -B scripts/kclone/objects.py "$work" "${args[@]}"
if [[ $# != 0 ]]; then
  cp -- "$work/form_kclone.o" "$1/form_kclone.o"
  exit
fi
if "${emit[@]}" 18446744073709551608 2 2>"$work/error"; then
  echo 'wrapping GP accepted' >&2; exit 1
fi
grep -q 'wrapping arena' "$work/error"
cc -std=c11 -Wall -Wextra -Werror -O2 -no-pie -Wl,--section-start=.arena=0x10000000 \
  scripts/kclone/native.c "$work"/*.o -o "$work/test"
ulimit -c 0
timeout 20 "$work/test"
