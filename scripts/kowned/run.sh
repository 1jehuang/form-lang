#!/usr/bin/env bash
# Form-only KOwnedMap gate: the theorems (former Lean #print axioms audit) are
# checked in Form, references are Form-evaluated (scripts/kowned/reference.py
# over KOwnedMapEmit, proved by kme_img_{p,d}). No Lean or lake.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-$PWD/scripts/kowned}/kowned.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
for m in KOwnedMap KOwnedMapSafe KOwnedMapGuard KOwnedMapEmit; do
  ./form --check "FormLang/$m.form" >/dev/null
done
mkdir "$work/reference"
python3 -B scripts/kowned/reference.py "$work/reference"
python3 -B scripts/kowned/objects.py "$work"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,--section-start=.arena=0x10000000 \
  scripts/kowned/native.c "$work"/*.o -o "$work/test"
ulimit -c 0
timeout 15 "$work/test"
