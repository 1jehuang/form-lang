#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "$PWD/scripts/kproc/.build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
lib=$PWD/.lake/build/lib/lean
export TMPDIR=$work LEAN_PATH=$work:$lib
# Overlay cached dependencies without rebuilding or writing shared files.
mkdir -p "$work/FormLang/Sys" "$work/reference"
for f in "$lib"/FormLang/* "$lib"/FormLang/Sys/*; do
  case ${f##*/} in Sys|KProcess.*) continue;; esac
  ln -s "$f" "$work/${f#"$lib/"}"
done
lean -o "$work/FormLang/Sys/KProcess.olean" FormLang/Sys/KProcess.lean
lean scripts/kproc/Audit.lean | tee "$work/audit"
grep 'depends on axioms:' "$work/audit" | sed 's/.*depends on axioms: //' | sort -u > "$work/deps"
printf '%s\n' '[propext, Classical.choice, Quot.sound]' | cmp - "$work/deps"
lean --run scripts/kproc/Emit.lean "$work/reference"
python3 -B scripts/kproc/objects.py "$work"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,--section-start=.arena=0x10000000 \
  scripts/kproc/native.c "$work"/*.o -o "$work/test"
ulimit -c 0
timeout 15 "$work/test"
