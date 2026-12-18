#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$PWD/.lake/build/lib/lean
work=$(mktemp -d "$PWD/scripts/kowned/.build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR=$work LEAN_PATH=$work:$lib
# Local overlay, including a fresh check of the actual KMap source.
mkdir -p "$work/FormLang/Sys" "$work/reference"
for f in "$lib"/FormLang/* "$lib"/FormLang/Sys/*; do
  case ${f##*/} in Sys|KMap.*|KOwnedMap.*) continue;; esac
  ln -s "$f" "$work/${f#"$lib/"}"
done
for mod in KMap KOwnedMap; do
  lean -o "$work/FormLang/Sys/$mod.olean" "FormLang/Sys/$mod.lean"
done
lean --run scripts/kowned/Emit.lean "$work/reference" | tee "$work/audit"
if grep 'depends on axioms' "$work/audit" | sed -E 's/.*\[//;s/propext|Quot.sound|Classical.choice|[], ]//g' | grep -q .; then
  echo 'unexpected proof dependency' >&2
  exit 1
fi
python3 -B scripts/kowned/objects.py "$work"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,--section-start=.arena=0x10000000 \
  scripts/kowned/native.c "$work"/*.o -o "$work/test"
ulimit -c 0
timeout 15 "$work/test"
