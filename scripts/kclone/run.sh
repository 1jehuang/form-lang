#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$PWD/.lake/build/lib/lean
work=$(mktemp -d "$PWD/scripts/kclone/.build.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR=$work LEAN_PATH=$work:$lib
# Overlay imports without writing to the shared Lake tree.
mkdir -p "$work/FormLang/Sys"
for f in "$lib"/FormLang/* "$lib"/FormLang/Sys/*; do
  case ${f##*/} in Sys|KClone.*) continue;; esac
  ln -s "$f" "$work/${f#"$lib/"}"
done
lean -o "$work/FormLang/Sys/KClone.olean" FormLang/Sys/KClone.lean
emit=(lean --run scripts/kclone/emit.lean)
if [[ $# != 0 ]]; then
  [[ $# == 3 ]] || { echo 'usage: run.sh [DIR GP WORDS]' >&2; exit 2; }
  "${emit[@]}" "$@"
  exit
fi
"${emit[@]}" "$work" 268439552 16384 test
if "${emit[@]}" "$work" 18446744073709551608 2 2>"$work/error"; then
  echo 'wrapping GP accepted' >&2; exit 1
fi
grep -q 'wrapping arena' "$work/error"
cc -std=c11 -Wall -Wextra -Werror -O2 -no-pie -Wl,--section-start=.arena=0x10000000 \
  scripts/kclone/native.c "$work"/*.o -o "$work/test"
ulimit -c 0
timeout 20 "$work/test"
