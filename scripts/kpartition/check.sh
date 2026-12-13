#!/usr/bin/env bash
# Offline overlay. Never overwrite shared build artifacts.
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$PWD/.lake/build/lib/lean
test -f "$lib/FormLang/Sys/ByteMem.olean"
d=$(mktemp -d scripts/kpartition/.check.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
export TMPDIR=$PWD/$d LEAN_PATH=$PWD/$d:$lib
mkdir -p "$d/FormLang/Sys"
for f in "$lib"/FormLang/* "$lib"/FormLang/Sys/*; do
  case ${f##*/} in Sys|KPacket.*|KPartition.*) continue;; esac
  ln -s "$f" "$d/${f#"$lib/"}"
done
for mod in KPacket KPartition; do
  lean -o "$d/FormLang/Sys/$mod.olean" "FormLang/Sys/$mod.lean"
done
lean --run scripts/kpartition/Test.lean | tee "$d/results"
if grep -E 'sorryAx|native_decide|ofReduceBool' "$d/results"; then exit 1; fi
