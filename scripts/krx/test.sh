#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=$(mktemp -d "$PWD/scripts/krx/.build.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
cp -as "$PWD/.lake/build/lib/lean/FormLang" "$d/"
rm -f "$d/FormLang/Sys/KSerialRx.olean"
lake env lean -o "$d/FormLang/Sys/KSerialRx.olean" FormLang/Sys/KSerialRx.lean
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean --run scripts/krx/Test.lean "$1"' _ "$d"
python3 scripts/krx/test.py "$d"
