#!/usr/bin/env bash
# Differential check of the SDM decoder `X64.dec` (the trusted reading of the encoding
# that `X64Enc.encodeAll_dec` is proved against) against GNU objdump.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
O=${1:-${TMPDIR:-/tmp}/formlang-x64dec}
mkdir -p "$O"
cd "$ROOT"
lake build FormLang.Backend.X64Enc >/dev/null
# Run inside the pinned project even when the output lives outside it.
lake env lean --run scripts/x64/dec_check.lean "$O"
objdump -D -b binary -m i386:x86-64 -M intel "$O/blob.bin" \
  | awk -F'\t' '/^ *[0-9a-f]+:\t/ && NF >= 3 { print $3 }' \
  | sed -e 's/  */ /g' -e 's/ *$//' -e 's/^rex //' > "$O/got.txt"
if diff -u "$O/expect.txt" "$O/got.txt" > "$O/diff.txt"; then
  echo "dec agrees with objdump on $(wc -l < "$O/expect.txt") instructions"
else
  head -40 "$O/diff.txt"; echo "dec disagrees with objdump" >&2; exit 1
fi
