#!/usr/bin/env bash
# form_invoke gate without Lean: Form checks invoke_bytes (encodeAll ivProg =
# brok invokeBytes, FormLang/X64InvokeBytes.form), the reference text and
# instruction boundaries are read from that proof, and linked.py compares
# them with the form_invoke symbol of the linked image.
set -euo pipefail
cd "$(dirname "$0")/../.."
log=$(./form --check FormLang/X64InvokeBytes.form)
if grep -q 'failed\|unknown' <<<"$log" || ! grep -qx 'checked invoke_bytes by term' <<<"$log"; then
  grep -v '^checked ' <<<"$log" >&2 || true
  echo 'kinvoke: invoke_bytes not proved' >&2
  exit 1
fi
d=$(mktemp -d "${TMPDIR:-/tmp}/kinvoke.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
python3 -B scripts/kinvoke/invoke_ref.py "$d"
LC_ALL=C python3 scripts/kinvoke/linked.py "$d/expected" "${1:-.lake/serverless/paired.elf}"
