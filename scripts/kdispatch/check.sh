#!/usr/bin/env bash
# form_dispatch byte gate without Lean: X64DispatchBytes.form is regenerated
# (must be current), Form checks disp_bytes (encodeAll dispProg = brok
# dispatchBytes) and a one-byte mutant of dispatchBytes must be rejected.
set -euo pipefail
cd "$(dirname "$0")/../.."
d=$(mktemp -d "${TMPDIR:-/tmp}/kdispatch.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
python3 -B scripts/kdispatch/dispbytes.py "$d/X64DispatchBytes.form"
cmp -s "$d/X64DispatchBytes.form" FormLang/X64DispatchBytes.form || { echo 'kdispatch: X64DispatchBytes.form is stale' >&2; exit 1; }
log=$(./form --check FormLang/X64DispatchBytes.form)
if grep -q 'failed\|unknown' <<<"$log" || ! grep -qx 'checked disp_bytes by term' <<<"$log"; then
  grep -v '^checked ' <<<"$log" >&2 || true
  echo 'kdispatch: disp_bytes not proved' >&2
  exit 1
fi
# Mutant: the jz rel32 displacement 0x0c becomes 0x0d in the expected bytes.
cp FormLang/*.form "$d/"
from='(bscons (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 nz))))))))'
[[ $(grep -Fo "$from" "$d/X64DispatchExpected.form" | wc -l) == 1 ]]
sed -i 's/(bscons (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 nz))))))))/(bscons (n1 (n0 (n1 (n1 (n0 (n0 (n0 (n0 nz))))))))/' "$d/X64DispatchExpected.form"
if ./form --check "$d/X64DispatchBytes.form" >"$d/log" 2>&1; then echo 'kdispatch: byte mutant accepted' >&2; exit 1; fi
grep -q 'failed type checking' "$d/log" || { cat "$d/log" >&2; exit 1; }
echo 'kdispatch: disp_bytes proved, byte mutant rejected'
