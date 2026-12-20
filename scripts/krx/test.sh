#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/krx.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
scripts/kserial/build.sh "$d" tx
scripts/kserial/build.sh "$d" rx
python3 scripts/krx/test.py "$d"
# test.py leaves the injected line-error image in the private directory.
python3 -B scripts/krx/image.py --selftest
if python3 -B scripts/krx/image.py "$d/rx.bin" >"$d/refusal" 2>&1 ||
    ! grep -Fq 'Form RX image differs from KSerialRx kr_image' "$d/refusal"; then
    cat "$d/refusal" >&2
    echo 'expected RX image mismatch for the line-error mutant' >&2
    exit 1
fi
echo 'PASS: Form RX oracle rejected the injected line error'
