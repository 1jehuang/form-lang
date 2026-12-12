#!/usr/bin/env bash
# Standalone Form kernel gate. No Rust, Cargo or sibling checkout required.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-kernel.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
scripts/rv64-qemu.sh "$out/rv64"
lake build FormLang.Sys.KAccess FormLang.Sys.KTrace FormLang.Sys.KAdmissionX64 FormLang.Sys.KBootPages FormLang.Sys.KWake >/dev/null
python3 scripts/formrace/audit.py
lake env lean --run scripts/formrace/emit.lean "$out/form_carve.o"
cc -shared -nostdlib -o "$out/carve.so" "$out/form_carve.o"
python3 scripts/formrace/carve.py "$out/carve.so"
scripts/form-boot-x64.sh "$out/form_carve.o"
python3 scripts/formrace/score.py
