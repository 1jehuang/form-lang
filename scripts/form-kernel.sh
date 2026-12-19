#!/usr/bin/env bash
# Standalone Form kernel gate. No Rust, Cargo or sibling checkout required.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-kernel.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
scripts/rv64-qemu.sh "$out/rv64"
lake build FormLang.Sys.KImage FormLang.Architecture.PairedImage FormLang.Architecture.Counterexample FormLang.Backend.X64DispatchPlans FormLang.Sys.KCarveX64 FormLang.Sys.KAccess FormLang.Sys.KTrace FormLang.Sys.KAdmissionX64 FormLang.Sys.KBootPages FormLang.Sys.KWake >/dev/null
python3 scripts/formrace/audit.py
scripts/bootstrap.sh "$out/compiler"
lake env lean --run scripts/formrace/Handler.lean source "$out/handler.txt"
# The generated raw handler is checked against its Lean model immediately below.
scripts/compile-image.sh --unverified "$out/handler.txt" "$out/handler.bin" "$out/compiler/native3.elf"
lake env lean --run scripts/formrace/Handler.lean check "$out/handler.bin"
head -c -1 "$out/handler.bin" > "$out/truncated.bin"
if lake env lean --run scripts/formrace/Handler.lean check "$out/truncated.bin" >"$out/control" 2>&1; then
    echo 'truncated handler accepted' >&2; exit 1
fi
grep -q 'handler byte mismatch' "$out/control"
lake env lean --run scripts/formrace/emit.lean "$out/form_carve.o"
cc -shared -nostdlib -o "$out/carve.so" "$out/form_carve.o"
python3 scripts/formrace/carve.py "$out/carve.so"
scripts/form-boot-x64.sh "$out/form_carve.o"
python3 scripts/formrace/score.py
