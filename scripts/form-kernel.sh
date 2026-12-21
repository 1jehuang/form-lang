#!/usr/bin/env bash
# Standalone Form kernel gate. No Rust, Cargo or sibling checkout required.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-kernel.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
scripts/rv64-qemu.sh "$out/rv64"
for m in KernelAccept KernelAcceptBin KernelAcceptBinEq KernelCompiler; do ./form --check "FormLang/$m.form" >/dev/null; done
lake build FormLang.Architecture.PairedImage FormLang.Architecture.Counterexample FormLang.Backend.X64DispatchPlans FormLang.Sys.KCarveX64 FormLang.Sys.KAccess FormLang.Sys.KTrace FormLang.Sys.KAdmissionX64 FormLang.Sys.KBootPages FormLang.Sys.KWake >/dev/null
python3 scripts/formrace/audit.py
scripts/bootstrap.sh "$out/compiler"
bash scripts/formrace/handler.sh "$out"
lake env lean --run scripts/formrace/Handler.lean check "$out/handler.bin"
head -c -1 "$out/handler.bin" > "$out/truncated.bin"
if lake env lean --run scripts/formrace/Handler.lean check "$out/truncated.bin" >"$out/control" 2>&1; then
    echo 'truncated handler accepted' >&2; exit 1
fi
grep -q 'handler byte mismatch' "$out/control"
python3 -B scripts/kernel/objects.py "$out" Carve
cc -shared -nostdlib -o "$out/carve.so" "$out/carve.o"
python3 scripts/formrace/carve.py "$out/carve.so"
scripts/form-boot-x64.sh "$out/carve.o"
python3 scripts/formrace/score.py
