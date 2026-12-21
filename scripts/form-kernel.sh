#!/usr/bin/env bash
# Standalone Form kernel gate. No Rust, Cargo or sibling checkout required.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/form-kernel.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
scripts/rv64-qemu.sh "$out/rv64"
for m in KernelAccept KernelAcceptBin KernelAcceptBinEq KernelCompiler KernelProbe; do ./form --check "FormLang/$m.form" >/dev/null; done
for m in ArchCounterexample NatKAccess NatKAccessReset NatKTrace NatKTraceSession NatKTraceTotal KWake X64CarveObj X64CarveRun X64CarveSysv X64CarveDecoded KAdmissionSafe KAdmissionObj KBootPagesExact ArchPairedBlock ArchPairedImage ArchPairedGen ArchPairedAbi ArchPairedEmit ArchPairedRegD ArchPairedRegI ArchPairedRegR ArchPairedRegA ArchPairedProc; do ./form --check "FormLang/$m.form" >/dev/null; done
lake build FormLang.Backend.X64DispatchPlans >/dev/null
python3 scripts/formrace/audit.py
scripts/bootstrap.sh "$out/compiler"
bash scripts/formrace/handler.sh "$out"
# KernelProbe.kp_run: accepted bytes run Lean's 36 translated calls exactly.
python3 -B scripts/kernel_compiler_gate.py check "$out/handler.bin"
head -c -1 "$out/handler.bin" > "$out/truncated.bin"
if python3 -B scripts/kernel_compiler_gate.py check "$out/truncated.bin" >"$out/control" 2>&1; then
    echo 'truncated handler accepted' >&2; exit 1
fi
grep -q 'rejected by Form' "$out/control"
python3 -B scripts/kernel/objects.py "$out" Carve
cc -shared -nostdlib -o "$out/carve.so" "$out/carve.o"
python3 scripts/formrace/carve.py "$out/carve.so"
scripts/form-boot-x64.sh "$out/carve.o"
python3 scripts/formrace/score.py
