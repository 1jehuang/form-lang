#!/usr/bin/env bash
# Execute the self-hosted compiler, then certify that exact handler output.
set -euo pipefail
cd "$(dirname "$0")/.."
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kernel-compiler.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Architecture.KernelCompiler
scripts/bootstrap.sh "$d/compiler"
lake env lean --run scripts/KernelCompilerGate.lean source "$d/handler.txt"
# The generated raw handler is checked against its Lean model immediately below.
scripts/compile-image.sh --unverified "$d/handler.txt" "$d/handler.bin" "$d/compiler/native3.elf"
python3 scripts/bootstrap-rebuild.py --text "$d/compiler/compiler3.bin" "$d/handler.txt" "$d/legacy.bin"
cmp "$d/handler.bin" "$d/legacy.bin"
lake env lean --run scripts/KernelCompilerGate.lean check "$d/handler.bin"
lake env lean --run scripts/KernelCompilerGate.lean test
