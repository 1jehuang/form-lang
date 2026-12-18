#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ! -f $1 ]]; then
    echo "usage: $0 path/to/form_carve.o" >&2
    exit 2
fi
src=$(cd "$(dirname "$0")/formboot" && pwd)
build=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/formboot.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
cp -- "$1" "$build/payload.o"
(cd "$src/../.." && lake build FormLang.Architecture.BootDispatch FormLang.Backend.X64 >/dev/null && python3 -B scripts/kernel/objects.py "$build" Dispatch)
bash "$src/qemu.sh" "$build"
