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
(cd "$src/../.." && lake build FormLang.Architecture.BootDispatch >/dev/null && lake env lean --run scripts/formboot/Dispatch.lean "$build/dispatch.o")
bash "$src/qemu.sh" "$build"
