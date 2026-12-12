#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build FormLang.Backend.X64Invoke FormLang.Sys.KScrub >/dev/null
d=$(mktemp -d .lake/kinvoke.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
# Compile the unchanged production script as an importable module. This keeps
# serverless.sh usable from a clean checkout without a new build prerequisite.
mkdir -p "$d/scripts/serverless"
lake env lean -o "$d/scripts/serverless/emit.olean" scripts/serverless/emit.lean
LEAN_PATH="$PWD/$d${LEAN_PATH:+:$LEAN_PATH}" KINVOKE_BYTES="$d/expected" lake env lean scripts/kinvoke/Bytes.lean
lake env lean --run scripts/serverless/emit.lean "$d"
objcopy -O binary -j .text "$d/invoke.o" "$d/emitted"
cmp "$d/expected" "$d/emitted"
LC_ALL=C python3 scripts/kinvoke/linked.py "$d/expected" "${1:-.lake/serverless/paired.elf}"
