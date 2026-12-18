#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build FormLang.Backend.X64Invoke FormLang.Sys.KScrub >/dev/null
d=$(mktemp -d .lake/kinvoke.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
# Compile the independent reference emitter as an importable module. This keeps
# serverless.sh usable from a clean checkout without a new build prerequisite.
mkdir -p "$d/scripts/serverless"
lake env lean -o "$d/scripts/serverless/emit.olean" scripts/serverless/emit.lean
# Lake now builds scripts.kpages.Check. Put this ephemeral scripts/ tree
# first *after* Lake sets LEAN_PATH or the reference emitter is shadowed.
KINVOKE_BYTES="$d/expected" lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean scripts/kinvoke/Bytes.lean' _ "$PWD/$d"
python3 -B scripts/kernel/objects.py "$d" Invoke
objcopy -O binary -j .text "$d/invoke.o" "$d/emitted"
cmp "$d/expected" "$d/emitted"
LC_ALL=C python3 scripts/kinvoke/linked.py "$d/expected" "${1:-.lake/serverless/paired.elf}"
