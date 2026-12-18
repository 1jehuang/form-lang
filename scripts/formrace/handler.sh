#!/usr/bin/env bash
# Caller supplies a fresh private work directory with the bootstrap results.
set -euo pipefail
cd "$(dirname "$0")/../.."
d=${1:?missing work directory}
src=scripts/formrace/handler.form
gate=(lake env lean --run scripts/KernelCompilerGate.lean)
sha256sum --check --status bootstrap/form.sha256
# The raw guest frontends predate module comments. Check this projection
# against the independently defined statement, then compare both compilers
# to the normal host output from the complete module.
sed '/^#/d' "$src" > "$d/handler.txt"
"${gate[@]}" source "$d/handler.txt"
./form --kind form "$src" "$d/handler.bin"
scripts/compile-image.sh "$d/handler.txt" "$d/guest.bin" "$d/compiler/native3.elf"
cmp "$d/handler.bin" "$d/guest.bin"
python3 -B scripts/bootstrap-rebuild.py --text "$d/compiler/compiler3.bin" "$d/handler.txt" "$d/legacy.bin"
cmp "$d/handler.bin" "$d/legacy.bin"
"${gate[@]}" check "$d/handler.bin"
"${gate[@]}" test
