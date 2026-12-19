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
# Only the raw guest projection lacks a proof section. Require its exact
# Lean-checked ISA before using it as the specification for the host build.
scripts/compile-image.sh --unverified "$d/handler.txt" "$d/guest.bin" "$d/compiler/native3.elf"
"${gate[@]}" check "$d/guest.bin"
python3 -B - "$src" "$d" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, 'scripts')
from form_objects import with_image_claim

source, directory = map(Path, sys.argv[1:])
text = with_image_claim(source.read_text('ascii'), (directory / 'guest.bin').read_bytes())
with (directory / 'handler.form').open('x', encoding='ascii') as out:
    out.write(text)
PY
./form --kind form --reference "$d/guest.bin" "$d/handler.form" "$d/handler.bin"
python3 -B scripts/bootstrap-rebuild.py --text "$d/compiler/compiler3.bin" "$d/handler.txt" "$d/legacy.bin"
cmp "$d/handler.bin" "$d/legacy.bin"
"${gate[@]}" check "$d/handler.bin"
"${gate[@]}" test
