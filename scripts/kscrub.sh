#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kscrub.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build FormLang.Sys.KScrub FormLang.Backend.X64 >/dev/null
for gp in 0 4096; do
  mkdir -p "$out/$gp/reference"
  lake env lean --run scripts/kscrub/emit.lean "$out/$gp/reference/kernel.o" "$gp"
  PYTHONPATH=scripts python3 -B - "$out/$gp" "$gp" <<'PY'
from pathlib import Path
import sys
from form_objects import checked_object
from kernel_artifacts import check_artifacts

directory = Path(sys.argv[1])
source = Path('FormLang/KernelReset.form')
checked_object(directory, 'form_scrub', source, base=int(sys.argv[2]), name='kernel')
check_artifacts(directory, {'reset': source})
PY
  objcopy -O binary --only-section=.text "$out/$gp/kernel.o" "$out/text"
  cc -shared -nostdlib -Wl,-z,noexecstack -o "$out/kernel.so" "$out/$gp/kernel.o"
  timeout 30s python3 scripts/kscrub/native.py "$out" "$gp"
done
