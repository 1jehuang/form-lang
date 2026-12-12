#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kscrub.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build FormLang.Sys.KScrub FormLang.Backend.X64 >/dev/null
for gp in 0 4096; do
  lake env lean --run scripts/kscrub/emit.lean "$out/kernel.o" "$gp"
  objcopy -O binary --only-section=.text "$out/kernel.o" "$out/text"
  cc -shared -nostdlib -Wl,-z,noexecstack -o "$out/kernel.so" "$out/kernel.o"
  timeout 30s python3 scripts/kscrub/native.py "$out" "$gp"
done
