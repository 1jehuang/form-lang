#!/usr/bin/env bash
# Stage-2 bootstrap check: the seed (stage 0 build of front ⨾ stage1) compiles
# stage 1's own source text on QEMU RV64; the output must be byte-identical to
# assemble (compile stage1). Also re-runs the Lean `exec` interpreter check and
# confirms the committed seed/source are up to date.
set -euo pipefail
cd "$(dirname "$0")/.."
O=${1:-${TMPDIR:-/tmp}/formlang-bootstrap}
lake build bootstrap >/dev/null 2>&1
lake exe bootstrap "$O"                     # exec interpreter fixpoint check
cmp bootstrap/seed.elf "$O/seed.elf" && cmp bootstrap/stage1.txt "$O/stage1.txt" \
  || { echo "committed bootstrap/ is stale: cp $O/{seed.elf,stage1.txt} bootstrap/"; exit 1; }
scripts/compile-image.sh bootstrap/stage1.txt "$O/stage2.bin"
if cmp "$O/stage2.bin" "$O/expected.bin"; then
  echo "bootstrap: stage1(stage1.txt) on RV64 == assemble(compile stage1), byte-identical ($(stat -c%s "$O/expected.bin") bytes)"
else echo "bootstrap: MISMATCH"; exit 1; fi
