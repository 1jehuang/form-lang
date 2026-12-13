#!/usr/bin/env bash
# Concrete linked-image checks and model refinement roots, not full M2 release.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: check-boot-refinement.sh [artifact-directory]' >&2; exit 2; fi
out=${1:-$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/boot-refinement.XXXXXXXX")}
mkdir -p -- "$out"
# A fresh paired image is mandatory. Never silently test a stale local ELF.
lake build FormLang.Architecture.BootCacheLive FormLang.Architecture.BootByteWalk \
    FormLang.Architecture.BootResumeMemory \
    FormLang.Architecture.BootGuestReturn FormLang.Backend.X64CarveLow \
    FormLang.Backend.X64Trap
scripts/serverless.sh
python3 scripts/kpages/inventory.py .lake/serverless/paired.elf
python3 scripts/kpages/test.py .lake/serverless/paired.elf
lake env lean --run scripts/BootCacheLive.lean .lake/serverless/paired.elf
lake env lean --run scripts/BootCacheWalk.lean .lake/serverless/paired.elf
lake env lean --run scripts/BootCacheData.lean .lake/serverless/paired.elf
lake env lean --run scripts/BootNativeExecution.lean .lake/serverless/paired.elf
lake env lean scripts/CarveLow.lean
lake env lean --run scripts/X64Trap.lean "$out/trap"
printf 'PASS: linked body, normalized cache and finite progress development checks; artifacts: %s\n' "$out"
