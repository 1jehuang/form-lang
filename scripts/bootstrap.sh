#!/usr/bin/env bash
# Check the stage-2 development image using only the shipped bootstrap inputs.
# --check-reference additionally regenerates all inputs with the Lean checker.
set -euo pipefail
cd "$(dirname "$0")/.."
reference=false
if [[ ${1:-} == --check-reference ]]; then reference=true; shift; fi
if (( $# > 1 )); then echo 'usage: bootstrap.sh [--check-reference] [output-directory]' >&2; exit 2; fi
if (( $# )); then O=$1; mkdir -p "$O"; else O=$(mktemp -d); trap 'rm -rf "$O"' EXIT; fi
scripts/compile-image.sh bootstrap/stage1.txt "$O/stage2.bin"
printf '%s  %s\n' "$(cat bootstrap/stage2.sha256)" "$O/stage2.bin" | sha256sum --check
if $reference; then
  # Generate in a fresh directory, never over the committed inputs.
  ref=$(mktemp -d "$O/reference.XXXXXXXX")
  lake exe bootstrap "$ref"
  lake env lean scripts/BootstrapAudit.lean
  cmp bootstrap/seed.elf "$ref/seed.elf"
  cmp bootstrap/stage1.txt "$ref/stage1.txt"
  cmp "$O/stage2.bin" "$ref/expected.bin"
fi
