#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kreset.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build FormLang.Backend.X64Scrub FormLang.Sys.KGuest >"$out/build.log" || {
  cat "$out/build.log" >&2
  exit 1
}
lake env lean scripts/kreset/check.lean
# Use the same checked Form source as the service, not a second implementation of reset.
python3 -B scripts/kernel/objects.py "$out" Reset
cc -std=c11 -O2 -Wall -Wextra -Werror -Wl,-z,noexecstack \
  scripts/kreset/native.c "$out/reset.o" -o "$out/check"
timeout 30s "$out/check"
