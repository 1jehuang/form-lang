#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $(uname -m) == x86_64 ]]
lake build FormLang.Sys.KAdmissionX64
lake env lean --run scripts/kadmission.lean
out=$(mktemp -d scripts/kadmission/check.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
lake env lean --run scripts/kadmission/emit.lean "$out" 0 12345 65535
if lake env lean --run scripts/kadmission/emit.lean "$out" 65536 >"$out/error" 2>&1; then
  echo 'accepted invalid tenant' >&2
  exit 1
fi
grep -q 'tenant out of range' "$out/error"
cc -nostdlib -shared -Wl,-z,noexecstack,-z,defs -o "$out/test.so" "$out"/*.o
python3 scripts/kadmission/native.py "$out/test.so"
