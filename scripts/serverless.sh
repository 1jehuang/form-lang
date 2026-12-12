#!/usr/bin/env bash
# Build and check the host invocation adapter. Does not publish or start a listener.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/serverless
d=$(mktemp -d .lake/serverless/check.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Sys.KGuest FormLang.Sys.KScrub FormLang.Sys.KService FormLang.Backend.X64 >/dev/null
lake env lean --run scripts/serverless/emit.lean "$d"
cc -nostdlib -shared -Wl,-z,noexecstack,-z,relro,-z,now -o "$d/form.so" "$d/invoke.o" "$d/reset.o"
timeout 30s python3 scripts/serverless/check.py "$d/form.so"
mv "$d/form.so" .lake/serverless/form.so
