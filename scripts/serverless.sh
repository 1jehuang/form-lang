#!/usr/bin/env bash
# Build and check the host invocation adapter. Does not publish or start a listener.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/serverless
d=$(mktemp -d .lake/serverless/check.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
lake build formcheck FormLang.Backend.X64GuestCall FormLang.Architecture.PairedImage FormLang.Sys.KTrace FormLang.Sys.KAdmissionX64 FormLang.Sys.KScrub FormLang.Sys.KService FormLang.Backend.X64 >/dev/null
python3 -B scripts/serverless/objects.py "$d"
cc -nostdlib -shared -Wl,-z,noexecstack,-z,relro,-z,now -o "$d/form.so" "$d/invoke.o" "$d/reset.o"
timeout 30s python3 scripts/serverless/check.py "$d/form.so"
python3 scripts/serverless/paired.py --image "$d/paired.elf" --check
mv "$d/paired.elf" .lake/serverless/paired.elf
mv "$d/form.so" .lake/serverless/form.so
