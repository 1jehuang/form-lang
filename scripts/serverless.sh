#!/usr/bin/env bash
# Build and check the host invocation adapter. Does not publish or start a listener.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/serverless
d=$(mktemp -d .lake/serverless/check.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
lake build formcheck FormLang.Backend.X64PairedService FormLang.Architecture.PairedImage FormLang.Sys.KTrace FormLang.Sys.KAdmissionX64 FormLang.Sys.KScrub FormLang.Sys.KService FormLang.Backend.X64 >/dev/null
lake env lean --run scripts/serverless/emit.lean "$d"
cc -nostdlib -shared -Wl,-z,noexecstack,-z,relro,-z,now -o "$d/form.so" "$d/invoke.o" "$d/reset.o"
timeout 30s python3 scripts/serverless/check.py "$d/form.so"
# Use the same privilege-transition and dispatch implementation as the fault
# gate, substituting the wordcode workload for the allocator test fixture.
root=$PWD
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o"
lake env lean --run scripts/kadmission/emit.lean "$d" 0 1
cp scripts/serverless/lifecycle.inc "$d/"
cp scripts/serverless/payload.inc "$d/fixture.inc"
cp "$d/invoke.o" "$d/payload.o"
(
  cd "$d"
  as --64 --defsym SERVICE=1 -I "$root/scripts/formboot" -o boot.o "$root/scripts/formboot/boot.S"
  ld -m elf_x86_64 -z max-page-size=4096 -T "$root/scripts/formboot/kernel.ld" \
      -o kernel boot.o dispatch.o reset.o payload.o kadmission_*_0_*.o
  objcopy -O elf32-i386 kernel paired.elf
)
python3 scripts/serverless/paired.py --image "$d/paired.elf" --check
mv "$d/paired.elf" .lake/serverless/paired.elf
mv "$d/form.so" .lake/serverless/form.so
