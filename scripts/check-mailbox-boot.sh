#!/usr/bin/env bash
# Explicit offline QEMU pilot, never a replacement for a pinned SERVICE image.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
root=$PWD
src=$root/scripts/proof-witness/native
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/mail-boot.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lake build FormLang.Backend.X64 FormLang.Sys.KGuest FormLang.Sys.KScrub FormLang.Architecture.BootDispatch >/dev/null
lake env lean --run scripts/serverless/emit.lean "$d"
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o" >"$d/dispatch.log"
cd "$d"
cp "$src/fixture.inc" "$src/console.inc" .
cp invoke.o payload.o
as --64 --defsym SERVICE=1 -I "$root/scripts/formboot" -o entry.o "$root/scripts/formboot/boot.S"
for obj in mailbox boot_cases serial; do
    cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-stack-protector \
       -fno-pie -fno-asynchronous-unwind-tables -mno-red-zone -mgeneral-regs-only \
       -c "$src/$obj.c" -o "$obj.o"
done
objcopy --redefine-sym form_invoke=enter_guest mailbox.o
ld -r -z noexecstack -o boot.o entry.o mailbox.o boot_cases.o serial.o
ld -m elf_x86_64 -z max-page-size=4096 -z noexecstack -T "$root/scripts/formboot/kernel.ld" \
    -o kernel boot.o dispatch.o reset.o payload.o
objcopy -O elf32-i386 kernel pilot.elf
python3 -B "$root/scripts/proof-witness/serial_pilot.py" "$d/pilot.elf"
