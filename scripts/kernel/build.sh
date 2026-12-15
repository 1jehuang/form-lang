#!/usr/bin/env bash
# Development image only. Never regenerate a proof witness to make a build pass.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LC_ALL=C
root=$PWD
src=$root/scripts/kernel
mkdir -p .lake/serverless
d=$(mktemp -d "$root/.lake/serverless/resident.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^FormLang\./ {print $2}' \
    scripts/kernel/{Audit,Charges,Check,Invoice,Oracle,Ready}.lean scripts/formboot/Dispatch.lean scripts/serverless/emit.lean | sort -u)
# The reference publisher seals the exact project lakefile. Extend it only
# for this development target, retaining the normal build directory.
cat lakefile.toml - >"$d/resident.toml" <<'TOML'

[[lean_exe]]
name = "residentCheck"
root = "scripts.kernel.Predict"
TOML
lake -f "$d/resident.toml" build residentCheck "${modules[@]}" >"$d/build.log" 2>&1 || { tail -50 "$d/build.log"; exit 1; }
lake env lean scripts/kernel/Audit.lean
lake env lean --run scripts/serverless/emit.lean "$d"
lake env lean --run scripts/kernel/Ready.lean "$d/ready.o"
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o" >"$d/dispatch.log"
(
  cd "$d"
  cp "$src/fixture.inc" "$src/console.inc" .
  cp invoke.o payload.o
  as --64 --defsym SERVICE=1 -I "$root/scripts/formboot" -o boot.o "$root/scripts/formboot/boot.S"
  cc -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding -fno-stack-protector -fno-pie \
     -fno-asynchronous-unwind-tables -mno-red-zone -mgeneral-regs-only -c "$src/controller.c" -o service.o
  # Resolve the controller's invocation to the privilege transition, not
  # the user interpreter. Only the CPL3 entry calls the latter directly.
  objcopy --redefine-sym form_invoke=enter_guest service.o
  ld -r -z noexecstack -o combined.o service.o ready.o
  objcopy --rename-section .text=.controller combined.o controller.o
  ld -m elf_x86_64 -z max-page-size=4096 -z noexecstack -T "$src/placement.ld" \
     -T "$root/scripts/formboot/kernel.ld" -o kernel boot.o dispatch.o reset.o payload.o controller.o
  objcopy -O elf32-i386 kernel resident.elf
)
lake env lean --run scripts/kernel/Check.lean "$d/resident.elf"
python3 -B scripts/kernel/test_ready.py "$d/ready.o"
mv "$d/resident.elf" .lake/serverless/resident.elf
