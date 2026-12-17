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
# Lean is the reference, not the source of the linked objects. Compare the
# entire relocatable (including SysV entry/exit and metadata) before use.
mkdir "$d/reference"
lake env lean --run scripts/serverless/emit.lean "$d/reference"
lake env lean --run scripts/kernel/Ready.lean "$d/reference/ready.o"
lake env lean --run scripts/formboot/Dispatch.lean "$d/reference/dispatch.o" >"$d/dispatch.log"
form_leaf() {
  local stem=$1 name=${1,,}
  shift
  ./form --object "form_$name" "$@" --reference "$d/reference/$name.o" \
      "FormLang/Kernel$stem.form" "$d/$name.o" >"$d/$name.form.log" || {
    tail -10 "$d/$name.form.log"; return 1;
  }
  cmp "$d/reference/$name.o" "$d/$name.o"
  tail -2 "$d/$name.form.log"
}
form_leaf Reset
form_leaf Dispatch
form_leaf Invoke --return 4,5
form_leaf Ready --base 6291456 --return 20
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
