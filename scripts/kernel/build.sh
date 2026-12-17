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
# The general Linux-ABI target has no Lean dependency. It uses the same
# pinned host as the object-checked leaves below, but is a distinct image:
# never substitute it for the resident ELF in the proof/release pipeline.
case ":$#:${1-}" in
  :0:|:1:form-kernel) ;;
  *) echo 'usage: scripts/kernel/build.sh [form-kernel]' >&2; exit 2 ;;
esac
sha256sum -c bootstrap/form.sha256
build_abi() (
  mkdir "$d/abi"
  cd "$d/abi"
  assemble() {
    "$root/form" --assembly "$src/$1.form" "$1.s" >"$1.log" || {
      tail -10 "$1.log"; return 1;
    }
    as --64 -o "$1.o" "$1.s"
  }
  objects=()
  for name in Entry Supervisor Linux Archive Exec Stack Pages Memory Names Stat Fd Platform \
              Local Wall AddressSpace Arguments Signals Event Poll Pipe Replace Futex Wait \
              Task Clone Locks Robust Delivery Pending Links RecordLocks Identity Timer Storage Loop Flow SockOpts Move Script Rights; do
    assemble "$name"
    objects+=("$name.o")
  done
  ld -m elf_x86_64 -Ttext 0x100000 -e _start -z max-page-size=4096 -z noexecstack \
     --defsym='__fk_ro=ADDR(.rodata)' --defsym='__fk_rw=ADDR(.data)' \
     -o kernel "${objects[@]}"
  # The Multiboot header must be at the beginning of .text, inside the
  # first 8 KiB. Keep kernel storage out of the entire user range.
  end=$(nm -n kernel | awk '$3 == "_end" {print $1}')
  [[ $end =~ ^[0-9A-Fa-f]+$ ]] && (( 16#$end <= 0x400000 )) || {
    echo 'Form Kernel: supervisor image out of bounds' >&2; exit 1;
  }
  objcopy -O elf32-i386 kernel form-kernel.elf
  [[ $(od -An -tx4 -N12 -j4096 form-kernel.elf | xargs) == '1badb002 00000003 e4524ffb' ]] || {
    echo 'Form Kernel: missing Multiboot header' >&2; exit 1;
  }
  # Check file-backed segment boundaries independently of the symbols used
  # by Entry and Rights. Reject mismatched, writable-code or truncated images
  # before publishing the guest or the launcher.
  assemble Seal
  ld -z noexecstack -o seal Seal.o
  ro=$(nm -n kernel | awk '$3 == "__fk_ro" {print $1}')
  rw=$(nm -n kernel | awk '$3 == "__fk_rw" {print $1}')
  [[ $ro =~ ^[0-9A-Fa-f]+$ && $rw =~ ^[0-9A-Fa-f]+$ ]]
  ranges=$(./seal <form-kernel.elf) && [[ $ranges == "$((16#$ro)) $((16#$rw)) $((16#$end))" ]] || {
    echo 'Form Kernel: invalid supervisor load permissions or linker ranges' >&2; exit 1;
  }
  assemble Pack
  assemble Run
  assemble Bind
  assemble Watch
  assemble Monitor
  assemble Rtc
  assemble Console
  assemble Burst
  assemble Stream
  assemble Relay
  assemble Vcpu
  objcopy --redefine-sym _start=sealStart Seal.o SealLib.o
  ld -z noexecstack -o pack Pack.o
  objcopy --redefine-sym _start=packStart Pack.o PackLib.o
  ld -z noexecstack -o form-kernel Run.o Bind.o Watch.o Monitor.o Rtc.o Console.o Burst.o Stream.o Relay.o Vcpu.o SealLib.o PackLib.o
  for name in Probe Threads SignalProbe SweepProbe ReserveProbe StorageProbe ClockProbe ByteLockProbe PacketProbe LoopProbe MoveProbe ReturnProbe GuardProbe PolicyProbe RollbackProbe CloseProbe AccountProbe DemandProbe FaultProbe PrivateProbe EofProbe StreamProbe Bench BuildBench; do
    assemble "$name"
    ld -z noexecstack -o "$name" "$name.o"
  done
  # Publish only complete, linked files; use the launcher from this build.
  for name in seal pack Probe Threads SignalProbe SweepProbe ReserveProbe StorageProbe ClockProbe ByteLockProbe PacketProbe LoopProbe MoveProbe ReturnProbe GuardProbe PolicyProbe RollbackProbe CloseProbe AccountProbe DemandProbe FaultProbe PrivateProbe EofProbe StreamProbe Bench BuildBench form-kernel.elf form-kernel; do
    mv -T "$name" "$root/.lake/serverless/$name"
  done
)
build_abi
printf 'Built Form Kernel: .lake/serverless/form-kernel\n'
if [[ $# != 0 ]]; then exit 0; fi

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

# Port only the uniquely selected closed Stmt witness for each migrated
# routine, never its theorem proof. Reattach the independent Form row claim
# and require the whole object to agree with BOTH production and Lean.
mkdir "$d/ported"
cp FormLang/*.form "$d/ported/"
./form --assembly scripts/PortCode.form "$d/port.s" >"$d/port.log"
as --64 -o "$d/port.o" "$d/port.s"
ld -z noexecstack -o "$d/port" "$d/port.o"
port_leaf() {
  local src=$1 fn=$2 stem=$3 name=${3,,}
  shift 3
  {
    if [[ $fn == schedule ]]; then
      awk '/^def CUR : Nat := [0-9]+$/ {print "const CUR " $6; n++}
           END {if (n != 1) exit 1}' FormLang/Sys/Kernel.lean || return 1
    fi
    awk -v fn="$fn" '
      /^private def setup : Stmt :=$/ {n++; on=1}
      on {print}
      /^private theorem code : gen .* := rfl$/ && $6 == fn && on {on=0; m++}
      END {if (n != 1 || m != 1 || on) exit 1}' "FormLang/Sys/$src.lean"
  } >"$d/$name.stmt"
  {
    echo 'import ImageWords'
    "$d/port" <"$d/$name.stmt"
    sed -n '/^def /,$p' "FormLang/Kernel$stem.form"
  } >"$d/ported/$stem.form"
  ./form --object "form_$name" "$@" --reference "$d/$name.o" \
    "$d/ported/$stem.form" "$d/ported/$name.o" >"$d/$name.port.log" || {
    tail -10 "$d/$name.port.log"; return 1;
  }
  cmp "$d/reference/$name.o" "$d/ported/$name.o"
}
port_leaf KScrub scrub Reset
port_leaf KReady schedule Ready --base 6291456 --return 20
# A truncated or unsupported block must never emit a partial program.
if { cat "$d/reset.stmt"; echo '.unexpected'; } | "$d/port" >"$d/invalid"; then exit 1; fi
[[ ! -s $d/invalid ]]
echo 'PASS: selected scrub and ready witnesses ported to independently checked, byte-identical ELF objects'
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
