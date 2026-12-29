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
  :0:) reference=true ;;
  :1:form-kernel) reference=false ;;
  *) echo 'usage: scripts/kernel/build.sh [form-kernel]' >&2; exit 2 ;;
esac
# Authenticate the executable we actually invoke. A checksum list can
# otherwise succeed by checking a different file. Accept one canonical
# SHA-256 pin, with or without the literal two-space "form" suffix.
builder=$(sha256sum -- form)
check_inputs() (
  cd "$root"
  host=$(sha256sum -- form)
  if [[ $host != "$builder" ]] ||
     { ! cmp -s bootstrap/form.sha256 <(printf '%s\n' "$host") &&
       ! cmp -s bootstrap/form.sha256 <(printf '%s\n' "${host%% *}"); }; then
    echo 'Form Kernel: missing or mismatched form digest' >&2; exit 1
  fi
  # This pin reviews the adapters and proof sources, not an output ELF.
  evidence=$(cd "$src/machine" && sha256sum -- *.form *.awk check.sh | sha256sum)
  [[ ${evidence%% *} == 6346abde04f9df739481c42a8b22e4f428eb70405c8d6e272a8bd58a0a918353 ]] || {
    echo 'Form Kernel: missing or changed machine evidence' >&2; exit 1;
  }
  # Pin the entire work gate, including the models and all its adapters.
  work=$(sha256sum -- "$src/check-model.sh")
  [[ $work == f146c57c2842b6d4db2a399bc361a21d25cdb6b1fa51e0c2abff98e4af70c5c7* ]] || { echo 'Form Kernel: missing or changed work evidence' >&2; exit 1; }
  # Seal the launcher's exact proof closure as well as the publisher.
  # Independent roots must see the very same guest and host plans.
  if ! launcher=$(sha256sum -- scripts/kernel/tenant/{launcher.sh,launcher.sha256} | sha256sum) ||
     [[ ${launcher%% *} != 63115a4037a2935bce014d90d429b9b1819dd4030227f6a555e7053bb9ac41b3 ]] ||
     ! sha256sum --strict --check --status scripts/kernel/tenant/launcher.sha256; then
    echo 'Form Kernel: missing or changed launcher evidence' >&2; exit 1
  fi
  # Pin the entire print proof closure and the transport, not an answer
  # computed for some previous ELF. Recheck both before publication.
  if ! printer=$(sha256sum -- scripts/kprint/inputs.sha256) ||
     [[ ${printer%% *} != a25ca1bda9d0445bc017499d235f364f254f7c49f8f59fc882116493e39d2a02 ]] ||
     ! sha256sum --strict --check --status scripts/kprint/inputs.sha256; then
    echo 'Form Kernel: missing or changed print evidence' >&2; exit 1
  fi
  # The OS adapter will run on the host. Pin its template and publisher
  # separately from the Form profile and the resulting guest bytes.
  if ! adapters=$(cd "$src/fip" && sha256sum -- build.sh link.sh form-os.sh worker.py | sha256sum) ||
     [[ ${adapters%% *} != 753e70e22e4f8f5883df7aaf2475af04d2561ad6f9059fea8bd87873424950a0 ]]; then
    echo 'Form Kernel: missing or changed native OS adapters' >&2; exit 1
  fi
  # Seal live page and scheduler declarations with their installed proofs.
  if ! access=$(cd "$src/access" && sha256sum -- *.form *.awk check.sh inputs.sha256 | sha256sum) ||
     [[ ${access%% *} != 2fdb7bab8a38aceb7bc3d5633398a94a58815f2541858f1276f61b9cdcc1e6ff ]] ||
     ! sha256sum --strict --check --status scripts/kernel/access/inputs.sha256; then
    echo 'Form Kernel: missing or changed access evidence' >&2; exit 1
  fi
  # Avoid invoking the proof checker for manifests we already reject.
  bash "$src/check-model.sh" --preflight
)
check_inputs
if ! sources=$(bash "$src/fip/form-os.sh" --sources) || [[ ! $sources =~ ^[0-9a-f]{64}$ ]]; then
  echo 'Form Kernel: missing or invalid source inventory' >&2; exit 1
fi
# The SHA authenticates the executable we run. Also require that the
# reviewed bootstrap inputs (in particular the literal operation terms
# just proved by the work gate) reproduce that executable byte for byte.
./form --rebuild "$d/from-source" >/dev/null
cmp -s -- "$d/from-source" form || {
  echo 'Form Kernel: compiler differs from checked bootstrap source' >&2; exit 1
}
echo 'form: OK'
check_bytes() {
  bash "$src/machine/check.sh" "$root/form" "$@"
}
# Exercise the scalar writer in native Form on both paths. These are the
# four resident object inputs and their scalar RV64 ELF emissions. They
# are NOT components of the Linux-ABI supervisor.
# The resident path additionally compares the actual objects it will link
# with independent reference files. Never use the reference as output.
scalar_leaves() (
  cd "$root"
  local -a products=() images=()
  leaf() {
    local stem=$1 name=${1,,} base=$2 returns=$3
    local -a opts=()
    if [[ $base != 0 ]]; then opts+=(--base "$base"); fi
    if [[ $returns != void ]]; then opts+=(--return "$returns"); fi
    if ! $reference; then
      ./form --object "form_$name" "${opts[@]}" "FormLang/Kernel$stem.form" "$d/$name.o" >"$d/$name.form.log" || {
        tail -10 "$d/$name.form.log"; return 1;
      }
      ./form --kind form "FormLang/Kernel$stem.form" "$d/$name.rows" >"$d/$name.rows.log"
    fi
    products+=("$d/$name.rows" "$d/$name.o" "form_$name" "$base" "$returns")
    ./form --kind elf "FormLang/Kernel$stem.form" "$d/$name.elf" >"$d/$name.elf.log"
    images+=("$d/$name.rows" "$d/$name.elf")
  }
  leaf Reset 0 void
  leaf Dispatch 0 void
  leaf Invoke 0 4,5
  leaf Ready 6291456 20
  # Also check a proof-linked mixed lowering, without publishing a vector ELF.
  check_bytes rvv
  check_bytes rv64 "${images[@]}"
  check_bytes object "${products[@]}"
  check_bytes program
)
build_abi() (
  mkdir "$d/abi"
  cd "$d/abi"
  assemble_unlinked() {
    "$root/form" --assembly "$src/$1.form" "$1.s" --unverified >"$1.log" || {
      tail -10 "$1.log"; return 1;
    }
    as --64 -o "$1.o" "$1.s"
  }
  reference_systems() (
    if $reference; then
      cd "$root"
      lake env lean --run scripts/kernel/CheckSystems.lean "$@"
    fi
  )
  # Only development probes use assemble_unlinked. Never route the
  # supervisor builder through this unverified fixture path.
  check_systems() (
    check_bytes linux "$@"
    TMPDIR="$d" bash "$src/check-linux-events.sh" "$@"
    reference_systems "$src" "$@"
  )
  if $reference; then
    (cd "$root" && lake build FormLang.Machine.FullImage FormLang.Machine.ArenaGenerated \
      FormLang.Machine.VectorBoot FormLang.Machine.ExecProof) >"$d/machine.log" 2>&1 || {
      tail -40 "$d/machine.log"; exit 1;
    }
  fi
  # Both the host and the guest self-host check use this strict request.
  # Its second pin commits to declarations and the architecture, not the
  # current source hashes. Neither identity is computed during publication.
  builder_arch='2:0af95a474dc56416fab3bd57dbc7653d28f0f236344c17312fb24ce68fffc82f:512eb2d8f0347092e9b27bd7ef8381af95bc09d70f1143862a55bfd82bc63f6b BuildHost Build'
  "$root/form" --assembly-set --architecture "$builder_arch" "$src/BuildHost.form" . >Build.log || {
    tail -10 Build.log; exit 1;
  }
  sed -n '/^target=x86-64-system /,$p' Build.log > Build.work
  as --64 -o Build.o BuildHost.s Build.s
  ld -z noexecstack -o Build Build.o
  check_bytes linux "$d/abi/Build" BuildHost,Build
  TMPDIR="$d" bash "$src/check-linux-events.sh" --builder "$d/abi/Build.model" "$d/abi/Build" BuildHost,Build
  reference_systems "$src" "$d/abi/Build" BuildHost,Build
  builder_evidence=$(sha256sum -- Build Build.work Build.model)
  if ! $reference; then scalar_leaves; fi
  ./Build "$root/form" "$src" >kernel.log || { tail -10 kernel.log; exit 1; }
  # The receipt comes from the just-built supervisor, never a saved report.
  awk -v receipt=1 -f "$src/access/Induction.awk" "$src/Architecture.form" kernel.log
  echo "Form: $(grep -c '^assume ' kernel.log) explicit machine assumptions, conditional clock frame checked"
  echo 'Form: loan invariant (init, four operations, shutdown); three checked resource flows'
  # The Multiboot header must be at the beginning of .text, inside the
  # first 8 KiB. Keep kernel storage out of the entire user range.
  end=$(nm -n kernel | awk '$3 == "_end" {print $1}')
  [[ $end =~ ^[0-9A-Fa-f]+$ ]] && (( 16#$end <= 0x400000 )) || {
    echo 'Form Kernel: supervisor image out of bounds' >&2; exit 1;
  }
  [[ $(od -An -tx4 -N12 -j4096 form-kernel.elf | xargs) == '1badb002 00000003 e4524ffb' ]] || {
    echo 'Form Kernel: missing Multiboot header' >&2; exit 1;
  }
  # Check file-backed segment boundaries independently of the symbols used
  # by Entry and Rights. Reject mismatched, writable-code or truncated images
  # before publishing the guest or the launcher.
  # Check the launcher and both standalone utilities before executing any
  # of them. The image is only inert data until guest admission also passes.
  bash "$src/tenant/launcher.sh" "$d/abi"
  TMPDIR="$d" bash "$src/check-linux-events.sh" --launcher "$d/abi/form-kernel.host.model" \
    "$d/abi/seal" Seal,PeerSites "$d/abi/pack" Pack,ImageSource "$d/abi/form-kernel" "$(<launcher/roots)"
  [[ -s form-kernel.host.work && -s form-kernel.host.model ]]
  reference_systems "$d/abi/launcher/q" "$d/abi/seal" Seal,PeerSites "$d/abi/pack" Pack,ImageSource \
    "$d/abi/form-kernel" "$(<launcher/roots)"
  sha256sum --strict --check --status launcher/products.sha256
  ro=$(nm -n kernel | awk '$3 == "__fk_ro" {print $1}')
  rw=$(nm -n kernel | awk '$3 == "__fk_rw" {print $1}')
  [[ $ro =~ ^[0-9A-Fa-f]+$ && $rw =~ ^[0-9A-Fa-f]+$ ]]
  ranges=$(./seal <form-kernel.elf) && [[ $ranges == "$((16#$ro)) $((16#$rw)) $((16#$end))" ]] || {
    echo 'Form Kernel: invalid supervisor load permissions or linker ranges' >&2; exit 1;
  }
  # A matching source pin alone cannot detect a wrong backend or relocation.
  bash "$src/check-link.sh" form-kernel.elf || {
    echo 'Form Kernel: supervisor differs from checked source-to-x86 link' >&2; exit 1;
  }
  # Extract exactly the ledger emitted alongside this assembly set.
  # The pinned Binder independently checks Build's requested inventory,
  # each member of the set and its relationship to this linked text.
  sed -n '/^target=x86-64-system /,$p' kernel.log > form-kernel.work
  measured=$(sha256sum -- form-kernel.elf form-kernel.work)
  TMPDIR="$d" bash "$src/check-model.sh" form-kernel.elf form-kernel.work form-kernel.model "$d/abi/access-quote"
  map_seal=$(sha256sum -- form-kernel.model)
  TMPDIR="$d" bash "$src/access/check.sh" form-kernel.elf form-kernel.work form-kernel.model "$d/abi/access-quote"
  TMPDIR="$d" bash "$root/scripts/kprint/check.sh" form-kernel.elf
  linux=()
  probes=(Probe Threads SignalProbe SweepProbe ReserveProbe StorageProbe ClockProbe AlarmProbe CpuTimerProbe
    ByteLockProbe PacketProbe LoopProbe MoveProbe ReturnProbe GuardProbe PolicyProbe RouteProbe SelectProbe ConsoleProbe PathProbe WordProbe
    LeafProbe RollbackProbe CloseProbe AccountProbe DemandProbe RunProbe FaultProbe
    TaskBoundProbe TimeStampProbe ForkProbe
    PrivateProbe EofProbe SessionProbe StreamProbe ToolService Bench BuildBench)
  for name in "${probes[@]}"; do
    assemble_unlinked "$name"
    ld -z noexecstack -o "$name" "$name.o"
    linux+=("$d/abi/$name" "$name")
  done
  check_systems "${linux[@]}"
  # The Multiboot image is checked separately without symbols or maps.
  if $reference; then
    (cd "$root" && lake env lean --run scripts/MachineCode.lean kernel scripts/kernel "$d/abi/form-kernel.elf")
  fi
  # Separate userspace ELF, not a privilege extension. Finish the FIP
  # admission before publishing any result from this invocation.
  bash "$src/fip/build.sh" --os "$sources" "$d/abi"
  bash "$src/tenant/build.sh" "$d/abi"
  native=$(sha256sum -- form-kernel form-kernel.host.work form-kernel.host.model form-tenant form-tenant.work form-tenant.model form-fip form-fip.work form-fip.model form-os)
  # Do this last. No guest bytes are run above. Form compares the .s
  # files given to as, the guest sources, the linked file and every
  # generated proof again after all its checker processes have exited.
  check_bytes kernel "$d/abi/form-kernel.elf" "$d/abi"
  check_inputs
  [[ $(cd "$root" && bash "$src/fip/form-os.sh" --sources) == "$sources" ]] || {
    echo 'Form Kernel: checkout changed while checking' >&2; exit 1;
  }
  [[ $(sha256sum -- form-kernel.elf form-kernel.work) == "$measured" &&
     $(sha256sum -- form-kernel.model) == "$map_seal" ]] || {
    echo 'Form Kernel: linked image, work report or executable model changed' >&2; exit 1;
  }
  [[ $(sha256sum -- form-kernel form-kernel.host.work form-kernel.host.model form-tenant form-tenant.work form-tenant.model form-fip form-fip.work form-fip.model form-os) == "$native" ]] || {
    echo 'Form Kernel: host launcher or native OS changed' >&2; exit 1;
  }
  TMPDIR="$d" ./form-os check
  sha256sum --strict --check --status launcher/products.sha256 || {
    echo 'Form Kernel: launcher, supervisor or utility changed' >&2; exit 1;
  }
  [[ $(sha256sum -- Build Build.work Build.model) == "$builder_evidence" ]] || {
    echo 'Form Kernel: supervisor builder or evidence changed' >&2; exit 1;
  }
  # Publish the seal last: a partial update cannot be mistaken for a
  # coherent Form OS image by the old or the new adapter.
  for name in seal pack Build Build.work Build.model "${probes[@]}" form-tenant form-tenant.work form-tenant.model form-fip form-fip.work form-fip.model form-kernel.work form-kernel.model form-kernel.elf form-kernel form-kernel.host.work form-kernel.host.model form-os; do
    mv -T "$name" "$root/.lake/serverless/$name"
  done
)
build_abi
printf 'Built Form Kernel: .lake/serverless/form-kernel\nBuilt Form OS: .lake/serverless/form-os\n'
if [[ $# != 0 ]]; then exit 0; fi

mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^FormLang\./ {print $2}' \
    scripts/kernel/{Audit,MachineAudit,Charges,Check,Invoice,Oracle,Ready}.lean scripts/serverless/emit.lean | sort -u)
# The reference publisher seals the exact project lakefile. Extend it only
# for this development target, retaining the normal build directory.
cat lakefile.toml - >"$d/resident.toml" <<'TOML'

[[lean_exe]]
name = "residentCheck"
root = "scripts.kernel.Predict"

[[lean_exe]]
name = "machineRun"
root = "scripts.kernel.MachineRun"
TOML
lake -f "$d/resident.toml" build residentCheck machineRun "${modules[@]}" >"$d/build.log" 2>&1 || { tail -50 "$d/build.log"; exit 1; }
lake env lean scripts/kernel/Audit.lean
lake env lean scripts/kernel/MachineAudit.lean
# Lean is the reference, not the source of the linked objects. Compare the
# entire relocatable (including SysV entry/exit and metadata) before use.
python3 -B scripts/kernel/objects.py "$d" Reset Dispatch Invoke Ready
# Check the private objects as linked, in addition to the independent
# kernel leaf contracts in objects.py. Never use a reference as output.
for stem in Reset Dispatch Invoke Ready; do
  ./form --kind form "FormLang/Kernel$stem.form" "$d/${stem,,}.rows" >"$d/${stem,,}.rows.log"
done
scalar_leaves
# Re-decode the actual relocatables against the checked four-word ISA, not
# just the other encoder. The ABI contract is part of each comparison.
lake env lean --run scripts/MachineCode.lean \
  sysv "$d/reset.rows" "$d/reset.o" form_reset 0 void \
  sysv "$d/dispatch.rows" "$d/dispatch.o" form_dispatch 0 void \
  sysv "$d/invoke.rows" "$d/invoke.o" form_invoke 0 4,5 \
  sysv "$d/ready.rows" "$d/ready.o" form_ready 6291456 20

# Port only the uniquely selected closed Stmt witness for each migrated
# routine, never its theorem proof. Reattach the independent Form claims
# and their imports, then compare the whole object with production and Lean.
mkdir "$d/ported"
cp FormLang/*.form "$d/ported/"
./form --assembly scripts/PortCode.form "$d/port.s" --unverified >"$d/port.log"
as --64 -o "$d/port.o" "$d/port.s"
ld -z noexecstack -o "$d/port" "$d/port.o"
check_bytes port "$d/port"
lake env lean --run scripts/kernel/CheckSystems.lean scripts "$d/port" PortCode
port_leaf() {
  local src=$1 fn=$2 stem=$3 name=${3,,}
  shift 3
  {
    if [[ $fn == schedule ]]; then
      awk '/^def CUR : Nat := [0-9]+$/ {print "const CUR " $6; n++}
           END {if (n != 1) exit 1}' FormLang/Sys/TenantTable.lean || return 1
    fi
    awk -v fn="$fn" '
      /^private def (setup|reject) : Stmt :=$/ {n++; on=1}
      on {print}
      /^def [a-z]+ : Stmt := / && $2 == fn {on=0; m++}
      END {if (n != 1 || m != 1 || on) exit 1}' "FormLang/Sys/$src.lean"
  } >"$d/$name.stmt"
  {
    sed -n '/^import /p' "FormLang/Kernel$stem.form"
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
port_leaf KGuest guest Invoke --return 4,5
port_leaf KReady schedule Ready --base 6291456 --return 20
# A truncated or unsupported block must never emit a partial program.
if { cat "$d/reset.stmt"; echo '.unexpected'; } | "$d/port" >"$d/invalid"; then exit 1; fi
[[ ! -s $d/invalid ]]
echo 'PASS: selected scrub, guest and ready witnesses ported to independently checked, byte-identical ELF objects'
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
# checkScrub in Form: the proved code windows must be this ELF's bytes.
python3 -B scripts/kernel/gen-scrub-windows.py "$d/resident.elf" --check
./form --check FormLang/ScrubWin.form >/dev/null
# The three store paths decode those windows, so they are rechecked here.
./form --check FormLang/ScrubTail.form >/dev/null
# checkFaults: a nonzero read at any probe of each scan ends at OUT with 0x12.
for j in 0 1 2; do ./form --check "FormLang/ScrubFault$j.form" >/dev/null; done
# checkPrime in Form: the code words are this ELF's bytes, and PrimeGP (which
# imports the run, link, clear and read proofs) checks the final memory.
python3 -B scripts/kernel/gen-prime-text.py "$d/resident.elf" --check
./form --check FormLang/PrimeGP.form >/dev/null
# PrimeMutB and PrimeMutC import PrimeMut: the three primeMutation checks.
./form --check FormLang/PrimeMutB.form >/dev/null
./form --check FormLang/PrimeMutC.form >/dev/null
# checkBus in Form: the RAM image the bus run reads is this ELF's bytes.
python3 -B scripts/kernel/gen-bus-image.py "$d/resident.elf" --check
./form --check FormLang/BusImage.form >/dev/null
python3 -B scripts/kernel/test_ready.py "$d/ready.o"
mv "$d/resident.elf" .lake/serverless/resident.elf
