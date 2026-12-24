#!/usr/bin/env bash
# Internal stage of kernel/build.sh, never a separate publisher. The caller
# authenticates this script, the manifest, Form and the machine checker both
# before and after the build. Never generate a new review pin here.
set -euo pipefail
export LC_ALL=C
umask 077
[[ $# == 1 && -f $1/form-kernel.elf ]] || exit 2
out=$(cd -- "$1" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$out/launcher
mkdir "$work" "$work/src" "$work/q" "$work/q/machine"
cd "$work"
fail() { echo "Form launcher: $*" >&2; exit 1; }
cp "$root/form" "$out/form-kernel.elf" "$here/launcher.sha256" .
cp "$here"/../machine/{*.form,*.awk,check.sh} q/machine/
# One closed, flat import namespace. No unlisted checkout file can shadow
# a proof, a layout, an executable root or a generated quotation.
while read -r digest path; do
    name=${path##*/}
    [[ $digest =~ ^[0-9a-f]{64}$ && ! -e src/$name ]] || fail "ambiguous input $path"
    cp -- "$root/$path" "src/$name"
    printf '%s  src/%s\n' "$digest" "$name"
done <launcher.sha256 >snapshot.sha256
check_inputs() {
    local host machine copy
    host=$(sha256sum -- form)
    if ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "$host") &&
       ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "${host%% *}"); then
        fail 'unreviewed compiler'
    fi
    cmp form "$root/form"
    cmp launcher.sha256 "$here/launcher.sha256"
    sha256sum --strict --check --status snapshot.sha256 || fail 'changed staged sources'
    (cd "$root" && sha256sum --strict --check --status "$work/launcher.sha256") || fail 'changed checkout'
    machine=$(cd "$here/../machine" && sha256sum -- *.form *.awk check.sh | sha256sum)
    copy=$(cd q/machine && sha256sum -- *.form *.awk check.sh | sha256sum)
    [[ $copy == "$machine" ]] || fail 'machine checker changed'
    cmp form-kernel.elf "$out/form-kernel.elf"
}
check_inputs

receipt() {
    grep -Fxq "checked $2 by term" "$1.log" || fail "missing $1: $2"
}
prove() {
    local module=$1 p
    shift
    if ! ./form --check "src/$module.form" >"$module.log" 2>&1; then
        tail -8 "$module.log" >&2
        fail "$module rejected"
    fi
    for p in "$@"; do receipt "$module" "$p"; done
}
# Separate roots keep each job below the native parser's aggregate limit.
# The guest dependencies are the same pinned plans used by Architecture.
prove HandoffContextSave HCPublishChecked HCSaveChecked
prove HandoffContext HCQueueChecked HCRestoreChecked HCActiveChecked HCContextChecked
prove BankFrame bfMount bfMounted bfInstall bfSeparate bfPrivateMapped bfNoPeer bfNoImage \
    bfArchiveReadOnly bfTraces bfLowReadOnly bfBootMapped bfNoCode bfCodeTrace
prove BankSwap bswExchangeChecked
prove BankSwapTrace bswExactTrace
prove BankDataTrace bdtMailbox bdtTwoRun
prove BankService bankService bsGuardedCut
prove BankServiceData bdtTwoRun bsMailboxLeaf
prove BankServicePump bsPumpTwoRun bsPumpLeaf
prove BankServiceQuantum BQQuantumChecked BQRequiredChecked bqRearm bqStay bsQuantumLeaf
prove BankLive blFrozenStep blNoRestore blInduct bankLiveRuns bankLiveSuffix
prove BankLiveReset bankLiveReset
prove BankNeutral bnPost bnNoCarry
prove BankLiveSwap bankLiveExchange
prove BankLiveQuantum blqStops blqLift bankQuantumRuns blqSpent blqNoDouble blqPair
prove BankCold bcVia bcStop bcWindow bcLedger bankColdChecked

# The independently pinned manifest, not the file being compiled, supplies
# the profile digest. Module order is identical for compilation and link.
profile=$(awk '$2=="src/BanksProfile.form" {print $1}' snapshot.sha256)
mapfile -t modules < <(awk '$1=="module" {print $2}' src/BanksProfile.form)
[[ $profile =~ ^[0-9a-f]{64}$ && ${#modules[@]} == 33 ]] || fail 'bad profile'
objects=()
for m in "${modules[@]}"; do
    if ! ./form --assembly --architecture "2:$profile ${modules[*]}" "src/$m.form" "$m.s" >"$m.log" 2>&1; then
        tail -8 "$m.log" >&2
        fail "$m rejected"
    fi
    as --64 -o "$m.o" "$m.s"
    case $m in
        SealHost|PackHost)
            label=${m%Host}
            objcopy --redefine-sym "_start=${label,,}Start" "$m.o" "${m}Lib.o"
            objects+=("${m}Lib.o") ;;
        *) objects+=("$m.o") ;;
    esac
done
awk '$1=="module" {m=$2}
     $1=="proc" {print m,"ArchProc_"$2; print m,"ArchLocal_"$2}
     $1=="law" {print m,"ArchLaw_"$2}
     $1=="flow" {print m,"ArchFlow_"$2}
     $1=="cut" {print m,"ArchFlow_"$2"_"$3}' src/BanksProfile.form >required
while read -r m claim; do receipt "$m" "$claim"; done <required
ld --fatal-warnings -z noexecstack -o seal SealHost.o Seal.o
ld --fatal-warnings -z noexecstack -o pack PackHost.o Pack.o
# Inert, immutable guest reference. No second supervisor or executable mapping.
ld -r -b binary -o reference.o form-kernel.elf
objcopy --rename-section .data=.rodata,alloc,load,readonly,data,contents \
    --redefine-sym _binary_form_kernel_elf_start=bankReferenceBytes \
    --redefine-sym _binary_form_kernel_elf_end=bankReferenceEnd \
    --redefine-sym _binary_form_kernel_elf_size=bankReferenceSize reference.o reviewed.o
ld --fatal-warnings -z noexecstack -o form-kernel "${objects[@]}" reviewed.o
sha256sum -- form-kernel form-kernel.elf seal pack >products.sha256

# The existing independent Linux reader takes a bare `system` and names
# the embedded _start symbols by the following unit (Seal, Pack). Group
# each adjacent raw prefix with its unit only for quotation. No executable
# statement, import dependency or instruction is generated here.
cp src/*.form q/
roots=()
prefix=()
for m in "${modules[@]}"; do
    case $m in
        RunHost|BindHost|MonitorHost|SealHost|PackHost)
            prefix=("src/$m.form"); continue ;;
    esac
    units=("${prefix[@]}" "src/$m.form")
    awk '$1=="import" && !seen[$0]++ {print}' "${units[@]}" >"q/$m.form"
    echo system >>"q/$m.form"
    sed '/^import /d; /^system implements BanksProfile$/d' "${units[@]}" >>"q/$m.form"
    roots+=("$m")
    prefix=()
done
(IFS=,; echo "${roots[*]}") >roots
TMPDIR=$work bash q/machine/check.sh "$work/form" linux "$work/seal" Seal "$work/pack" Pack \
    "$work/form-kernel" "$(<roots)" 2>&1 | tee coverage
grep -Fxq "$work/seal: 7 procedures, 262 rows, 3879 generated bytes, 46 assembly bytes" coverage
grep -Fxq "$work/pack: 10 procedures, 271 rows, 3787 generated bytes, 103 assembly bytes" coverage
grep -Fxq "$work/form-kernel: 121 procedures, 3483 rows, 50221 generated bytes, 290 assembly bytes" coverage
grep -Fxq 'Form: checked 4016 linked machine propositions' coverage

for file in form-kernel form-kernel.elf seal pack; do
    od -An -v -tx1 "$file" >"$file.hex"
    nm -n "$file" >"$file.nm"
done
sources=("${modules[@]/%/.form}")
awk '$1=="space" {print}' "${sources[@]/#/src/}" >spaces
awk -v layout=src/BankStorage.form -f src/bank-quote.awk \
    {form-kernel,form-kernel.elf,seal,pack}.{hex,nm} spaces >src/BankLinked.form
prove BankLinked biRun biBind biMap biBank biSeal biPack biStandaloneSeal biStandalonePack \
    biOrigins biRegions biSyscall biTrap biNeutral biChain biReturns biSizes{0..6}
prove BankStorage bcSound bound{1..63} room{1..63}
check_inputs
sha256sum --check --strict --status products.sha256 || fail 'changed products'
chmod 755 form-kernel seal pack
for file in form-kernel seal pack; do
    [[ ! -e $out/$file ]] || fail 'expected a private empty stage'
    mv -T "$file" "$out/$file"
done
printf 'Form: checked paired launcher, guest handoff, embedded ELF, raw instructions and 63 aligned capacities\n'
