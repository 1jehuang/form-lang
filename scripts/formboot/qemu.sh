#!/usr/bin/env bash
# Internal driver. $1 is the private build directory with both Form objects.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
# test.sh copies this driver and the assembly fixtures to a private directory.
cert=$src
if [[ ! -f $cert/CarveBytes.lean ]]; then
    cert=$PWD/scripts/formboot
fi
cd "$1"
reference=$PWD/carve.expected
case ${3:-tcg} in
    tcg) runner=("$cert/../serverless/isolation.py") ;;
    kvm) runner=("$cert/../serverless/kvm_accept.py" --fixture) ;;
    *) echo 'unknown acceptance accelerator' >&2; exit 2 ;;
esac
(
    cd "$cert/../.."
    lake build FormLang.Sys.KCarveX64 FormLang.Backend.X64DispatchPlans >/dev/null
    lake env lean --run scripts/formboot/CarveBytes.lean "$reference"
)

# Compare the whole serial transcript, not a guest-supplied success substring.
# Job VA, vector, error, CR2 (PF only), user RSP, cursor, remaining, output, flag.
record() { printf '%016x ' "$@"; printf '\n'; }
expected() {
    local sp=0x204ff0
    if [[ $1 == spinner ]]; then
        local -a tick=(0x201000 32 0 0 "$sp" 0x201080 64 -1 0)
        record "${tick[@]}"
        record 0x202000 128 0 0 "$sp" 0x202090 80 0x202080 1
        record "${tick[@]}"
        record 0x202000 128 0 0 "$sp" 0x202090 80 0x202080 0
        record "${tick[@]}"
        record 0x202000 129 0 0 "$sp" 0x2020e0 0 0x202090 1
        echo 'FORM BOOT DONE'
        return
    fi
    record 0x201000 128 0 0 "$sp" 0x201098 40 0x201080 1
    record 0x202000 128 0 0 "$sp" 0x202090 80 0x202080 1
    if (( $1 == 0 || $1 == 11 )); then
        record 0x201000 128 0 0 "$sp" 0x201098 40 0x201080 0
    else
        record 0x201000 "$2" "$3" "$4" "${5:-$sp}" 0x201098 40 0x201080 1
    fi
    if (( $1 == 11 )); then
        record 0x202000 "$2" "$3" "$4" "$sp" 0x202090 80 0x202080 1
    else
        record 0x202000 128 0 0 "$sp" 0x202090 80 0x202080 0
    fi
    if (( $1 == 0 || $1 == 11 )); then
        record 0x201000 129 0 0 "$sp" 0x2010c0 0 0x201098 1
    fi
    if (( $1 != 11 )); then
        record 0x202000 129 0 0 "$sp" 0x2020e0 0 0x202090 1
    fi
    echo 'FORM BOOT DONE'
}
run() {
    local status=0 limit=15s
    local -a defs=(--defsym CASE="$1")
    if [[ $1 == spinner ]]; then
        limit=5s
        defs=(--defsym CASE=0 --defsym SPINNER=1)
    fi
    as --64 -I "$src" "${defs[@]}" -o boot.o "$src/boot.S"
    ld -m elf_x86_64 -z max-page-size=4096 -T "$src/kernel.ld" \
        -o kernel boot.o dispatch.o payload.o
    objcopy -O elf32-i386 kernel boot.elf
    LC_ALL=C python3 "$cert/check-carve.py" "$reference" kernel boot.elf
    # KVM is a separate hardware acceptance test, never a fallback.
    timeout "$limit" python3 "${runner[@]}" boot.elf >serial || status=$?
    if [[ $1 == 10 ]]; then
        set -- 10 14 5 "0x$(nm kernel | awk '$3 == "dataB" { print $1 }')"
    fi
    expected "$@" >golden
    if [[ $status != 33 ]] || ! cmp -s golden serial; then
        cat serial >&2
        echo "FORM BOOT FAIL (case $1, QEMU status $status)" >&2
        exit 1
    fi
}
if [[ ${2:-} == spinner ]]; then
    run spinner
    echo 'FORM SPINNER PASS: 3 IRQ0 deliveries, A retired, B completed'
    exit 0
fi
run 0
echo 'form_carve fit OK'
echo 'form_carve rejection OK'
echo 'form_carve exact fit OK'
run 1 14 5 0x100000   # supervisor read
run 2 14 4 0x202000   # absent peer read
run 3 14 6 0x202000   # absent peer write
run 4 14 7 0x200000   # shared code write
run 5 14 21 0x204ff0  # NX stack fetch
run 6 13 0 0          # debug-exit I/O
run 7 6 0 0 0          # invalid opcode with null RSP
run 8 14 4 0x203ff8   # stack guard
run 9 128 0 0 0x800000000000  # unsafe continuation
run 10                # supervisor alias of live B state
run 11 14 4 0x201000  # reverse direction: B tries A
echo 'ring3 isolation and fault retirement OK'
echo 'FORM BOOT PASS'
