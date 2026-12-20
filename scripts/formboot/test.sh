#!/usr/bin/env bash
# End-to-end positive gate, then mutations of private copies only.
set -euo pipefail
cd "$(dirname "$0")/../.."
src=$PWD/scripts/formboot
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/formboot-test.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
python3 -B scripts/kernel/objects.py "$d" Carve Dispatch >"$d/objects"
mv "$d/carve.o" "$d/payload.o"
# Form row claims of both leaves (byte proofs are checked by reference.py).
for name in Carve Dispatch; do
    grep -Eq "^PASS: $name Form object and ${name,,}_raw_image, ${name,,}_image$" "$d/objects"
done
# Form ports of the plan theorems formerly audited with #print axioms.
for spec in ArchBootCarve:bc_unique,bc_selected_guarded,bc_comparison,bc_allocator_exact \
            ArchBootDispatch:bd_retire,bd_unique,selected_forward,dispatch_isa; do
    IFS=, read -ra names <<<"${spec#*:}"
    ./form --check "FormLang/${spec%%:*}.form" >"$d/check"
    for name in "${names[@]}"; do
        grep -Fxq "checked $name by term" "$d/check"
    done
done
scripts/form-boot-x64.sh "$d/payload.o"

cp "$src"/{fixture.inc,console.inc,kernel.ld,qemu.sh} "$d/"
bash "$src/qemu.sh" "$d" spinner
reject() {
    local status=0
    bash "$d/qemu.sh" "$d" "$2" >"$d/log" 2>&1 || status=$?
    # Require clean completion except for the deliberately stalled IRQ test.
    if [[ $status != 1 ]] || ! grep -Fxq "FORM BOOT FAIL (case $2, QEMU status ${3:-33})" "$d/log"; then
        cat "$d/log" >&2
        echo "mutation not detected as expected: $1" >&2
        exit 1
    fi
    echo "rejected: $1"
}
sed '/master EOI/d' "$src/boot.S" >"$d/boot.S"
reject 'missing IRQ0 EOI' spinner 124
# Not just any timeout: exactly one tick and one healthy yield.
head -n 2 "$d/golden" | cmp - "$d/serial"
sed 's/^\.set TICKS, 3/.set TICKS, 4/' "$src/boot.S" >"$d/boot.S"
reject 'late spinner retirement' spinner
[[ $(grep -c '^0000000000201000 0000000000000020 ' "$d/serial") == 4 ]]
sed '/no peer B mapping/s/\.quad 0/.quad dataB + NX + 7/' "$src/boot.S" >"$d/boot.S"
reject 'peer PTE exposed' 2
sed 's/stack\\id + NX/stackA + NX/' "$src/boot.S" >"$d/boot.S"
reject 'shared user stack' 0
# shellcheck disable=SC2016  # literal assembler immediate
sed '/^    call trace$/a\    movq $0, 24(%rsp)' "$src/boot.S" >"$d/boot.S"
reject 'lost register' 0
cp "$src/boot.S" "$d/"
# Compare linked bytes before launch, separately from transcript failures.
reject_bytes() {
    local status=0
    bash "$src/qemu.sh" "$d" spinner >"$d/log" 2>&1 || status=$?
    if [[ $status != 1 ]] || ! grep -Fq "$1" "$d/log"; then
        cat "$d/log" >&2; echo "missing pre-boot rejection: $1" >&2; exit 1
    fi
    echo "rejected before boot: $1"
}
for target in dispatch payload; do
    objcopy --dump-section .text="$d/text" "$d/$target.o" "$d/original.o"
    printf '\x4d' | dd of="$d/text" bs=1 seek=10 conv=notrunc status=none
    objcopy --update-section .text="$d/text" "$d/original.o" "$d/$target.o"
    if [[ $target == dispatch ]]; then reject_bytes 'form_dispatch+0xa'; else reject_bytes 'form_carve+0xa'; fi
    mv "$d/original.o" "$d/$target.o"
done
printf '.text\n.globl form_carve\nform_carve: ret\n.section .note.GNU-stack,"",@progbits\n' | as --64 -o "$d/payload.o"
reject_bytes 'expected one global form_carve function'
