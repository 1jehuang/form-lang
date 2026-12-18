#!/usr/bin/env bash
# All guest instructions run under TCG only. No host port access or networking.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kserial.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
scripts/kserial/build.sh "$d" tx
cd "$d"
python3 - <<'PY'
from pathlib import Path
Path('expected').write_bytes(bytes(range(256)))
PY
boot() {
    as --32 -o fixture.o "$root/scripts/kserial/fixture.S"
    ld -m elf_i386 -Ttext=0x100000 -e _start -o fixture.elf fixture.o
    local status=0
    timeout 12s qemu-system-x86_64 -machine pc,accel=tcg -m 16M -smp 1 \
        -nodefaults -no-user-config -display none -monitor none -nic none \
        -no-reboot -kernel fixture.elf -serial file:"$1.serial" \
        -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
    if [[ $status != "$2" ]]; then
        echo "$1: expected guest exit $2, got $status" >&2
        exit 1
    fi
}
boot original 33
cmp expected original.serial
# Corrupt the THRE mask. A permanently busy sample must terminate with
# failure (not a hang or a successful transmit) and an empty serial stream.
python3 - <<'PY'
from pathlib import Path
p = Path('tx.bin')
b = p.read_bytes()
needle = bytes.fromhex('ec 83 e0 20')
if b.count(needle) != 1 or b.count(b'\xee') != 1:
    raise RuntimeError('unexpected TX lowering')
p.write_bytes(b.replace(needle, bytes.fromhex('ec 83 e0 00')))
PY
boot busy 35
[[ -f busy.serial && ! -s busy.serial ]]
# The deliberately corrupted TCG control must not pass normal admission.
cd "$root"
if lake env lean --run scripts/kserial/Test.lean "$d/tx.bin" >"$d/refusal" 2>&1 ||
    ! grep -Fq 'Form TX image differs from KSerial.Target.image' "$d/refusal"; then
    cat "$d/refusal" >&2
    echo 'expected TX image mismatch for the stuck-busy mutant' >&2
    exit 1
fi
echo 'PASS: Form TX, 256 LSR samples, QEMU COM1 00..ff, zero budget and rejected stuck-busy mutant'
