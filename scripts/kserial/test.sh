#!/usr/bin/env bash
# All guest instructions run under TCG only. No host port access or networking.
set -euo pipefail
cd "$(dirname "$0")/../.."
fixture=$PWD/scripts/kserial/fixture.S
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/kserial.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
lake build FormLang.Sys.KSerial
lake env lean --run scripts/kserial/Test.lean "$d/tx.bin"
cd "$d"
python3 - <<'PY'
from pathlib import Path
Path('expected').write_bytes(bytes(range(256)))
PY
boot() {
    as --32 -o fixture.o "$fixture"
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
assert b.count(needle) == 1 and b.count(b'\xee') == 1
p.write_bytes(b.replace(needle, bytes.fromhex('ec 83 e0 00')))
PY
boot busy 35
[[ -f busy.serial && ! -s busy.serial ]]
echo 'PASS: Sys, 256 LSR samples, QEMU COM1 00..ff, zero budget and stuck busy'
