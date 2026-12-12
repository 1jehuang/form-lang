"""Compare the entire executable symbol, not a search hit in the ELF file."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys


def locate(path, length):
    rows = [line.split() for line in subprocess.check_output(
        ['readelf', '-Wls', path], text=True).splitlines() if line.strip()]
    symbols = [row for row in rows if row[-1] == 'form_invoke']
    if len(symbols) != 1 or symbols[0][3:6] != ['FUNC', 'GLOBAL', 'DEFAULT']:
        raise ValueError('expected one global form_invoke function')
    sym = symbols[0]
    addr, size = int(sym[1], 16), int(sym[2])
    if not sym[6].isdigit() or size != length:
        raise ValueError(f'wrong symbol section or size: {sym}')
    offsets = []
    for row in rows:
        if row[0] != 'LOAD':
            continue
        off, va, _, filesz = (int(x, 16) for x in row[1:5])
        if va <= addr and addr + size <= va + filesz and row[6:-1] == ['R', 'E']:
            offsets.append(off + addr - va)
    if len(offsets) != 1:
        raise ValueError('expected a unique file-backed RX mapping')
    return addr, offsets[0]


def compare(image, offset, expected):
    actual = image[offset:offset + len(expected)]
    if len(actual) != len(expected):
        raise ValueError('truncated form_invoke')
    for i, (x, y) in enumerate(zip(expected, actual)):
        if x != y:
            raise ValueError(f'form_invoke+{i:#x}: expected {x:02x}, got {y:02x}')


def main(reference, path):
    expected = reference.read_bytes()
    addr, offset = locate(path, len(expected))
    image = bytearray(path.read_bytes())
    compare(image, offset, expected)
    print(f'{path}: form_invoke VA={addr:#x} offset={offset:#x} size={len(expected)} '
          f'sha256={hashlib.sha256(expected).hexdigest()}')
    print(expected.hex(' '))
    # The boot container is ELF32, but the payload runs in long mode.
    disassembly = subprocess.check_output([
        'objdump', '-m', 'i386:x86-64', '-d', '--no-show-raw-insn',
        '--disassemble=form_invoke', path], text=True)
    offsets = [int(x, 16) - addr for x in re.findall(r'^\s*([0-9a-f]+):', disassembly, re.M)]
    if offsets != list(map(int, reference.with_suffix('.offsets').read_text().split())):
        raise ValueError('objdump disagrees with Lean instruction boundaries')
    print(f'objdump matched all {len(offsets)} instruction boundaries')
    for name, i, byte in [('push', 0, 0x52), ('jz rel32', 69, 0x19),
                          ('status', 355, 0xc8), ('value', 358, 0xc2),
                          ('pop', 360, 0x5e), ('ret', 369, 0x90)]:
        mutant = image.copy()
        mutant[offset + i] = byte
        try:
            compare(mutant, offset, expected)
        except ValueError as exc:
            print(f'rejected {name}: {exc}')
        else:
            raise RuntimeError(f'accepted {name} mutant')


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
