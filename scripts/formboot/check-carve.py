"""Compare the linked function in each boot container against the Lean literal."""
from pathlib import Path
import re
import subprocess
import sys


def check(path, expected, boundaries, name, section_name, low, high):
    report = subprocess.check_output(['readelf', '-WSl', '-s', path], text=True)
    rows = [line.split() for line in report.splitlines() if line.strip()]
    symbols = [r for r in rows if r[-1] == name]
    if len(symbols) != 1 or symbols[0][3:6] != ['FUNC', 'GLOBAL', 'DEFAULT']:
        raise ValueError(f'expected one global {name} function')
    sym = symbols[0]
    addr, size, section = int(sym[1], 16), int(sym[2]), int(sym[6])
    if size != len(expected) or not low <= addr < addr + size <= high:
        raise ValueError(f'wrong {name} size or address: {sym}')

    # Require the symbol section and the unique covering RX load to agree.
    user = re.findall(rf'^\s*\[\s*{section}\]\s+\.{section_name}\s+PROGBITS\s+'
                      r'(\w+)\s+(\w+)\s+(\w+)\s+\w+\s+AX\s', report, re.M)
    if len(user) != 1:
        raise ValueError(f'{name} not in executable .{section_name}')
    base, offset, length = (int(x, 16) for x in user[0])
    if not base <= addr < addr + size <= base + length:
        raise ValueError(f'{name} outside .{section_name}')
    loads = []
    for row in rows:
        if row[0] != 'LOAD':
            continue
        off, va, pa, filesz, memsz = (int(x, 16) for x in row[1:6])
        if any(start < addr + size and addr < start + memsz for start in (va, pa)):
            if not (row[6:-1] == ['R', 'E'] and pa == va and va <= addr and
                    addr + size <= va + filesz <= va + memsz):
                raise ValueError(f'unexpected load overlapping {name}')
            loads.append(off + addr - va)
    if loads != [offset + addr - base]:
        raise ValueError(f'ambiguous or missing file-backed {name}')
    actual = path.read_bytes()[loads[0]:loads[0] + size]
    if len(actual) != size:
        raise ValueError(f'truncated {name}')
    for i, (want, got) in enumerate(zip(expected, actual)):
        if want != got:
            raise ValueError(f'{name}+{i:#x}: expected {want:02x}, got {got:02x}')

    asm = subprocess.check_output(['objdump', '-m', 'i386:x86-64', '-d',
                                   '--no-show-raw-insn', f'--disassemble={name}', path], text=True)
    starts = [int(x, 16) - addr for x in re.findall(r'^\s*([0-9a-f]+):', asm, re.M)]
    if starts != boundaries:
        raise ValueError(f'{name} instruction boundaries disagree with Lean')
    return addr


if __name__ == '__main__':
    reference, kernel, boot = map(Path, sys.argv[1:])
    for suffix, name, section, lo, hi in [('', 'form_carve', 'user', 0x200000, 0x201000),
                                           ('.dispatch', 'form_dispatch', 'text', 0x100000, 0x200000)]:
        expected = Path(str(reference) + suffix).read_bytes()
        boundaries = list(map(int, Path(str(reference) + suffix + '.offsets').read_text().split()))
        try:
            args = (expected, boundaries, name, section, lo, hi)
            if check(kernel, *args) != check(boot, *args):
                raise ValueError(f'{name} moved during ELF conversion')
        except ValueError as error:
            sys.exit(f'FORM BOOT CERTIFICATE FAIL: {error}')
