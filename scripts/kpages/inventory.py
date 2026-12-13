"""Cross-check the pinned paired ELF exports against Lean's typed registry.

This is a build-time drift guard. It does not discover indirect branches,
local assembly targets, or prove the external readelf implementation.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def inventory():
    rows = subprocess.check_output(['lake', 'env', 'lean', '--run', 'scripts/PairedInventory.lean'],
                                   text=True).splitlines()
    expected = {}
    for line in rows:
        name, offset, size = line.split()
        if name in expected or int(size) <= 0:
            raise ValueError('invalid procedure registry')
        expected[name] = (int(offset), int(size))
    if not expected:
        raise ValueError('empty procedure registry')
    return expected


def verify(image, expected):
    report = subprocess.check_output(['readelf', '-Wls', image], text=True, env={**os.environ, 'LC_ALL': 'C'})
    loads, symbols = [], {}
    for line in report.splitlines():
        row = line.split()
        if not row:
            continue
        if row[0] == 'LOAD':
            off, va, pa, filesz, memsz = (int(v, 16) for v in row[1:6])
            loads.append((off, va, pa, filesz, memsz, row[6:-1]))
        elif len(row) >= 8 and row[0].endswith(':') and row[4] in ('GLOBAL', 'WEAK'):
            if row[6] == 'UND':
                raise ValueError('undefined external symbol')
            name = row[7]
            if name in symbols:
                raise ValueError('duplicate external symbol')
            symbols[name] = (int(row[1], 16), int(row[2]), row[3])
    # Exhaust the entire external inventory, including non-FUNC assembly and data.
    fixed = {'_start': 0x100010, 'stackA': 0x108000, 'stackB': 0x112000,
             'dataA': 0x107000, 'dataB': 0x111000}
    if set(symbols) != set(expected) | set(fixed):
        raise ValueError('unexpected external inventory')
    for name, addr in fixed.items():
        if symbols[name] != (addr, 0, 'NOTYPE'):
            raise ValueError(f'changed fixed export: {name}')
    for name, (offset, size) in expected.items():
        addr, actual, kind = symbols[name]
        covering = [load for load in loads if any(start < addr+size and addr < start+load[4]
                                                   for start in load[1:3])]
        if kind != 'FUNC' or actual != size or len(covering) != 1:
            raise ValueError(f'invalid function: {name}')
        off, va, pa, filesz, memsz, flags = covering[0]
        if (va != pa or flags != ['R', 'E'] or off+addr-va != offset or
                not va <= addr < addr+size <= va+filesz <= va+memsz):
            raise ValueError(f'wrong executable placement: {name}')


if __name__ == '__main__':
    image = Path(sys.argv[1]).resolve()
    expected = inventory()
    verify(image, expected)
    with tempfile.TemporaryDirectory() as directory:
        for option, value in [('--add-symbol', 'unexpected=.text:0,global,function'),
                              ('--strip-symbol', 'form_dispatch'),
                              ('--redefine-sym', 'form_reset=unexpected')]:
            candidate = Path(directory)/'mutant.elf'
            subprocess.run(['objcopy', option, value, image, candidate], check=True)
            try:
                verify(candidate, expected)
            except ValueError as error:
                if str(error) != 'unexpected external inventory':
                    raise
            else:
                raise RuntimeError(f'unchecked inventory mutation: {value}')
    print(f'PASS: {len(expected)} registered SERVICE functions, fixed exports, three inventory mutations')
