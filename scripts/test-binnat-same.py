#!/usr/bin/env python3
"""Check knEq results and reject an incorrect branch in the actual proof root."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def word(x, padding=0):
    tail = '(n0 ' * padding + 'nz' + ')' * padding
    for bit in format(x, 'b') if x else '':
        tail = f'(n{bit} {tail})'
    return tail


def copy_module(directory, name):
    path = directory / (name + '.form')
    if path.exists():
        return
    source = (ROOT / 'FormLang' / path.name).read_text()
    path.write_text(source)
    for line in source.splitlines():
        if line.startswith('import '):
            copy_module(directory, line.split()[1])


def check(path, reject=False):
    result = subprocess.run([ROOT / 'form', '--check', path], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode <= 0 or 'bn_same' not in result.stdout:
            raise SystemExit('expected bn_same rejection:\n' + result.stdout[-500:])
    elif result.returncode:
        raise SystemExit(result.stdout[-500:])


with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    copy_module(directory, 'KPrintAccN')
    cases = [(0, 1, 0, 0), (0, 0, 0, 5), (3, 4, 3, 2), (1, 0, 9, 0),
             (9, 0, 1, 0), (0x401000, 0, 0x401001, 0),
             (0x401001, 0, 0x401000, 0), (0x401000, 3, 0x401000, 0)]
    lines = ['import KPrintAccN']
    for i, (a, pa, b, pb) in enumerate(cases):
        bit = 'yes' if a == b else 'no'
        lines.append(f'theorem sameCase{i} : Eq Bit (knEq {word(a, pa)} '
                     f'{word(b, pb)}) {bit} := eq_refl {bit}')
    probe = directory / 'SameCases.form'
    probe.write_text('\n'.join(lines) + '\n')
    check(probe)
    module = directory / 'BinNatSame.form'
    module.write_text(module.read_text().replace('beqB yes (low b)', 'beqB no (low b)'))
    check(module, reject=True)
