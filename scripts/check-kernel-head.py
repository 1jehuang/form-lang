#!/usr/bin/env python3
"""Bind the checked wh_answer slice to a rebuild bundle and term.form snapshot."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ROW = struct.Struct('<4Q')


def module(path):
    data = path.read_bytes()
    pos = last = 0
    found = None
    while True:
        ident, count = struct.unpack_from('<QQ', data, pos)
        pos += 16
        end = pos + 8 * count
        if not ident:
            if end != len(data) or found is None:
                raise ValueError('bad resource extent or missing module 11')
            return found
        if not last < ident <= 63 or count % 4 or end > len(data):
            raise ValueError('invalid rebuild bundle')
        if ident == 11:
            found = list(ROW.iter_unpack(data[pos:end]))
        pos, last = end, ident


def layout(work, term, rows):
    # Ask the same compiler for three PC-relative relocations. Removing the
    # probe prefix must recover the complete module, including other jumps.
    lines = term.read_bytes().splitlines(keepends=True)
    labels = [b'wh_answer', b'wh_drop', b'lazy_pop']
    index, = [i for i, line in enumerate(lines) if line.startswith(b'registers ')]
    lines.insert(index + 1, b''.join(b'goto ' + name + b'\n' for name in labels))
    shutil.copytree(ROOT / 'bootstrap', work / 'bootstrap')
    (work / 'bootstrap/term.form').write_bytes(b''.join(lines))
    subprocess.run(['./form', '--rebuild', 'probe'], cwd=work, check=True)
    probe = module(work / 'probe.isa')
    if probe[3:] != rows:
        raise ValueError('module 11 differs from compiled source snapshot')
    pcs = []
    for i, (op, sign, mag, pad) in enumerate(probe[:3]):
        pc = i + mag - 3
        if (op, sign, pad) != (7, 0, 0) or not 0 <= pc < len(rows):
            raise ValueError('invalid label probe')
        pcs.append(pc)
    return pcs


def num(x):
    return 'nz' if not x else f'(n{x % 2} {num(x // 2)})'


def obligation(rows, answer, drop, pop):
    if not pop < answer or drop != answer + 27:
        raise ValueError('unexpected guard layout')
    block = rows[answer:drop]
    program = 'prNil'
    for row in reversed(block):
        fields = ' '.join(map(num, row))
        program = f'(prCons (prRow {fields}) {program})'
    # The magnitude comes from the labels independently of the actual jump.
    # Binary addition keeps the converted unary PC out of kernel reduction.
    return f'''import KernelHeadGuardRows

def khActual : Program := {program}
def khAnswer : N := {num(answer)}
def khPop : N := {num(pop)}
def khDistance : N := {num(answer + 26 - pop)}
theorem khBytes : Eq Program (khCode khDistance) khActual := eq_refl khActual
theorem khPC : Eq Nat (add (val khAnswer) kh26) (add (val khPop) (khMag khDistance)) :=
  @eq_trans Nat (add (val khAnswer) kh26) (val (nadd khAnswer {num(26)})) (add (val khPop) (khMag khDistance))
    (@eq_symm Nat (val (nadd khAnswer {num(26)})) (add (val khAnswer) kh26) (nadd_sound khAnswer {num(26)}))
    (nadd_sound khPop khDistance)
theorem khChecked : khContract khActual (val khAnswer) (val khPop) :=
  khBytes (fun (p : Program) => khContract p (val khAnswer) (val khPop))
    (khGuard (val khAnswer) (val khPop) khDistance decide decide khPC)
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bundle', type=Path)
    parser.add_argument('term', type=Path)
    args = parser.parse_args()
    rows = module(args.bundle)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copy2(ROOT / 'form', work / 'form')
        pcs = layout(work, args.term, rows)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean'))
        root = Path('FormLang/KernelHeadGuardActual.form')
        (work / root).write_text(obligation(rows, *pcs))
        result = subprocess.run(['./form', '--check', root], cwd=work, capture_output=True, text=True)
        if result.returncode or 'checked khChecked by term' not in result.stdout:
            raise SystemExit((result.stdout + result.stderr)[-600:])
        print('module 11 checked: wh_answer=%d wh_drop=%d lazy_pop=%d' % tuple(pcs))


if __name__ == '__main__':
    main()
