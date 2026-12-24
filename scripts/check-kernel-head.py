#!/usr/bin/env python3
"""Bind first-exit and return proofs to the complete rebuilt term-checker ISA."""
import argparse
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / 'scripts/kernel-head'
ROW = struct.Struct('<4Q')
ROOT_PROOF = Path('FormLang/HeadCheck.form')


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
    # Ask the same compiler for PC-relative relocations. Removing the
    # probe prefix must recover the complete module, including other jumps.
    lines = term.read_bytes().splitlines(keepends=True)
    labels = [b'wh_left', b'wh_right', b'wh_answer', b'wh_drop', b'eval_start',
              b'lazy_pop', b'lazy_spines']
    index, = [i for i, line in enumerate(lines) if line.startswith(b'registers ')]
    lines.insert(index + 1, b''.join(b'goto ' + name + b'\n' for name in labels))
    shutil.copytree(ROOT / 'bootstrap', work / 'bootstrap')
    (work / 'bootstrap/term.form').write_bytes(b''.join(lines))
    subprocess.run(['./form', '--rebuild', 'probe'], cwd=work, check=True, env={'PATH': ''})
    probe = module(work / 'probe.isa')
    if probe[len(labels):] != rows:
        raise ValueError('module 11 differs from compiled source snapshot')
    pcs = []
    for i, (op, sign, mag, pad) in enumerate(probe[:len(labels)]):
        pc = i + mag - len(labels)
        if (op, sign, pad) != (7, 0, 0) or not 0 <= pc < len(rows):
            raise ValueError('invalid label probe')
        pcs.append(pc)
    return pcs


def num(x):
    return 'nz' if not x else f'(n{x % 2} {num(x // 2)})'


def quote(rows, name):
    # Small chunks keep the parser spine shallow. Quote every word, not
    # just branch displacement hints from the assembler.
    tail = 'prNil'
    if not rows:
        yield f'def {name} : Program := prNil'
    for stop in range(len(rows), 0, -64):
        start = max(stop - 64, 0)
        for row in reversed(rows[start:stop]):
            fields = ' '.join(f'khW{v}' for v in row)
            tail = f'(prCons (prRow {fields}) {tail})'
        var = f'{name}_{start}' if start else name
        yield f'def {var} : Program := {tail}'
        tail = var


def quote_module(rows, first, right, answer, drop, end, pop, retry):
    if not pop < retry < first < right < answer or drop != answer + 27 or end != drop + 7:
        raise ValueError('unexpected guard layout')
    # Name words once. The return contract also uses literal register numbers,
    # addresses and row counts, independent of what we find in those fields.
    words = {v for row in rows for v in row} | {6, 11, 26, 1596465, 1596466, 1596467, 1596507}
    for i in sorted(words):
        yield f'def khW{i} : N := {num(i)}'
    for name, value in [('First', first), ('Right', right), ('Answer', answer), ('Drop', drop),
                        ('Pop', pop), ('Retry', retry), ('Distance', answer + 26 - pop),
                        ('Back', drop + 6 - retry)]:
        yield f'def kh{name} : N := {num(value)}'
    for name, lo, hi in [('Front', 0, first), ('Before', first, answer), ('Actual', answer, drop),
                         ('Miss', drop, end), ('Tail', end, len(rows))]:
        yield from quote(rows[lo:hi], 'kh' + name)
    yield ('def khJoined : Program := prAppend khFront (prAppend khBefore '
           '(prAppend khActual (prAppend khMiss khTail)))')


def write_module(folder, rows, pcs):
    # Split only between declarations. The native reader admits 128 KiB per
    # file, and the whole image must fit in one checked import closure.
    part = 0
    text = 'import ProgramImage\n'
    for line in quote_module(rows, *pcs):
        if len(text) + len(line) + 1 >= 128 * 1024:
            part += 1
            (folder / f'HeadRows{part}.form').write_text(text)
            text = f'import HeadRows{part}\n'
        text += line + '\n'
    (folder / 'HeadModule.form').write_text(text)


def stage(work):
    folder = work / 'FormLang'
    folder.mkdir()
    for base in (ROOT / 'FormLang', PROOFS):
        for source in base.glob('*.form'):
            shutil.copyfile(source, folder / source.name)
    # Do not accept a different proposition under the same theorem name.
    (work / ROOT_PROOF).write_text('''import HeadLinked
import HeadClaim

theorem khLeftRequired : khAccepts (val khFirst) := khLeftAccept
theorem khRightRequired : khAccepts (val khRight) := khRightAccept
''')
    return folder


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
        write_module(stage(work), rows, pcs)
        result = subprocess.run(['./form', '--check', ROOT_PROOF], env={'PATH': ''}, cwd=work,
                                capture_output=True, text=True)
        goals = ('khExtent', 'khAdjacent', 'khEntered', 'khScan', 'khConfined',
                 'khBytes', 'khChecked', 'khMissBytes', 'khMissChecked', 'khReturned',
                 'khBase', 'khExecution', 'khLeftAccept', 'khRightAccept',
                 'khLeftRequired', 'khRightRequired')
        receipt = result.stdout.splitlines()
        if (result.returncode or result.stderr or
                any(not re.fullmatch(r'checked [^ ]+ by term', line) for line in receipt) or
                any(receipt.count(f'checked {g} by term') != 1 for g in goals)):
            raise SystemExit((result.stdout + result.stderr)[-600:])
        print(f'module 11 checked: {len(rows)} rows, both first returns, '
              'wh_left=%d wh_right=%d wh_answer=%d wh_drop=%d '
              'end=%d lazy_pop=%d lazy_spines=%d' % tuple(pcs))


if __name__ == '__main__':
    main()
