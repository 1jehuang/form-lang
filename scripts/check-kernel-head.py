#!/usr/bin/env python3
"""Check all head-reducer edges and both return blocks in the actual rebuilt ISA."""
import argparse
import os
from pathlib import Path
import re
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
    source = []
    tail = 'prNil'
    for stop in range(len(rows), 0, -64):
        start = max(stop - 64, 0)
        for row in reversed(rows[start:stop]):
            fields = ' '.join(f'khW{v}' for v in row)
            tail = f'(prCons (prRow {fields}) {tail})'
        var = f'{name}_{start}' if start else name
        source.append(f'def {var} : Program := {tail}')
        tail = var
    return '\n'.join(source)


def obligation(rows, first, right, answer, drop, end, pop, retry):
    if not pop < retry < first < right < answer or drop != answer + 27 or end != drop + 7:
        raise ValueError('unexpected guard layout')
    words = sorted({v for row in rows[first:end] for v in row})
    constants = '\n'.join(f'def khW{i} : N := {num(i)}' for i in words)
    # The magnitude comes from the labels independently of the actual jump.
    # Binary addition keeps the converted unary PC out of kernel reduction.
    return f'''import KernelHeadBranches
import KernelHeadReturn

{constants}
{quote(rows[first:answer], 'khBefore')}
{quote(rows[answer:drop], 'khActual')}
{quote(rows[drop:end], 'khMiss')}
def khFirst : N := {num(first)}
def khRight : N := {num(right)}
def khAnswer : N := {num(answer)}
def khDrop : N := {num(drop)}
def khPop : N := {num(pop)}
def khRetry : N := {num(retry)}
def khDistance : N := {num(answer + 26 - pop)}
def khBack : N := {num(drop + 6 - retry)}
theorem khExtent : Eq Nat (add (val khFirst) (prLen khBefore)) (val khAnswer) :=
  beq_sound (add (val khFirst) (prLen khBefore)) (val khAnswer) decide
theorem khAdjacent : Eq Nat (add (val khAnswer) kh27) (val khDrop) :=
  beq_sound (add (val khAnswer) kh27) (val khDrop) decide
theorem khEntered : And (Lt (val khFirst) (val khRight)) (Lt (val khRight) (val khAnswer)) :=
  @and_intro (Lt (val khFirst) (val khRight)) (Lt (val khRight) (val khAnswer)) decide decide
theorem khScan : Holds (keBranches (keAllow khFirst khAnswer khDrop khRetry) khBefore khFirst) := decide
def khAllowed (i : Nat) : Prop := And (Lt (val khPop) i)
    (KeDest (val khFirst) (val khAnswer) (val khDrop) (val khRetry) i)
theorem khConfined : KaRegion khAllowed khBefore (val khFirst) :=
  ka_region khAllowed khBefore (val khFirst) decide
    (ke_branches khBefore khFirst khAnswer khDrop khRetry khPop decide decide decide khExtent khScan)
theorem khBytes : Eq Program (khCode khDistance) khActual := eq_refl khActual
theorem khPC : Eq Nat (add (val khAnswer) kh26) (add (val khPop) (khMag khDistance)) :=
  @eq_trans Nat (add (val khAnswer) kh26) (val (nadd khAnswer {num(26)})) (add (val khPop) (khMag khDistance))
    (@eq_symm Nat (val (nadd khAnswer {num(26)})) (add (val khAnswer) kh26) (nadd_sound khAnswer {num(26)}))
    (nadd_sound khPop khDistance)
theorem khChecked : khContractRam khActual (val khAnswer) (val khPop) :=
  khBytes (fun (p : Program) => khContractRam p (val khAnswer) (val khPop))
    (khGuardRam (val khAnswer) (val khPop) khDistance decide decide khPC)
theorem khMissBytes : Eq Program (khRestoreCode khBack) khMiss := eq_refl khMiss
theorem khBackPC : Eq Nat (add (val khDrop) kh6) (add (val khRetry) (khMag khBack)) :=
  @eq_trans Nat (add (val khDrop) kh6) (val (nadd khDrop {num(6)})) (add (val khRetry) (khMag khBack))
    (@eq_symm Nat (val (nadd khDrop {num(6)})) (add (val khDrop) kh6) (nadd_sound khDrop {num(6)}))
    (nadd_sound khRetry khBack)
theorem khMissChecked : khRestoreContract khMiss (val khDrop) (val khRetry) :=
  khMissBytes (fun (p : Program) => khRestoreContract p (val khDrop) (val khRetry))
    (kh_restore (val khDrop) (val khRetry) khBack decide decide khBackPC)
theorem khReturned : KhReturn khActual khMiss (val khAnswer) (val khDrop) (val khPop) (val khRetry) :=
  kh_return khActual khMiss (val khAnswer) (val khDrop) (val khPop) (val khRetry)
    khAdjacent decide decide khChecked khMissChecked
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
        (work / 'FormLang').mkdir()
        for source in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(source, work / 'FormLang' / source.name)
        root = Path('FormLang/KernelHeadGuardActual.form')
        (work / root).write_text(obligation(rows, *pcs))
        result = subprocess.run(['./form', '--check', root], env={'PATH': ''}, cwd=work,
                                capture_output=True, text=True)
        goals = ('khExtent', 'khAdjacent', 'khEntered', 'khScan', 'khConfined',
                 'khBytes', 'khChecked', 'khMissBytes', 'khMissChecked', 'khReturned')
        receipt = result.stdout.splitlines()
        if (result.returncode or result.stderr or
                any(not re.fullmatch(r'checked [^ ]+ by term', line) for line in receipt) or
                any(receipt.count(f'checked {g} by term') != 1 for g in goals)):
            raise SystemExit((result.stdout + result.stderr)[-600:])
        print('module 11 checked: wh_left=%d wh_right=%d wh_answer=%d wh_drop=%d '
              'end=%d lazy_pop=%d lazy_spines=%d' % tuple(pcs))


if __name__ == '__main__':
    main()
