#!/usr/bin/env python3
"""Native architecture contracts on two independent increment procedures."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

FORM = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'form'
WORD = next(line for line in (Path(__file__).resolve().parents[1] / 'scripts/kernel/Words.form').read_text().splitlines(True) if line.startswith('def W64 '))
OPS = '''(V R : Type1) (n : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)'''
ZERO = '0' * 64
DIFF = 'architecture contract differs; computed SHA256: '
MODES = ('--check', '--assembly-set', '--model', '--proof-frame', '--assembly', '--cost')


def digest(text):
    return sha256(text.encode()).hexdigest()


def fixture(work, *, comment='', body='plus x one', equation='plus x one', law=True, delta=1, static='', temporary=False):
    profile = 'architecture 2\n'
    for name, proc in [('A', 'bump'), ('B', 'unused')]:
        lib = 'Step' + name
        expr = body if name == 'B' else 'plus x one'
        rhs = equation if name == 'B' else 'plus x one'
        args = '(V : Type1) (plus : V -> V -> V) (x one : V)'
        math = WORD + f'def step {args} : V := {expr}\n'
        (work / f'{lib}.form').write_text(math)
        claim = f'forall {args} (P : V -> Prop), P (step V plus x one) -> P ({rhs})'
        source = (f'import {lib}\nsystem implements Model\nproc {proc} x\nx = x + {delta if name == "B" else 1}\nreturn x\nend\n'
                  f'def plan {OPS} (x : V) : R := ret (step V plus x (n 0x1))\n'
                  f'theorem {proc}Law : {claim} := fun {args} (P : V -> Prop) (h : P (step V plus x one)) => h\n')
        if name == 'B':
            source = source.replace('system implements Model\n', 'system implements Model\n' + static)
            if temporary:
                source = source.replace(f'x = x + {delta}\nreturn x',
                                        f'local y\ny = x + {delta}\nreturn y')
            source += comment
        (work / f'{name}.form').write_text(source)
        stamp = digest(f'{name}\0{source}\0{lib}\0{math}\0')
        profile += (f'module {name} {stamp}\nproc {proc} 1 -----/-----\n'
                    f'flow {proc} plan\n')
        if name == 'A' or law:
            profile += f'law {proc}Law : {claim}\n'
    return profile


def exercise(work):
    def run(profile, key=None, mode='--check', *, reject='', skip=False):
        (work / 'Model.form').write_text(profile)
        args = [FORM, mode]
        if key is not None:
            suffix = ':' + key if key else ''
            args += ['--architecture', f'2:{digest(profile)}{suffix} A B']
        if skip:
            args.append('--unverified')
        args.append(work / 'A.form')
        with tempfile.TemporaryDirectory(dir=work) as directory:
            if mode == '--assembly-set':
                args.append(directory)
            if mode in ('--proof-frame', '--assembly'):
                args.append(Path(directory) / 'out')
            result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=45)
            files = {p.name for p in Path(directory).iterdir()}
            if reject:
                assert result.returncode == 1 and reject in result.stderr, result
                assert not files and not (mode == '--model' and result.stdout), result
            else:
                assert result.returncode == 0, result
                if mode == '--assembly-set':
                    assert files == {'A.s', 'B.s'}, files
                    return (Path(directory) / 'B.s').read_bytes()
                if mode in ('--proof-frame', '--assembly'):
                    assert files == {'out'} and (Path(directory) / 'out').stat().st_size > 0
                if mode == '--model':
                    assert result.stdout.startswith('assembly 1 '), result
            return result.stderr

    base = fixture(work)
    run(base, '')
    error = run(base + f'contract {ZERO}\n', ZERO, reject=DIFF)
    key = re.search(re.escape(DIFF) + r'([0-9a-f]{64})\b', error)[1]
    footer = f'contract {key}\n'
    sealed = base + footer
    for mode in MODES:
        run(sealed, key, mode)
        run(sealed, '', mode, reject='requires verified laws')
        if mode != '--assembly-set':
            run(sealed, None, mode)
    run(base, key, reject='architecture')
    run(sealed, ZERO, reject='architecture')
    run(sealed, skip=True, reject='requires verified laws')
    for bad in (key[:-1], 'A' * 64, ZERO):
        run(base + f'contract {bad}\n', reject='architecture')
    run(fixture(work, law=False) + footer, key, reject='law')
    run(fixture(work, comment='# source only\n') + footer, key)
    # Different real assembly and closure, same authorized behavior. A
    # contract that merely re-hashed the whole implementation would fail.
    original = run(fixture(work) + footer, key, '--assembly-set')
    alternate = run(fixture(work, temporary=True) + footer, key, '--assembly-set')
    assert original and alternate and original != alternate
    run(fixture(work, temporary=True, delta=2) + footer, key, '--assembly-set',
        reject='declaration ArchFlow_unused failed type checking')

    # These peers pass ordinary checking. A second approval is required
    # for a change in a theorem, imported definition or static environment.
    for changed in [dict(equation='step V plus x one'), dict(body='(fun (v : V) => v) (plus x one)'),
                    dict(static='space scratch 16\n'), dict(static='string status "accepted"\n'),
                    dict(static='const Cap 5\n')]:
        mutant = fixture(work, **changed)
        run(mutant, '')
        for mode in MODES:
            run(mutant + footer, key, mode, reject=DIFF)
            if mode != '--assembly-set':
                run(mutant + footer, None, mode, reject=DIFF)
    run(fixture(work, delta=2) + footer, key, reject='declaration ArchFlow_unused failed type checking')
    run(fixture(work, body='x'), '', reject='declaration unusedLaw failed type checking')
    run(fixture(work) + footer, key)
    print('architecture contract: both peers checked, mutations rejected, original restored')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp).resolve())
