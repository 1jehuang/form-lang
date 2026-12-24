#!/usr/bin/env python3
"""Rebuild head reducer mutants as data. Only the original Form runs."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(ROOT / 'scripts/check-kernel-head.py')
TERM = ROOT / 'bootstrap/term.form'


def layout(work, term, rows):
    work.mkdir()
    shutil.copy2(ROOT / 'form', work / 'form')
    return CHECK['layout'](work, term, rows)


def test(work, goal, old, new):
    source = TERM.read_text()
    if source.count(old) != 1:
        raise AssertionError(f'expected one mutation site: {old}')
    term = work / 'bootstrap/term.form'
    term.write_text(source.replace(old, new))
    subprocess.run(['./form', '--rebuild', goal], cwd=work, env={'PATH': ''}, check=True)
    rows = CHECK['module'](work / f'{goal}.isa')
    if goal == 'khBypass':
        try:
            layout(work / 'stale', TERM, rows)
        except ValueError as exc:
            if 'differs from compiled source snapshot' not in str(exc):
                raise
            print('stale source rejected')
        else:
            raise AssertionError('accepted stale source')
    pcs = layout(work / f'{goal}-probe', term, rows)
    CHECK['write_module'](work / 'FormLang', rows, pcs)
    if goal == 'khBypass':
        # Prove the bypass is disallowed. A timeout on a positive check
        # would not establish that the decision procedure returned no.
        path = Path('FormLang/KernelHeadMutation.form')
        (work / path).write_text('import HeadModule\nimport KernelHeadBranches\n'
                                 'theorem khBypass : Holds (notB (keBranches '
                                 '(keAllow khFirst khAnswer khDrop khRetry) khBefore khFirst)) := decide\n')
        expect(work, goal, path)
    else:
        expect(work, goal)


def expect(work, goal, path=Path('FormLang/HeadLinked.form')):
    result = subprocess.run(['./form', '--check', path], cwd=work, env={'PATH': ''},
                            capture_output=True, text=True)
    if goal == 'khBypass':
        passed = (result.returncode == 0 and not result.stderr and
                  'checked khBypass by term' in result.stdout.splitlines())
    else:
        line, = [i for i, text in enumerate((work / path).read_text().splitlines(), 1)
                 if text.startswith(f'theorem {goal} ')]
        expected = f'{path}:{line}: declaration {goal} failed type checking\n'
        passed = result.returncode == 1 and not result.stdout and result.stderr == expected
    if not passed:
        raise SystemExit(f'{goal}: unexpected verdict {result.returncode}\n' +
                         (result.stdout + result.stderr)[-600:])
    print(f'PASS: {goal}', flush=True)


def walk_controls(work):
    # Keep the real tape intact. Both the relocation boundary and the
    # strict earlier visit in the public conclusion must be necessary.
    subprocess.run(['./form', '--rebuild', 'original'], cwd=work, env={'PATH': ''}, check=True)
    if (work / 'original').read_bytes() != (work / 'form').read_bytes():
        raise AssertionError('unreproducible host')
    rows = CHECK['module'](work / 'original.isa')
    pcs = layout(work / 'original-probe', TERM, rows)
    CHECK['write_module'](work / 'FormLang', rows, pcs)
    linked = work / 'FormLang/HeadLinked.form'
    claim = work / 'FormLang/HeadClaim.form'
    for path, goal, old, new in [
        (linked, 'khBase', '(prLen khFront) (val khFirst) :=', '(prLen khFront) (val khRight) :='),
        (claim, 'khLeftRequired', '(m : Nat) (v : ProgState) (c : Cost), Lt m n',
         '(m : Nat) (v : ProgState) (c : Cost), Lt n m'),
    ]:
        source = path.read_text()
        if source.count(old) != 1:
            raise AssertionError(f'expected one mutation site: {old}')
        path.write_text(source.replace(old, new))
        expect(work, goal, CHECK['ROOT_PROOF'] if path == claim else path.relative_to(work))
        path.write_text(source)
    # A receipt for the right name at an unrelated type does not suffice.
    source = linked.read_text()
    before, _ = source.split('theorem khRightAccept :')
    linked.write_text(before + 'theorem khRightAccept : Truth := truth\n')
    expect(work, 'khRightRequired', CHECK['ROOT_PROOF'])
    linked.write_text(source)


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: test-kernel-head.py')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copy2(ROOT / 'form', work / 'form')
        shutil.copytree(ROOT / 'bootstrap', work / 'bootstrap')
        CHECK['stage'](work)
        walk_controls(work)
        test(work, 'khBypass', 'wh_expr:\nif k >= 2499800 goto wh_drop',
             'wh_expr:\nif k >= 2499800 goto lazy_pop')
        test(work, 'khBytes', 'if node != [1596467] goto wh_drop', 'if node != [1596466] goto wh_drop')
        test(work, 'khMissBytes', 'wh_drop:\nnode = [1596464]', 'wh_drop:\nnode = [1596465]')


if __name__ == '__main__':
    main()
