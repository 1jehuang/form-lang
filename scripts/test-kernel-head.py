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
    root = CHECK['obligation'](rows, *pcs)
    prefix = root[:root.index('theorem khExtent')]
    if goal == 'khBypass':
        prefix = prefix.replace('import KernelHeadRestore\n', '')
        theorem = ('theorem khBypass : Holds (notB (keBranches '
                   '(keAllow khFirst khAnswer khDrop khRetry) khBefore khFirst)) := decide')
    else:
        theorem, = [line for line in root.splitlines() if line.startswith(f'theorem {goal} ')]
    path = Path('FormLang/KernelHeadMutation.form')
    (work / path).write_text(prefix + theorem + '\n')
    result = subprocess.run(['./form', '--check', path], cwd=work, env={'PATH': ''},
                            capture_output=True, text=True)
    if goal == 'khBypass':
        passed = (result.returncode == 0 and not result.stderr and
                  'checked khBypass by term' in result.stdout.splitlines())
    else:
        line = prefix.count('\n') + 1
        expected = f'{path}:{line}: declaration {goal} failed type checking\n'
        passed = result.returncode == 1 and not result.stdout and result.stderr == expected
    if not passed:
        raise SystemExit(f'{goal}: unexpected verdict {result.returncode}\n' +
                         (result.stdout + result.stderr)[-600:])
    print(f'PASS: {goal}', flush=True)


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: test-kernel-head.py')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copy2(ROOT / 'form', work / 'form')
        shutil.copytree(ROOT / 'bootstrap', work / 'bootstrap')
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean'))
        test(work, 'khBypass', 'wh_expr:\nif k >= 2499800 goto wh_drop',
             'wh_expr:\nif k >= 2499800 goto lazy_pop')
        test(work, 'khBytes', 'if node != [1596467] goto wh_drop', 'if node != [1596466] goto wh_drop')
        test(work, 'khMissBytes', 'wh_drop:\nnode = [1596464]', 'wh_drop:\nnode = [1596465]')


if __name__ == '__main__':
    main()
