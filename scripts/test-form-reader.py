#!/usr/bin/env python3
"""Reader size limits each get their own error.

The root source and each imported module may hold 131072 bytes and the
import closure 1048576 source bytes. Before errors 303-305, an oversized
root said "could not read regular source file" and both import overflows
said "expected a regular sibling module", which hid the real cause.
There is no separate limit on the number of imports: 401 one-line
siblings check. A mutant whose file service reports an oversized input
as ordinary I/O error 5 must lose the specific messages."""
import shutil
import subprocess
import sys
import tempfile
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAD = ''.join('# ' + 'x' * 76 + '\n' for _ in range(1800))  # 142200 bytes
DEF = 'def {n} : Prop -> Prop := fun (p : Prop) => p\n'
ROOT_MSG = 'source file exceeds 131072 bytes'
MODULE_MSG = 'imported module exceeds 131072 bytes'
CLOSURE_MSG = 'import closure exceeds 1048576 source bytes'


def write_cases(d):
    (d/'BigRoot.form').write_text(PAD + DEF.format(n='r'))
    (d/'BigMod.form').write_text(PAD + DEF.format(n='m'))
    (d/'BigUse.form').write_text('import BigMod\n')
    small = PAD[:120000 - 120000 % 79]
    for i in range(9):
        (d/f'Sib{i}.form').write_text(small + DEF.format(n=f's{i}'))
    (d/'SibAll.form').write_text(''.join(f'import Sib{i}\n' for i in range(9)))
    for i in range(401):
        (d/f'Q{i}.form').write_text(DEF.format(n=f'q{i}'))
    (d/'QAll.form').write_text(''.join(f'import Q{i}\n' for i in range(401)))


def check(binary, path):
    return subprocess.run([binary, '--check', path], text=True,
                          capture_output=True, timeout=300)


def main(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp)
        write_cases(d)
        for name, msg in (('BigRoot', ROOT_MSG), ('BigUse', MODULE_MSG), ('SibAll', CLOSURE_MSG)):
            r = check(binary, d/f'{name}.form')
            assert r.returncode != 0 and msg in r.stderr, (name, r)
        r = check(binary, d/'QAll.form')
        assert r.returncode == 0 and 'checked q400 by term' in r.stdout, r
        print('PASS: oversized root, module and closure get their own errors; 401 imports check')
        # Mutant: the file service reports oversize as plain I/O error 5.
        shutil.copytree(ROOT/'bootstrap', d/'bootstrap')
        files = d/'bootstrap'/'files.form'
        text = files.read_text()
        old = '[50007] = 12\nif [54006] > size goto halt\n'
        assert text.count(old) == 1, 'mutation site not found'
        files.write_text(text.replace(old, '[50007] = 5\nif [54006] > size goto halt\n'))
        bad = d/'mutant'
        r = subprocess.run([binary, '--rebuild', bad], cwd=d, text=True,
                           capture_output=True, timeout=600)
        assert r.returncode == 0 and bad.exists(), r
        for name, msg in (('BigRoot', ROOT_MSG), ('BigUse', MODULE_MSG), ('SibAll', CLOSURE_MSG)):
            r = check(bad, d/f'{name}.form')
            assert r.returncode != 0 and msg not in r.stderr, (name, r)
        print('PASS: a file service without the oversize diagnostic loses them')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
