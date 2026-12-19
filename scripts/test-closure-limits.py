#!/usr/bin/env python3
"""Capacity limits behind the 1 MiB import closure each get their own error.

A closure just over the old 786432-byte cap checks. Inside the 1048576-byte
closure budget four derived tables can still fill, each with its own error:
306 expanded proof jobs (1100000 words), 307 module name trie (957624
nodes), 308 term tokens (699999) and 309 term name trie (786432 nodes).
For each cap a mutant without that bound check must lose the message."""
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAD = ''.join('# ' + 'x' * 76 + '\n' for _ in range(1520))  # 120080 bytes
DEF = 'def {n} : Prop -> Prop := fun (p : Prop) => p\n'
CASES = {
    'JobAll': 'proof jobs too large',
    'TrieAll': 'module name trie full',
    'TokAll': 'too many term tokens',
    'NameAll': 'term name trie full',
}
# (case, file, bound checks to delete). The jobs cap is enforced by every
# module output check and again by the compiler, so delete all of them.
MUTANTS = (
    ('JobAll', 'module.form', 'goto jobs_full\n'),
    ('TrieAll', 'module.form', 'if heap >= 9999994 goto trie_full\n'),
    ('TokAll', 'parse.form', 'if tok >= 4699997 goto token_full\n'),
    ('NameAll', 'parse.form', 'if heap > 7845728 goto trie_full\n'),
)
COMPILE_JOBS = '[75] = 306\nif w > 1100000 goto halt\n'


def letters(rng, k):
    return ''.join(rng.choice('abcdefghijklmnopqrstuvwxyz') for _ in range(k))


def importer(d, name, stems):
    (d/f'{name}.form').write_text(''.join(f'import {s}\n' for s in stems))


def write_cases(d):
    rng = random.Random(1)
    for i in range(8):
        (d/f'Old{i}.form').write_text(PAD + DEF.format(n=f'o{i}'))
    importer(d, 'OldAll', [f'Old{i}' for i in range(8)])
    for i in range(9):  # long names are copied twice into the jobs
        body, size = [], 0
        while size < 115000:
            line = DEF.format(n='j' + letters(rng, 200))
            body.append(line)
            size += len(line)
        (d/f'Job{i}.form').write_text(''.join(body))
    importer(d, 'JobAll', [f'Job{i}' for i in range(9)])
    for i in range(8):  # about one trie node per declaration-name byte
        body, size = [], 0
        while size < 128000:
            line = 'def t' + letters(rng, 2000) + ' : Prop := True\n'
            body.append(line)
            size += len(line)
        (d/f'Trie{i}.form').write_text(''.join(body))
    importer(d, 'TrieAll', [f'Trie{i}' for i in range(8)])
    for i in range(8):  # one token per byte
        (d/f'Tok{i}.form').write_text(f'def k{i} : Prop := ' + '()' * 62000 + '\n')
    importer(d, 'TokAll', [f'Tok{i}' for i in range(8)])
    for i in range(8):  # one term trie node per identifier byte
        words = ' '.join('v' + letters(rng, 2000) for _ in range(64))
        (d/f'Name{i}.form').write_text(f'def u{i} : Prop := {words}\n')
    importer(d, 'NameAll', [f'Name{i}' for i in range(8)])


def check(binary, path):
    return subprocess.run([binary, '--check', path], text=True,
                          capture_output=True, timeout=600)


def main(binary):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp)
        write_cases(d)
        size = sum((d/f'Old{i}.form').stat().st_size for i in range(8))
        assert 786432 < size < 1048576, size
        r = check(binary, d/'OldAll.form')
        assert r.returncode == 0 and 'checked o7 by term' in r.stdout, r
        print(f'PASS: a {size}-byte closure over the old 786432 cap checks')
        for name, msg in CASES.items():
            r = check(binary, d/f'{name}.form')
            assert r.returncode != 0 and msg in r.stderr, (name, r.stderr[-300:])
        print('PASS: jobs, module trie, term token and term trie caps get errors 306-309')
        for name, source, line in MUTANTS:
            work = d/f'mutant-{name}'
            shutil.copytree(ROOT/'bootstrap', work/'bootstrap')
            path = work/'bootstrap'/source
            lines = path.read_text().split('\n')
            kept = [x for x in lines if not (x + '\n').endswith(line)]
            assert len(lines) - len(kept) >= 1, (name, 'mutation site not found')
            path.write_text('\n'.join(kept))
            if name == 'JobAll':
                compile_form = work/'bootstrap'/'compile.form'
                text = compile_form.read_text()
                assert text.count(COMPILE_JOBS) == 1, 'compile jobs check not found'
                compile_form.write_text(text.replace(COMPILE_JOBS, ''))
            bad = work/'form'
            r = subprocess.run([binary, '--rebuild', bad], cwd=work, text=True,
                               capture_output=True, timeout=600)
            assert r.returncode == 0 and bad.exists(), r
            r = check(bad, d/f'{name}.form')
            assert CASES[name] not in r.stderr, (name, 'mutant kept message')
            shutil.rmtree(work)
        print('PASS: each mutant without its bound check loses its message')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
