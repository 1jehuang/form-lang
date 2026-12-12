#!/usr/bin/env python3
"""Compare projected final states. See FormLang/Experiments/TsoHerd.lean for scope."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERD = os.getenv('HERD7') or shutil.which('herd7') or Path.home() / '.opam/herd/bin/herd7'
PAIR = '0:EAX 1:EAX'
FENCED = '''MOV [x],$1 | MOV [y],$1 ;
MFENCE | MFENCE ;
MOV EAX,[y] | MOV EAX,[x] ;'''

# Each column is one processor. Probe order matches the Lean suite.
CASES = {
    'SB': (PAIR, '''MOV [x],$1 | MOV [y],$1 ;
MOV EAX,[y] | MOV EAX,[x] ;'''),
    'OneFence': (PAIR, FENCED.replace('MFENCE | MFENCE', 'MFENCE | ')),
    'TwoFences': (PAIR, FENCED),
    'SysFence': (PAIR, FENCED),
    'Exchange': (PAIR + ' 0:EBX 1:EBX', '''XCHG [x],EBX | XCHG [y],EBX ;
MOV EAX,[y] | MOV EAX,[x] ;'''),
    'MP': ('1:EAX 1:ECX', '''MOV [x],$1 | MOV EAX,[y] ;
MOV [y],$1 | MOV ECX,[x] ;'''),
    'LB': (PAIR, '''MOV EAX,[x] | MOV EAX,[y] ;
MOV [y],$1 | MOV [x],$1 ;'''),
    'IRIW': ('2:EAX 2:ECX 3:EAX 3:ECX', '''MOV [x],$1 | MOV [y],$1 | MOV EAX,[x] | MOV EAX,[y] ;
           |            | MOV ECX,[y] | MOV ECX,[x] ;'''),
    'PlainInc': (PAIR, '''MOV EAX,[x] | MOV EAX,[x] ;
ADD EAX,$1 | ADD EAX,$1 ;
MOV [x],EAX | MOV [x],EAX ;'''),
    'Forward': ('0:EAX 0:ECX 1:EAX 1:ECX', '''MOV [x],$1 | MOV [y],$1 ;
MOV EAX,[x] | MOV EAX,[y] ;
MOV ECX,[y] | MOV ECX,[x] ;'''),
}


def lean_states():
    subprocess.run(['lake', 'build', 'FormLang.Experiments.TsoHerd'], cwd=ROOT, check=True)
    text = subprocess.check_output(['lake', 'env', 'lean', '--run',
                                    'FormLang/Experiments/TsoHerd.lean'], cwd=ROOT, text=True)
    results = {}
    for line in text.splitlines():
        name, data = line.split(' ', 1)
        if name in results:
            raise ValueError(f'duplicate Lean test {name}')
        results[name] = set(map(tuple, json.loads(data)))
    if results.keys() != CASES.keys():
        raise ValueError(f'test inventory differs: {results.keys() ^ CASES.keys()}')
    return results


def herd_states(directory, name, probes, code):
    threads = ' | '.join(f'P{i}' for i in range(code.splitlines()[0].count('|') + 1))
    initial = '0:EBX=1; 1:EBX=1;' if name == 'Exchange' else ''
    path = Path(directory) / f'{name}.litmus'
    path.write_text(f'''X86 {name}
{{x=0; y=0; {initial}}}
{threads} ;
{code}
locations [x;y;{';'.join(probes.split())};]
''')
    # herd can exit successfully even after a parse error. Fail closed.
    run = subprocess.run([HERD, '-model', 'x86tso.cat', path], capture_output=True, text=True)
    lines = run.stdout.splitlines()
    if run.returncode or run.stderr or lines[:1] != [f'Test {name} Required']:
        raise RuntimeError(f'{name}: {run.stderr}\n{run.stdout}')
    rows = lines[2:lines.index('Ok')]
    keys = ['[x]', '[y]', *probes.split()]
    states = set()
    for row in rows:
        fields = dict(item.strip().split('=') for item in row.removesuffix(';').split(';'))
        if fields.keys() != set(keys) or row.count(';') != len(keys):
            raise ValueError(f'{name}: unexpected locations: {row}')
        states.add(tuple(int(fields[key]) for key in keys))
    if not states or len(states) != len(rows) or lines[1] != f'States {len(states)}':
        raise ValueError(f'{name}: incomplete state table: {run.stdout}')
    return states


def compare(name, lean, herd):
    if lean != herd:
        raise AssertionError(f'{name}: Lean only {sorted(lean-herd)}, herd only {sorted(herd-lean)}')


def main():
    lean = lean_states()
    subprocess.run([HERD, '-version'], check=True)
    with tempfile.TemporaryDirectory() as directory:
        for name, (probes, code) in CASES.items():
            herd = herd_states(directory, name, probes, code)
            compare(name, lean[name], herd)
            print(f'{name}: {len(herd)} states agree')

        # Alter only the herd program. The second mutant preserves the count.
        for name, mutant, deleted, added in [
            ('TwoFences', CASES['OneFence'][1], set(), {(1, 1, 0, 0)}),
            ('MP', 'MOV [x],$1 | MOV ECX,[y] ;\nMOV [y],$1 | MOV EAX,[x] ;',
             {(1, 1, 0, 1)}, {(1, 1, 1, 0)}),
        ]:
            herd = herd_states(directory, name, CASES[name][0], mutant)
            try:
                compare(name, lean[name], herd)
            except AssertionError as mismatch:
                if lean[name] - herd != deleted or herd - lean[name] != added:
                    raise
                print(f'Control rejected: {mismatch}')
            else:
                raise AssertionError(f'{name} mutant survived')


if __name__ == '__main__':
    main()
