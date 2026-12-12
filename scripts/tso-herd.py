#!/usr/bin/env python3
"""Compare projected final states. See FormLang/Experiments/TsoHerd.lean for scope."""

import json
import os
from pathlib import Path
import re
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
CAS = 'lock cmpxchgq (%rdi),%rbx | lock cmpxchgq (%rdi),%rbx ;'
ADD = 'lock addq %rbx,(%rdi) | lock addq %rbx,(%rdi) ;'
LOAD = '\nmovq (%rsi),%rcx | movq (%rsi),%rcx ;'
STORE = 'movq %rbx,(%rdi) | movq %rbx,(%rdi) ;\n'
LOCKED = {
    'CasRace': ('0:rax 1:rax', CAS),
    'CasSB': ('0:rcx 1:rcx 0:rax 1:rax', CAS + LOAD),
    'CasFailSB': ('0:rcx 1:rcx 0:rax 1:rax', STORE + CAS + LOAD),
    'XaddRace': ('', ADD),
    'XaddSB': ('0:rcx 1:rcx', ADD + LOAD),
}
CASES = {
    **LOCKED,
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


def project_xadd(dot, stdout, states, race):
    # No dataflow out of the XADD source register except our observation.
    # Recover it per execution, before deduplication: the contended test
    # has two distinct old-value pairs for the same final memory table row.
    graphs = dot.split('digraph G {')[1:]
    if not graphs or f'Positive: {len(graphs)} Negative: 0' not in stdout.splitlines():
        raise ValueError('incomplete herd execution graphs')
    memory, = {row[:2] for row in states}
    projected = set()
    for graph in graphs:
        pairs = re.findall(r'(eiid\d+) -> (eiid\d+) \[label="pair"', graph)
        if len(pairs) != 2:
            raise ValueError('missing CAT rmw pair')
        old, loads = [], []
        for cpu, loc in enumerate('xx' if race else 'xy'):
            def event(action, address, suffix, index):
                pattern = (rf'(eiid\d+) \[label="\w+: {action}\[{address}\]{suffix}q=(\d+)'
                           rf'\\lproc:P{cpu} poi:{index}\\l')
                (node, value), = re.findall(pattern, graph)
                return node, int(value)

            read, before = event('R', loc, r'\*', 0)
            write, after = event('W', loc, r'\*', 0)
            if (read, write) not in pairs or after != before + 1:
                raise ValueError('invalid locked increment')
            old.append(before)
            if not race:
                loads.append(event('R', 'yx'[cpu], '', 1)[1])
        projected.add((*memory, *loads, *old))
    if {row[:-2] for row in projected} != states:
        raise ValueError('execution graphs disagree with herd state table')
    return projected


def herd_states(directory, name, probes, code, expected=0, diagnostic=False):
    threads = ' | '.join(f'P{i}' for i in range(code.splitlines()[0].count('|') + 1))
    initial = '0:EBX=1; 1:EBX=1;' if name == 'Exchange' else ''
    arch, model, options = 'X86', 'x86tso.cat', []
    race = name.endswith('Race')
    if name in LOCKED:
        arch, model = 'X86_64', 'x86tso-mixed.cat'
        initial = ''.join(f'{i}:rdi={loc}; {i}:rsi={"yx"[i]}; {i}:rbx=1; {i}:rax={expected}; '
                          for i, loc in enumerate('xx' if race else 'xy'))
    if diagnostic:
        model = Path(directory) / 'diagnostic.cat'
        model.write_text('"diagnostic"\ninclude "x86tso-mixed.cat"\nacyclic rf | rmw\n')
    if name.startswith('Xadd'):
        model = Path(directory) / 'projection.cat'
        model.write_text('"projection"\ninclude "x86tso-mixed.cat"\nshow rmw as pair\n')
        options = ['-show', 'all', '-o', directory]
    path = Path(directory) / f'{name}.litmus'
    path.write_text(f'''{arch} {name}
{{x=0; y=0; {initial}}}
{threads} ;
{code}
locations [{';'.join(['x', 'y', *probes.split()])};]
''')
    # herd can exit successfully even after a parse error. Fail closed.
    run = subprocess.run([HERD, '-model', model, *options, path], capture_output=True, text=True)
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
    if name.startswith('Xadd'):
        dot = path.with_suffix('.dot').read_text()
        result = project_xadd(dot, run.stdout, states, race)
        try:
            project_xadd(dot.replace('label="pair"', 'label="deleted"', 1), run.stdout, states, race)
        except ValueError as exc:
            if str(exc) != 'missing CAT rmw pair':
                raise
            print(f'Control rejected: {name} missing rmw edge')
        else:
            raise AssertionError('missing rmw edge survived')
        return result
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
            scope = ' (LOCK ADD event projection)' if name.startswith('Xadd') else ''
            print(f'{name}: {len(herd)} states agree{scope}')

        # Both CAS instructions now expect 2 on a zero word. Neither succeeds.
        mutant = herd_states(directory, 'CasRace', *LOCKED['CasRace'], expected=2)
        if mutant != {(0, 0, 0, 0)} or mutant & lean['CasRace']:
            raise AssertionError('CAS expected-value mutant not distinguished')
        print('Control rejected: CasRace wrong expected value')

        # Separate from all agreement tests. See the Lean example for CAS(1,1).
        raw = herd_states(directory, 'CasRace', *LOCKED['CasRace'], expected=1)
        strict = herd_states(directory, 'CasRace', *LOCKED['CasRace'], expected=1, diagnostic=True)
        if strict != {(0, 0, 0, 0)} or raw not in (strict, strict | {(1, 0, 1, 1)}):
            raise AssertionError(f'unexpected CAS(1,1) diagnostic: {raw}, {strict}')
        print(f'CAS(1,1) diagnostic outside suite: herd-only rf|rmw cycles: {sorted(raw-strict)}')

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
