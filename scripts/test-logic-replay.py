"""Replay every non-term library proof with LogicLedger.module_sound.

Run after `lake build FormLang.Stage2.LogicLedger`. The RV64 module reader
and parser must agree with the Python oracles. Separately retain the original
statements (including names, binders and ledger paths erased by packing).
Only numeric syntax trees, directives and frame words go to Lean, never code.
"""
from collections import deque
import importlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import form_logic
import form_source

native = importlib.import_module('native-build')
terms = importlib.import_module('test-term-replay')
COMPILER = native.ROOT/'bootstrap/native.elf'
LOGIC = re.compile(rb'theorem\s+(\w+)\s*:\s*(.+?)\s+by\s+logic\s+(.+)')


def inventory():
    """Cross-check a fresh declaration scan against the term audit's exclusions."""
    modules = {}
    for path in sorted((native.ROOT/'FormLang').glob('*.form')):
        data = native.sibling(path, native.MAX_TEXT)
        local = [line for line in form_source.declarations(data)
                 if line.split(None, 1)[0] != b'import']
        claims = [m.groups() for line in local if (m := LOGIC.fullmatch(line))]
        if claims:
            modules[path] = data, local, claims
    actual = {path.stem: len(claims) for path, (_, _, claims) in modules.items()}
    expected = {name: m.other for name, m in terms.inventory().items() if m.other}
    if actual != expected or not {'Ledger', 'BoundLedger'} <= actual.keys():
        raise AssertionError(f'logic declarations {actual} vs non-term inventory {expected}')
    return modules


def statement(text, ids):
    """Read LogicLedger.Expr independently of the oracle interner and frame."""
    tokens = deque(re.findall(rb'->|[A-Za-z_]\w*|\S', text))

    def take(expected=None):
        if not tokens or (expected is not None and tokens[0] != expected):
            raise ValueError(f'expected {expected!r} in {text!r}')
        return tokens.popleft()

    def ident(token):
        if not re.fullmatch(rb'[A-Za-z_]\w*', token):
            raise ValueError(f'expected identifier in {text!r}')
        return ids.setdefault(token, len(ids))

    def read(binder=None, level=0):
        # Both operators associate right. Forall extends all the way right.
        if level < 2:
            op, tag = ((b'->', 'imp'), (b'&', 'conj'))[level]
            left = read(binder, level+1)
            if tokens and tokens[0] == op:
                take()
                return {tag: {'a': left, 'b': read(binder, level)}}
            return left
        token = take()
        if token == b'(':
            result = read(binder)
            take(b')')
            return result
        if token == b'forall':
            if binder is not None:
                raise ValueError('nested index binder')
            variable = take()
            ident(variable)
            take(b'.')
            return {'extra': {'a': read(variable)}}
        if not tokens or tokens[0] != b'[':
            return {'name': {'p': ident(token)}}
        take()
        if token == b'Holds':
            path = []
            if tokens and tokens[0] != b']':
                path.append(ident(take()))
                while tokens and tokens[0] == b',':
                    take()
                    path.append(ident(take()))
            take(b']')
            return {'ledger': {'path': path}}
        if binder is None:
            raise ValueError('free predicate index')
        take(binder)
        take(b']')
        return {'extra': {'a': ident(token)}}

    claim = read()
    if tokens:
        raise ValueError(f'trailing tokens in {text!r}')
    return claim


def module(path, data, local, claims, work):
    # Imported files can only contribute explicit terms. Check the precise
    # non-term job order, names, expanded statements and tactics at the ABI.
    _, oracle = form_source.parse(b'\n'.join(local), proof_only_allowed=True)
    _, emitted = native.module(path, data, COMPILER, work)
    logical = [j for j in emitted if j[0] != 'term']
    if logical != [j for j in form_source.frames(oracle) if j[0] != 'term']:
        raise AssertionError(f'{path}: native module jobs differ from oracle')

    jobs, ids = {}, {}
    for (name, text, script), (rule, names, payload) in zip(claims, logical, strict=True):
        label = f'{path.stem}.{name.decode()}'
        if rule != 'logic' or names != [name.decode()] or name in jobs:
            raise AssertionError(f'{label}: missing, reordered or duplicate claim')
        claim = statement(text, ids)
        uses = []
        while use := re.match(rb'use\s+([A-Za-z_]\w*)\s*;\s*', script):
            uses.append(jobs[use[1]])
            script = script[use.end():]
        expanded, tactics = payload.split(b'\n')
        goal = claim
        for prior in reversed(uses):
            goal = {'imp': {'a': prior['claim'], 'b': goal}}
        if statement(expanded, ids) != goal or tactics != b'intro;'*len(uses) + script:
            raise AssertionError(f'{label}: incorrect use expansion')

        induction = re.fullmatch(rb'induction\s+([A-Za-z_]\w*)\s*;\s*(.+)', tactics)
        variable = induction[1] if induction else None
        reference = form_logic.logical_frame(expanded, induction[2] if induction else tactics, variable)
        frame = native.parse_logic(payload, COMPILER, work)
        if frame != reference:
            raise AssertionError(f'{label}: RV64 and oracle logic frames differ')
        jobs[name] = dict(name=len(jobs)+1, claim=claim, uses=[j['name'] for j in uses],
                          inductOn=ids[variable] if variable else None,
                          frame=[w for w, in struct.iter_unpack('<Q', frame)])
    return jobs


def controls(modules):
    ledger = modules['Ledger']
    # These stale claims and dependencies all leave raw address checking green.
    stale = statement(b'(A -> P) -> A & B -> Q', {})
    yield 'stale conclusion', [ledger[b'weaken'] | {'claim': stale}], 'raw-ok'
    yield 'missing use', [ledger[b'reversed']], 'raw-ok'
    wrong = ledger[b'reversed'] | {'uses': [ledger[b'weaken']['name']]}
    yield 'wrong imported claim', [ledger[b'weaken'], wrong], 'raw-ok'
    yield 'duplicate name', [ledger[b'holds_nil']]*2, 'raw-ok'
    yield 'missing induction', [ledger[b'decompose'] | {'inductOn': None}], 'raw-ok'

    # Change the actual specialization, not the private index-zero template.
    # The stack still sees identical pointers. The labels must catch the lie.
    close = modules['BoundLedger'][b'close']
    words = close['frame'].copy()
    i = next(i for i in range(2+3*words[0], len(words)-2, 3)
             if words[i] == 4 and words[i+2] > 0)
    words[i+2] += 1
    yield 'wrong quantifier witness', [close | {'frame': words}], 'raw-ok'

    unit = ledger[b'holds_nil']
    words = unit['frame'].copy()
    words[3+3*(words[0]-1)] = 0  # exact 0
    yield 'bad hypothesis', [unit | {'frame': words}], 'raw-reject'


def check(work, cases, accept):
    files, expected = [], []
    for i, (label, jobs, raw) in enumerate(cases):
        path = work/f'module{i}.json'
        path.write_text(json.dumps(jobs))
        files.append(path)
        ids = ' '.join(str(j['name']) for j in jobs)
        expected.append((label, f'{"ok" if accept else "reject"} {raw} {ids}'))
    result = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/LogicReplay.lean', *files],
                            cwd=native.ROOT, text=True, stdout=subprocess.PIPE, timeout=180)
    lines = result.stdout.splitlines()
    if len(lines) != len(expected):
        raise AssertionError((result.returncode, result.stdout))
    for (label, verdict), actual in zip(expected, lines):
        if actual != verdict:
            raise AssertionError(f'{label}: expected {verdict}, got {actual}')
    if result.returncode != (0 if accept else 1):
        raise AssertionError(f'unexpected logic replay exit {result.returncode}')


def test(work):
    modules = {p.stem: module(p, *source, work) for p, source in inventory().items()}
    positive = [(name, list(jobs.values()), 'raw-ok') for name, jobs in modules.items()]
    negative = list(controls(modules))
    check(work, positive, True)
    check(work, negative, False)
    count = sum(map(len, modules.values()))
    print(f'PASS: {count} non-term claims in {len(modules)} FormLang modules, '
          f'exact RV64/oracle jobs and frames, Lean kernel module_sound proofs')
    print(f'PASS: {len(negative)} logic rejection controls, '
          f'{sum(raw == "raw-ok" for _, _, raw in negative)} accepted by raw stack checking')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
