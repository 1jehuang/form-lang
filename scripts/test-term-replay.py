"""Replay the repository's explicit Form declarations, not a proof of term.form.

The RV64 parser must agree byte-for-byte with the Python syntax oracle. Lean
gets only those raw bytes, never source names, inferred types or verdicts.
This reference-only check needs QEMU and the pinned Lean toolchain.
"""
from dataclasses import dataclass
from graphlib import TopologicalSorter
import importlib
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import form_source
import form_terms

native = importlib.import_module('native-build')
COMPILER = native.ROOT/'bootstrap/native.elf'
LIBRARY = native.ROOT/'FormLang'


@dataclass
class Source:
    imports: list[str]
    program: bytes
    terms: dict[bytes, bytes]
    other: int


def inventory():
    modules = {}
    for path in sorted(LIBRARY.glob('*.form')):
        data = native.sibling(path, native.MAX_TEXT)
        imports, local = [], []
        for line in form_source.declarations(data):
            if line.split(None, 1)[0] == b'import':
                match = re.fullmatch(rb'import\s+([A-Za-z_]\w*)', line)
                if local or not match:
                    raise ValueError(f'{path}: invalid import')
                imports.append(match[1].decode())
            else:
                local.append(line)
        program, claims = (b'', {}) if imports and not local else form_source.parse(
            b'\n'.join(local), proof_only_allowed=True)
        terms = {name: claim.source for name, claim in claims.items()
                 if isinstance(claim, form_source.Term)}
        modules[path.stem] = Source(imports, program, terms, len(claims) - len(terms))
    if not all(name in modules and modules[name].terms for name in ('Equality', 'Core', 'Refine')):
        raise ValueError('missing explicit-term library roots')
    return modules


def batches(modules):
    """Pack independent roots, sharing imports in postorder, never their name scopes."""
    graph = {name: m.imports for name, m in modules.items()}
    imported = {child for children in graph.values() for child in children}
    for name in imported:
        if name not in modules:
            raise ValueError(f'missing sibling module {name}')
        if modules[name].program or modules[name].other:
            raise ValueError(f'{name}: import is not a pure explicit-term module')
    closures = {}
    for name in TopologicalSorter(graph).static_order():
        order = {}
        for child in graph[name]:
            order.update(closures[child])
        order[name] = modules[name]
        closures[name] = order

    def fits(group):
        entries = [item for m in group.values() for item in m.terms.items()]
        return (len(entries) == len({n for n, _ in entries}) <= 16384 and
                sum(len(line) + 1 for _, line in entries) <= native.MAX_CLOSURE + 1)

    groups = []
    for root in sorted(modules.keys() - imported):
        order = closures[root]
        if not any(m.terms for m in order.values()):
            continue
        if modules[root].program:
            # A reflected proof belongs to exactly one program snapshot.
            yield order
            continue
        for group in groups:
            if fits(group | order):
                group.update(order)
                break
        else:
            groups.append(order.copy())
    yield from groups


def fold(data, fmt):
    """Independent ordinary Form syntax for the three closed quotation atoms."""
    def field(word):
        expr = b'z'
        for bit in f'{word:b}'.lstrip('0'):
            expr = (b'(odd ' if bit == '1' else b'(even ') + expr + b')'
        return expr

    rows = list(struct.iter_unpack(fmt, data))
    if not rows:
        raise ValueError('empty quotation snapshot')
    tail = b'nil'
    for row in reversed(rows):
        tail = b'(row ' + b' '.join(map(field, row)) + b' ' + tail + b')'
    return (b'(fun (W : Type2) (I : Type3) (even : W -> W) (odd : W -> W) (z : W) '
            b'(row : ' + b'W -> '*len(rows[0]) + b'I -> I) (nil : I) => ' + tail + b')')


def library_frame(group, work):
    program = next((m.program for m in group.values() if m.program), b'')
    image = payload = b''
    quotes = {}
    if program:
        code = program
        if program.split(None, 1)[0] == b'registers':
            code = native.assemble(program, native.kernel('registers-seed', COMPILER, work))
        _, image, payload = native.compile_snapshot(code, COMPILER, 'elf', need_image=True)
        quotes = {b'@source': fold(program, '<B'), b'@payload': fold(payload, '<B'),
                  b'@image': fold(image, '<4Q')}

    names, labels, lines, scopes = [], [], [], {}
    expected = bytearray()
    for module, source in group.items():
        scope = {}
        for child in source.imports:
            scope.update(scopes[child])
        for name, line in source.terms.items():
            expanded = line
            for atom, term in quotes.items():
                expanded = expanded.replace(atom, term)
            # Use the same oracle as form_terms.Module, but with the hosted
            # action budget and a scope restricted to this file's imports.
            parser = form_terms._Parser(expanded, scope, native.MAX_ACTIONS - len(expected)//16)
            if parser.declaration() != name:
                raise ValueError(f'{module}: term name changed')
            expected.extend(parser.code)
            names.append(name.decode())
            scope[name] = len(names)
            labels.append(f'{module}.{names[-1]}')
            lines.append(line)
        scopes[module] = scope
    frame = native.parse_terms(b'\n'.join(lines), COMPILER, work, names, image,
                               large=True, program=program, payload=payload)
    if frame != struct.pack('<Q', len(expected)//16) + expected:
        raise AssertionError(f'RV64 and oracle frames differ: {labels[0]} .. {labels[-1]}')
    proofs = sum(line.split(None, 1)[0] == b'theorem' for line in lines)
    return frame, f'ok {len(names)} {proofs}', labels


def raw(*actions):
    return struct.pack('<Q', len(actions)) + b''.join(struct.pack('<2Q', *a) for a in actions)


def parsed(*lines):
    module = form_terms.Module()
    for line in lines:
        module.add(line)
    return module.frame()


def controls(modules):
    # The target's type is definitionally, not syntactically, Prop. The last
    # commit uses a checked theorem as a global in the same frame.
    yield parsed(b'def Alias : Type := Prop', b'def T : Alias := forall (P : Prop), P -> P',
                 b'theorem h : T by term fun (P : Prop) (x : P) => x',
                 b'theorem again : T by term h'), 'ok 4 2'
    yield raw((0, 31), (0, 30), (7, 0)), 'ok 1 0'
    # Corrupt the real refl witness's final local (px to P). No structural
    # check should notice: the reference is still in scope, but ill-typed.
    eq = modules['Equality'].terms
    refl = parsed(eq[b'Eq'], eq[b'refl'])
    yield refl, 'ok 2 1'
    actions = list(struct.iter_unpack('<2Q', refl[8:]))
    last = max(i for i, (op, _) in enumerate(actions) if op == 1)
    actions[last] = (1, 2)
    yield raw(*actions), 'reject 2 kernel'
    unit = ((0, 1), (0, 0), (7, 0))
    for frame in (b'', raw(), struct.pack('<Q', 2**64-1), raw(*unit)[:-1], raw(*unit) + b'\0'):
        yield frame, 'reject 1 frame'
    # Exact lengths, so these test the hosted bounds rather than truncation.
    for count, block, verdict in (
        (524289, [(0, 0)], 'reject 1 frame'), (212143, [(0, 0)], 'reject 1 stack'),
        (8193, [(0, 0), (3, 0)], 'reject 1 open'), (16385, unit, 'reject 16385 commit'),
    ):
        yield struct.pack('<Q', count*len(block)) + raw(*block)[8:]*count, verdict
    for reason, tail in (
        ('opcode', [(9, 0)]), ('operand', [(3, 1)]), ('universe', [(0, 32)]),
        ('global', [(2, 0)]), ('global', [(2, 2)]), ('global', [(2, 2**63+1)]),
        ('local', [(0, 0), (3, 0), (1, 0)]), ('local', [(0, 0), (3, 0), (1, 2)]),
        ('local', [(0, 0), (3, 0), (1, 1), (5, 0), (1, 1)]),
        ('open', [(3, 0)]), ('close', [(4, 0)]), ('close', [(0, 1), (3, 0), (5, 0)]),
        ('apply', [(0, 1), (0, 0), (3, 0), (0, 0), (6, 0)]),  # crosses binder floor
        ('commit', [(0, 1), *unit]), ('commit', [(0, 0), (3, 0), *unit]),
        ('operand', [(0, 1), (0, 0), (7, 1)]), ('unfinished', [(0, 1), (3, 0)]),
        ('unfinished', [(0, 1)]), ('proposition', [(0, 1), (0, 0), (8, 0)]),
    ):
        yield raw(*unit, *tail), f'reject 2 {reason}'
    # A well-scoped target and body are not evidence of typing. Even the
    # unused ill-typed argument of a redex must be checked by the kernel.
    for bad in (b'def bad : Prop := Prop', b'def bad : Type := Type',
                b'def bad : (fun (x : Type) => x) := Prop',
                b'def bad : (fun (x : Type) => Type) Type := Prop',
                b'def bad : Type := (fun (x : Type) => Prop) Type',
                b'theorem bad : forall (P : Prop), P by term fun (P : Prop) => P',
                b'theorem bad : forall (P : Prop) (Q : Prop), P -> Q by term '
                b'fun (P : Prop) (Q : Prop) (p : P) => p'):
        yield parsed(b'def prior : Type := Prop', bad, b'def after : Type := Prop'), 'reject 2 kernel'


def check(work, cases, exit_code):
    files = []
    for i, (data, _, _) in enumerate(cases):
        path = work/f'frame{i}'
        path.write_bytes(data)
        files.append(path)
    result = subprocess.run(['lean', '--run', 'scripts/TermReplay.lean', *files], cwd=native.ROOT,
                            text=True, stdout=subprocess.PIPE, timeout=180)
    verdicts = result.stdout.splitlines()
    if len(verdicts) != len(cases):
        raise AssertionError((result.returncode, result.stdout))
    for i, (actual, (_, expected, labels)) in enumerate(zip(verdicts, cases)):
        if actual != expected:
            match = re.fullmatch(r'reject (\d+) \w+', actual)
            index = int(match[1]) if match else 0
            where = labels[index-1] if 1 <= index <= len(labels) else f'frame {i}'
            raise AssertionError(f'{where}: expected {expected}, got {actual}')
    if result.returncode != exit_code:
        raise AssertionError(f'expected exit {exit_code}, got {result.returncode}')


def test(work):
    modules = inventory()
    cases, covered = [], set()
    for group in batches(modules):
        cases.append(library_frame(group, work))
        covered.update(group)
    explicit = {name for name, m in modules.items() if m.terms}
    if not explicit <= covered:
        raise AssertionError(f'unchecked modules: {sorted(explicit - covered)}')
    positive, negative = [], []
    for data, verdict in controls(modules):
        (positive if verdict.startswith('ok') else negative).append((data, verdict, []))
    check(work, cases + positive, 0)
    check(work, negative, 1)
    terms = [line for m in modules.values() for line in m.terms.values()]
    proofs = sum(line.split(None, 1)[0] == b'theorem' for line in terms)
    print(f'PASS: Lean kernel replay of {len(terms)} distinct explicit declarations '
          f'({proofs} theorems) in {len(explicit)} FormLang modules, '
          f'{sum(m.other for m in modules.values())} non-term claims out of scope')
    print(f'PASS: {len(cases)} RV64/oracle frames, {sum(len(names) for _, _, names in cases)} '
          f'kernel submissions including shared imports, {len(positive)} positive and '
          f'{len(negative)} negative controls')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
