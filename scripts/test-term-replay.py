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
FORM = native.ROOT/'form'
SYSTEM = native.ROOT/'scripts/kernel'
HOSTED = {'KernelDispatch', 'KernelExec', 'KernelInvoke', 'KernelLifecycle', 'KernelRanges',
          'KernelReady', 'KernelReset', 'KernelThreads'}


@dataclass
class Source:
    imports: list[str]
    program: bytes
    terms: dict[bytes, bytes]
    other: int


def inventory():
    modules = {}
    for path in sorted(LIBRARY.glob('*.form')):
        if path.stem in HOSTED:  # Checked separately, outside the bare grammar.
            continue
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


def emitted(path, output):
    with tempfile.TemporaryFile(dir=output.parent) as log:
        subprocess.run([FORM, '--proof-frame', path, output], cwd=native.ROOT,
                       stdout=log, check=True, timeout=60)
        if log.tell() > native.MAX_ACTIONS * 16:
            raise ValueError(f'{path}: oversized checker transcript')
        log.seek(0)
        records = log.read().decode('ascii').splitlines()
    with output.open('rb') as stream:
        data = stream.read(9 + 16*native.MAX_ACTIONS)
    if len(data) < 8:
        raise ValueError(f'{path}: missing frame header')
    count, = struct.unpack_from('<Q', data)
    if not 0 < count <= native.MAX_ACTIONS or len(data) != 8 + 16*count:
        raise ValueError(f'{path}: invalid frame length')
    if not records or records.pop() != f'{path} -> {output} ({len(data)} term action frame bytes)':
        raise ValueError(f'{path}: inconsistent emission report')
    names = []
    for record in records:
        match = re.fullmatch(r'checked ([A-Za-z_]\w*) by term', record)
        if not match:
            raise ValueError(f'{path}: unexpected record {record!r}')
        names.append(match[1])
    commits = [op for op, _ in struct.iter_unpack('<2Q', data[8:]) if op in (7, 8)]
    proofs = commits.count(8)
    if not proofs or not len(commits) == len(names) == len(set(names)) <= 16384:
        raise ValueError(f'{path}: inconsistent declaration or theorem count')
    return data, f'ok {len(names)} {proofs}', names


def migrated(work):
    """Select real closed declarations; do not silently discard unsupported fields."""
    tool = work/'values'
    for cmd in ([FORM, '--assembly', native.ROOT/'scripts/PortValues.form', work/'values.s'],
                ['as', '--64', '-o', work/'values.o', work/'values.s'],
                ['ld', '-z', 'noexecstack', '-o', tool, work/'values.o']):
        subprocess.run(cmd, cwd=native.ROOT, check=True, stdout=subprocess.DEVNULL, timeout=30)

    def select(file, *names):
        source = (LIBRARY/f'{file}.lean').read_text()
        parts = []
        for name in names:
            chunks = re.findall(rf'^(?:private )?(?:def|theorem) {name} [^\n]*(?:\n[ \t]+[^\n]*)*',
                                source, re.MULTILINE)
            if len(chunks) != 1:
                raise ValueError((file, name, len(chunks)))
            parts.append(chunks[0] + '\n')
        return ''.join(parts)

    def arch(file, *names):
        return select('Architecture/Service'+file, *names)

    selections = {
        'Admission': arch('ResidentPrimeDefs', 'callBytes') + arch('ResidentScrubCore', 'scalar')
                     + arch('PilotEarlyPath', 'pushL') + arch('ResidentAbortHeaderShape', 'greeting_length'),
        'Setup': select('Backend/X64SetupCheck', 'expected', 'expected_length'),
        'Greeting': arch('ResidentHelloDefs', 'bytes') + arch('ResidentHelloByte', 'length'),
        'Abort': arch('PilotFailureTail', 'failureBytes', 'length'),
        'Launcher': 'namespace LinuxPort\n' + select('Stage2/LinuxPortBytes', 'dispatchWords', 'systemWords')
                    + 'end LinuxPort\n' + select('Stage2/LinuxSeedHeader', 'launcher', 'launcher_length'),
    }

    def emit(source, status=0):
        r = subprocess.run([tool], input=source.encode(), capture_output=True, timeout=15)
        if r.returncode != status or bool(r.stdout) != (status == 0):
            raise AssertionError((source[:80], r.returncode, r.stdout[:100]))
        return r.stdout

    # Extra controls are not counted as ports from existing Lean sources.
    extra = ('namespace Other\ndef words : List UInt8 := [0xe8, 134]\nend Other\n'
             'def octets : List UInt8 := Other.words ++ [221, 1, 0]\n'
             'theorem exact_bytes : octets = [232,134,221,1,0] := rfl\n')
    for bad in [extra.replace('Other.words', 'words'), extra.replace('Other.words', 'Foreign.words'),
                extra.replace('end Other', 'end X'), extra.replace('221, 1', '256, 1'),
                extra.replace('octets : List UInt8', 'octets : List Nat'), extra+'unrecognized',
                extra+'\0', 'def huge : List Nat := [18446744073709551616]',
                'theorem claim : missing.length = 7 := by decide']:
        emit(bad, 1)
    for i, false in enumerate([extra.replace('232,134', '231,134'),
                               selections['Launcher'].replace('= 78 :=', '= 77 :='),
                               selections['Abort'].replace('= 15 :=', '= 14 :=')]):
        path = work/f'Invalid{i}.form'
        path.write_bytes(emit(false))
        r = subprocess.run([FORM, '--check', path], capture_output=True, cwd=native.ROOT, timeout=30)
        if r.returncode != 1 or b'failed type checking' not in r.stderr:
            raise AssertionError((path, r.returncode, r.stderr))
    n = 0
    for name, source in selections.items():
        path = work/f'Port{name}.form'
        out = emit(source)
        expected = re.findall(r'^(?:private )?(?:def|theorem) (\w+) ', source, re.MULTILINE)
        if re.findall(rb'^(?:def|theorem) [QV]_(\w+) ', out, re.MULTILINE) != [s.encode() for s in expected]:
            raise AssertionError((name, expected))
        path.write_bytes(out)
        n += len(expected)
        yield path
    path = work/'PortControl.form'
    path.write_bytes(emit(extra))
    yield path
    print(f'PASS: translated {n} selected Lean declarations in {len(selections)} closed groups; '
          '9 malformed inputs and 3 false equations rejected')


def hosted(work, modules):
    importers = [p for p in sorted(SYSTEM.glob('*.form'))
                 if re.search(rb'(?m)^[ \t]*import[ \t]+(?:Frame|Permissions|Samples|Deferred|Views|Virtual|WireTags|WireLaws|BurstLaw)[ \t]*(?:#.*)?\r?$',
                              native.sibling(p, native.MAX_TEXT))]
    if not importers:
        raise ValueError('missing system Frame importers')
    roots = [LIBRARY/'Equality.form', *(LIBRARY/f'{n}.form' for n in sorted(HOSTED)),
             native.ROOT/'examples/conversion.form', SYSTEM/'Frame.form', SYSTEM/'Permissions.form',
             SYSTEM/'Logic.form', SYSTEM/'Charges.form', SYSTEM/'Samples.form', SYSTEM/'Deferred.form',
             SYSTEM/'Views.form', SYSTEM/'WireTags.form', *importers, *migrated(work)]
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        results = [emitted(path, Path(tmp)/f'raw{i}') for i, path in enumerate(roots)]
    eq = modules['Equality'].terms
    if results[0][0] != parsed(*eq.values()) or results[0][2] != [n.decode() for n in eq]:
        raise AssertionError('hosted Equality differs from bare oracle')
    distinct = {}
    for path, (data, verdict, names) in zip(roots, results):
        distinct.setdefault(data, (data, verdict, [f'{path.stem}.{n}' for n in names]))
    cases = list(distinct.values())
    check(work, cases, 0)
    # Destroy the first commit without changing the frame length or declaration body.
    negative = []
    for data, _, labels in cases:
        offset = next(i for i in range(8, len(data), 16)
                      if struct.unpack_from('<Q', data, i)[0] in (7, 8))
        bad = data[:offset] + struct.pack('<Q', 9) + data[offset+8:]
        negative.append((bad, 'reject 1 opcode', labels))
    check(work, negative, 1)
    print(f'PASS: {len(roots)} hosted roots, {len(cases)} distinct Lean replays and mutations')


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


def level_controls(work):
    """Bypass the surface parser; compare the RV64 checker and a fresh Lean kernel."""
    checker = native.kernel('term', COMPILER, work)
    u, v, w, z = [(0, i) for i in range(1056, 1060)]
    succ, join, imax, sort = [(0, i) for i in range(1060, 1064)]
    op, pi, lam, commit = (3, 0), (4, 0), (5, 0), (7, 0)
    one = (1, 1)

    # (A : Sort u) (B : Sort v) : Sort (imax u v) := A -> B.  Replacing
    # imax by max disagrees when v=0 and u>0, despite agreeing for all v>0.
    def arrow(level):
        return raw(u, sort, op, v, sort, op, u, v, level, sort, pi, pi,
                   u, sort, op, v, sort, op, (1, 2), op, (1, 2), pi, lam, lam, commit)

    def lift(left, right):
        return raw(*left, sort, op, *right, sort, pi, *left, sort, op, one, lam, commit)

    # Requiring all levels to be <=31, or testing only small instantiations,
    # would accept the last incorrect conversion (u can exceed 31).
    positive = [arrow(imax), lift([u, v, join, succ], [v, succ, u, succ, join]),
                lift([u, v, w, join, join], [u, v, join, w, join]),
                lift([z, (0, 1024), imax], [(0, 1024)]),
                lift([u]*64 + [join]*63, [u]), lift([u]+[u, join]*127, [u]),
                lift([u]+[succ]*211, [u]+[succ]*211)]
    ill_typed = [arrow(join), lift([u, v, imax], [v, u, imax]),
                 lift([w, z, join], [w]), lift([u, (0, 1055), join], [(0, 1055)])]
    good = [(data, 'ok 1 0', []) for data in positive]
    bad = [(data, 'reject 1 kernel', []) for data in ill_typed]
    # Start with a valid definition. Malformed level groups cannot cross an
    # instruction boundary, retain a stale level, or publish another declaration.
    unit = [(0, 1), (0, 0), commit]
    for reason, tail in [('sort', [sort]), ('sort', [w, z, sort]),
                         ('level successor', [succ]), ('binary level', [v, imax]),
                         ('binary level', [join]), ('unfinished level', [u]),
                         ('interrupted level', [u, one]), ('interrupted level', [u, (0, 0)]),
                         ('level stack', [z]*65), ('level size', [u] + [succ]*255 + [sort]),
                         ('opcode', [(10, 0)]), ('universe', [(0, 1064)])]:
        bad.append((raw(*unit, *tail), f'reject 2 {reason}', []))
    for i, (frame, expected, _) in enumerate(good + bad):
        _, index, verdict = native.stage(checker, frame, None, 1, large=True)
        if (index, verdict) != (int(expected.split()[1]), int(expected.startswith('ok'))):
            raise AssertionError(('RV64 level control', i, expected, index, verdict))
    # A 214th distinct symbolic row table exceeds the native arena.  Keep
    # this resource limit separate from conversion in the reference kernel.
    for count in (212, 254):
        levels = [u] + [succ]*count
        _, index, verdict = native.stage(checker, lift(levels, levels), None, 1, large=True)
        if (index, verdict) != (1, 0):
            raise AssertionError(('unbounded native universe interning', count))
    # A genuine conversion difference, not a successful Lean replay. For
    # w=0 both sides are zero; otherwise both are max(u,v,w). The pinned
    # kernel does not identify these two nested imax expressions.
    nested = lift([u, v, w, imax, imax], [u, v, join, w, imax])
    _, index, verdict = native.stage(checker, nested, None, 1, large=True)
    if (index, verdict) != (1, 1):
        raise AssertionError('lost nested imax normalization')
    check(work, good, 0)
    check(work, bad, 1)
    check(work, [(nested, 'reject 1 kernel', [])], 1)
    print('DIFFERENCE: nested imax reassociation accepted by Form, not definitional in Lean')
    print(f'PASS: {len(good)} raw universe conversions and {len(bad)} rejections on RV64 and Lean')


def test(work):
    level_controls(work)
    modules = inventory()
    hosted(work, modules)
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
