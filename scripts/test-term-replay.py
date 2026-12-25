"""Replay the repository's explicit Form declarations, not a proof of term.form.

The RV64 parser must agree byte-for-byte with the Python syntax oracle. Lean
gets only those raw bytes, never source names, inferred types or verdicts.
The separate --port/--ports/--sweep/--sweep-sys bridge compares rechecked witnesses to
trusted compiled Lean declarations. Neither path is used by a native build.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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
XPS = native.ROOT/'scripts/xps'
PORT_ROOTS = {'XpsTiming': 'FormLang.Hardware.TimingBoundary',
              'ResidentAgenda': 'FormLang.Architecture.ServiceResidentAdvanceAgenda'}
HOSTED = {'Authority', 'KernelCarve', 'KernelDispatch', 'KernelExec', 'KernelInvoke', 'KernelLifecycle', 'KernelRanges',
          'KernelReady', 'KernelReset', 'KernelThreads', 'IsaRows', 'ResetCode', 'ResetCost', 'ResetExec',
          'ResetLoop', 'ResetProof', 'ResetRange', 'ResetRegs',
          'XpsBridge', 'XpsBuffer', 'XpsCard', 'XpsDelete',
          'XpsEvent', 'XpsEvidence', 'XpsFold', 'XpsImage', 'XpsInterval', 'XpsPage', 'XpsRadix',
          'XpsHomes', 'XpsMachine', 'XpsOctets', 'XpsOpcodes', 'XpsOverlap', 'XpsOverlapCode', 'XpsPrefix',
          'XpsHeader', 'XpsHeaderCode', 'XpsMapOps', 'XpsMapWords',
          'XpsRowOps', 'XpsMapCode', 'XpsLive', 'XpsRowSteps', 'XpsUpdateSteps', 'XpsTailSteps', 'XpsClip', 'XpsExtent',
          'XpsRows', 'XpsValidate', 'XpsAccumulate', 'XpsUpdate', 'XpsAdvance',
          'XpsUnique', 'XpsExact', 'XpsMap', 'XpsCases',
          'XpsReply', 'XpsSelector', 'XpsSnapshot',
          'XpsSummary', 'XpsTable', 'XpsTrace', 'XpsWindow', *PORT_ROOTS}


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


def emitted(path, output, *, unverified=False):
    options = ['--unverified'] if unverified else []
    with tempfile.TemporaryFile(dir=output.parent) as log:
        subprocess.run([FORM, '--proof-frame', path, output, *options], cwd=native.ROOT,
                       stdout=log, stderr=subprocess.PIPE, check=True, timeout=60)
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


# The migration API is reference-only. Oleans and the checkout must be trusted;
# the installed compiler itself never reads a Lean environment or PF1 packet.
PORT_CASES = [*PORT_ROOTS.values(),
              'FormLang.Architecture.ServiceResident',
              'FormLang.Architecture.ServiceResidentRefillExtend',
              'FormLang.Architecture.ServiceResidentAdvancePlan',
              'FormLang.Architecture.ServiceResidentBurstRun',
              'FormLang.Architecture.ServiceResidentBurstLine',
              'FormLang.Architecture.ServiceResidentSubmitDecode',
              'FormLang.Architecture.ServiceResidentEnrollDecode',
              'FormLang.Architecture.ServiceResidentEchoDecode',
              # Nested eliminations need another head step, but eagerly
              # taking it also exhausts the budget for RosterCover.
              'FormLang.Architecture.ServiceResidentHelloSegments',
              'FormLang.Architecture.ServiceResidentAdvancePath',
              'FormLang.Architecture.ServiceResidentRosterCover',
              'FormLang.Architecture.ServiceResidentRosterContinuity',
              'FormLang.Architecture.ServiceResidentAdvanceWindow',
              'FormLang.Architecture.ServiceResidentFulfillDelivery',
              'FormLang.Architecture.ServiceResidentCharge',
              'FormLang.Architecture.ServiceResidentInterruptIndex',
              'FormLang.Architecture.ServiceResidentEnrollDelayed',
              'FormLang.Architecture.ServiceResidentEchoShape',
              'FormLang.Architecture.ServiceResidentDoneDefs',
              'FormLang.Architecture.ServiceResidentRefusalSource',
              'FormLang.Architecture.ServiceResidentAdvanceDrained',
              'FormLang.Architecture.ServiceResidentAdvanceExterior',
              'FormLang.Architecture.ServiceResidentRawIndex',
              'FormLang.Architecture.ServiceResidentBurstCompare',
              'FormLang.Architecture.ServiceResidentSharedDefs',
              'FormLang.Architecture.ServiceResidentDeclineView',
              'FormLang.Architecture.ServiceResidentGateRounds',
              'FormLang.Architecture.ServiceResidentAbortPartial',
              'FormLang.Architecture.ServiceResidentAbortBudget',
              'FormLang.Architecture.ServiceResidentAbortBank',
              'FormLang.Architecture.ServiceResidentDoneRun',
              'FormLang.Architecture.ServiceResidentAdvanceClock',
              'FormLang.Architecture.ServiceResidentRawSites',
              'FormLang.Architecture.ServiceResidentPacketBranch',
              # Propagate the actual proof domains through branch lambdas,
              # mixed-data offsets, induction and mapped queue spines.
              'FormLang.Architecture.ServiceResidentAdvanceExact',
              'FormLang.Architecture.ServiceResidentBootstrapDeterminism',
              'FormLang.Architecture.ServiceResidentDoneDrive',
              'FormLang.Architecture.ServiceResidentGateRun',
              'FormLang.Architecture.ServiceResidentMaskPoll',
              'FormLang.Architecture.ServiceResidentAdvanceBlocks',
              'FormLang.Architecture.ServiceResidentAdvanceDistance',
              'FormLang.Architecture.ServiceResidentEnrollImmediate',
              'FormLang.Architecture.ServiceResidentNonceReady',
              'FormLang.Architecture.ServiceResidentReclaimRun',
              # Closed applications repeat under different binders; require
              # both native proof frames and single-module specialization.
              'FormLang.Architecture.ServiceResidentChargeTicket',
              'FormLang.Architecture.ServiceResidentGatePreserve',
              'FormLang.Architecture.ServiceResidentFrontRing',
              'FormLang.Architecture.ServiceResidentEnrollSpill',
              # Local sharing alone overflows on a relation telescope.
              'FormLang.Architecture.ServiceResidentRepeatBounds',
              'FormLang.Architecture.ServiceResidentCirculateChannels',
              'FormLang.Architecture.ServiceResidentNotifySlice',
              'FormLang.Architecture.ServiceResidentResponsiveFirstBill',
              # Keep machine-image execution, bulk-copy optimality and mailbox
              # recovery in the builder-free gate, not just the Sys survey.
              'FormLang.Sys.KImage',
              'FormLang.Sys.Lower',
              'FormLang.Sys.KServiceAckWire',
              'FormLang.Sys.KServiceMailboxCancel',
              # Literal match equations, dependent induction branches, the
              # zero-byte word case and a large arithmetic telescope.
              'FormLang.Sys.KReadyProgressBatch',
              'FormLang.Sys.KServiceMailboxBounds',
              'FormLang.Sys.KServiceWordImage',
              'FormLang.Sys.KServiceABI',
              # Higher-order hypotheses applied at constructor indices.
              'FormLang.Sys.KReadyProgressScan',
              'FormLang.Sys.KBitset',
              'FormLang.Sys.KServiceDeviceImage',
              # Project the next count through a match on an opaque pair.
              'FormLang.Sys.KResidentOffer',
              # Path and reset records, plus a nested append in an induction motive.
              'FormLang.Sys.KServicePacketAccess',
              'FormLang.Sys.KReadyProgressRounds',
              'FormLang.Sys.KInvoke',
              # Quantified splitter motives in the crashable service lane.
              'FormLang.Sys.KServiceRecovery',
              # Generated start equations, play_frames and a large account proof.
              'FormLang.Sys.KPartition',
              'FormLang.Sys.KResident',
              'FormLang.Sys.KResidentIntakeAccount',
              # Require every theorem, including the loop, frame and exact-cost
              # witnesses for these kernel leaves and both boot plan families.
              'FormLang.Sys.KScrub',
              'FormLang.Sys.KReady',
              'FormLang.Sys.KGuest',
              'FormLang.Sys.KAdmission',
              'FormLang.Sys.KCarve',
              'FormLang.Architecture.BootDispatch',
              'FormLang.Architecture.BootCarve']


def migration_tools(work, modules):
    for name in modules:
        if not re.fullmatch(r'FormLang(?:\.[A-Za-z_][A-Za-z_0-9]*)+', name):
            raise ValueError(f'invalid module: {name}')
        path = native.ROOT.joinpath(*name.split('.')).with_suffix('.lean')
        if not path.is_file():
            raise FileNotFoundError(path)
    env = os.environ.copy()
    env.setdefault('LEAN_NUM_THREADS', '3')
    # Rebuild the referenced modules, not a possibly stale olean inventory.
    with tempfile.TemporaryFile(dir=work) as log:
        r = subprocess.run(['lake', 'build', *modules], cwd=native.ROOT, env=env,
                           stdout=log, stderr=subprocess.STDOUT, timeout=3600)
        if r.returncode:
            log.seek(max(0, log.tell()-3000))
            raise RuntimeError(log.read().decode(errors='replace'))
    for cmd in ([FORM, '--assembly', 'scripts/PortProof.form', work/'port.s', '--unverified'],
                ['as', '--64', '-o', work/'port.o', work/'port.s'],
                ['ld', '-z', 'noexecstack', '-o', work/'port', work/'port.o'],
                ['lean', '-c', work/'ref.c', 'scripts/TermReplay.lean'],
                ['leanc', '-O2', '-o', work/'ref', work/'ref.c']):
        subprocess.run(cmd, cwd=native.ROOT, env=env, check=True, stdout=subprocess.DEVNULL, timeout=120)
    env['LEAN_PATH'] = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                               cwd=native.ROOT, env=env, text=True, timeout=30).strip()
    return env


def reference(work, env, modules, checking):
    if not modules:
        return {}, {}
    mode = '--match-many' if checking else '--extract-many'
    cmd = [work/'ref', mode, work, *modules]
    # A short expression may hide a very large reduction in the reference
    # kernel. Bound actual RAM, not the virtual address range of mapped oleans.
    with subprocess.Popen(cmd, cwd=native.ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as proc:
        try:
            for _ in range(600):
                try:
                    out, err = proc.communicate(timeout=1)
                    break
                except subprocess.TimeoutExpired as ex:
                    if proc.poll() is not None:
                        continue
                    resident = int(Path(f'/proc/{proc.pid}/statm').read_text().split()[1])
                    if resident * os.sysconf('SC_PAGE_SIZE') > 8*1024**3:
                        done = len((ex.output or b'').splitlines())
                        raise RuntimeError(f'{mode} exceeded 8 GiB after {done}: {modules[done:done+1]}')
            else:
                raise subprocess.TimeoutExpired(cmd, 600)
        finally:
            if proc.poll() is None:
                proc.kill()
    result = subprocess.CompletedProcess(cmd, proc.returncode, out, err)
    lines = result.stdout.splitlines()
    if result.returncode not in (0, 1) or result.stderr or len(lines) != len(modules):
        raise RuntimeError((mode, result.returncode, result.stderr[-500:], lines[-1:]))
    good, errors = {}, {}
    for name, line in zip(modules, lines):
        verdict, module, record = line.split(' ', 2)
        if name != module:
            raise ValueError(line)
        if verdict == 'error':
            errors[name] = record
        elif verdict == ('matched' if checking else 'extracted'):
            numbers = tuple(map(int, record.split()))
            if len(numbers) != 1 + checking or numbers[0] < 1:
                raise ValueError(line)
            good[name] = numbers
        else:
            raise ValueError(line)
    if result.returncode != bool(errors):
        raise RuntimeError('inconsistent adapter exit')
    return good, errors


def packets(work, raw):
    r = subprocess.run([work/'port', '--bundle'], input=raw, capture_output=True, timeout=20)
    if r.returncode == 1 and not r.stdout and not r.stderr:
        return None
    if r.returncode or r.stderr or not 8 < len(r.stdout) <= 16*1024*1024:
        raise RuntimeError(('invalid bundle publication', r.returncode, r.stderr[:200]))
    parts = []
    offset = 0
    while offset < len(r.stdout):
        length, = struct.unpack_from('<Q', r.stdout, offset)
        offset += 8
        if not 0 < length <= native.MAX_TEXT or offset+length > len(r.stdout):
            raise ValueError('invalid bundle boundary')
        parts.append(r.stdout[offset:offset+length])
        offset += length
    if len(parts) != raw.count(b'\ntheorem '):
        raise ValueError('lost declaration')
    return parts


def build_proofs(work, name, expected, limit=native.MAX_TEXT):
    directory = work/name
    raw = (directory/'packet').read_bytes()
    parts = packets(work, raw)
    if parts is None:
        return 'unsupported packet'
    names = ['M_'+n.decode() for n in re.findall(rb'(?m)^theorem (\w+) ', raw)]
    if len(names) != expected or len(set(names)) != expected:
        raise ValueError('invalid extracted inventory')
    # Every declaration is closed, including its typed parameters. Greedily
    # pack complete declarations; never drop a large or rejected declaration.
    i = 0
    while i < len(parts):
        end, size = i+1, len(parts[i])
        while end < len(parts) and size+len(parts[end]) <= limit:
            size += len(parts[end])
            end += 1
        source = directory/f'Part{i:06}.form'
        source.write_bytes(b''.join(parts[i:end]))
        try:
            _, verdict, received = emitted(source, source.with_suffix('.bin'))
        except subprocess.CalledProcessError as ex:
            if ex.returncode != 1 or not ex.stderr:
                raise
            return ('failed Form check' if b'failed type checking' in ex.stderr else
                    'form: '+ex.stderr.decode(errors='replace')[:150].strip())
        if received != names[i:end] or verdict != f'ok {end-i} {end-i}':
            raise ValueError('different native inventory')
        i = end
    return None


def ordered_jobs(fn, items, workers):
    if workers == 1:
        yield from map(fn, items)
    else:
        with ThreadPoolExecutor(workers) as pool:
            yield from pool.map(fn, items)


def migrate(work, env, modules, sweep=False):
    for name in modules:
        (work/name).mkdir()
    extracted, errors = reference(work, env, modules, False)

    def build(name):
        n, = extracted[name]
        return name, build_proofs(work, name, n)

    def match(name):
        return reference(work, env, [name], True)

    # Sweep parallelism is across batches only, never nested within a batch.
    for name, reason in ordered_jobs(build, extracted, 1 if sweep else 4):
        if reason:
            errors[name] = reason
    # Restore dependencies in precisely the single-module --port environment.
    good = {}
    ready = [name for name in extracted if name not in errors]
    for accepted, failed in ordered_jobs(match, ready, 1 if sweep else 3):
        good.update(accepted)
        errors.update(failed)
    if set(good) | set(errors) != set(modules) or any(n != extracted[m][0] for m, (n, _) in good.items()):
        raise ValueError('incomplete replay')
    return good, errors


def index_evidence_control(work):
    raw = (work/PORT_ROOTS['ResidentAgenda']/'packet').read_bytes()
    second = raw.split(b'\ntheorem ', 3)[2]
    header, proof = second.split(b'\nproof ')
    deps = re.findall(rb'(?m)^dep (\S+) ', header)
    lawful = deps.index(b'List.instLawfulGetElemNatLtLength@0')
    lookup = deps.index(b'List.instGetElem?NatLtLength@0')
    # The lifted getElem?_neg takes explicit lawfulness evidence, not just lookup.
    witness = f' c {lawful} '.encode()
    if proof.count(witness) != 1:
        raise AssertionError('expected one explicit lawful index witness')
    changed = proof.replace(witness, f' c {lookup} '.encode())
    parts = packets(work, raw.replace(second, header+b'\nproof '+changed, 1))
    if parts is None:
        raise AssertionError('wrong index evidence must reach native checking')
    source = work/'WrongIndex.form'
    source.write_bytes(parts[1])
    try:
        emitted(source, source.with_suffix('.bin'))
    except subprocess.CalledProcessError as ex:
        if ex.returncode == 1 and b'failed type checking' in ex.stderr:
            return
        raise
    raise AssertionError('accepted wrong lawful index evidence')


def index_spine_control(work):
    raw = (work/'FormLang.Architecture.ServiceResidentAdvanceBlocks'/'packet').read_bytes()
    records = raw.split(b'\ntheorem ')
    index, = [i for i, record in enumerate(records)
              if b'.Advance.Block.atIndex._proof_1_1 ' in record.split(b'\n', 1)[0]]
    header, proof = records[index].split(b'\nproof ')
    deps = re.findall(rb'(?m)^dep (\S+) ', header)
    elim, lt, nat, inst, add, succ = (deps.index(name) for name in
        (b'Or.elim', b'LT.lt@0', b'Nat', b'instLTNat', b'Nat.add', b'Nat.succ'))
    # Change only Or.elim's left proposition from n + i.succ < rhs to n + i < rhs.
    left = f' c {elim} a a a a c {lt} c {nat} c {inst} a a c {add} b 2 '.encode()
    step = left+f'a c {succ} b 1 '.encode()
    if proof.count(step) != 1:
        raise AssertionError('expected one successor comparison in atIndex')
    records[index] = header+b'\nproof '+proof.replace(step, left+b'b 1 ')
    parts = packets(work, b'\ntheorem '.join(records))
    if parts is None:
        raise AssertionError('wrong successor must reach native checking')
    source = work/'WrongSuccessor.form'
    source.write_bytes(parts[index-1])
    try:
        emitted(source, source.with_suffix('.bin'))
    except subprocess.CalledProcessError as ex:
        name = b'M_'+header.split(None, 1)[0]
        if ex.returncode == 1 and b'declaration '+name+b' failed type checking' in ex.stderr:
            return
        raise
    raise AssertionError('accepted missing successor in atIndex')


def offset_control(work):
    raw = (work/'FormLang.Architecture.ServiceResidentBurstLine'/'packet').read_bytes()
    records = raw.split(b'\ntheorem ')
    index, = [i for i, record in enumerate(records) if b'.Burst.unroll ' in record.split(b'\n', 1)[0]]
    header, proof = records[index].split(b'\nproof ')
    deps = re.findall(rb'(?m)^dep (\S+) ', header)
    cancel = deps.index(b'lemma:Nat.add_sub_cancel_left')
    succ = deps.index(b'Nat.succ')
    # Prefix syntax: wrap the supplied Nat in succ without changing its type.
    call = f' a c {cancel} '.encode()
    if proof.count(call) != 1:
        raise AssertionError('expected one specialized cancellation')
    records[index] = header+b'\nproof '+proof.replace(call, call+f'a c {succ} '.encode())
    parts = packets(work, b'\ntheorem '.join(records))
    if parts is None:
        raise AssertionError('wrong offset must reach native checking')
    source = work/'WrongOffset.form'
    source.write_bytes(parts[index-1])
    try:
        emitted(source, source.with_suffix('.bin'))
    except subprocess.CalledProcessError as ex:
        if ex.returncode == 1 and b'failed type checking' in ex.stderr:
            return
        raise
    raise AssertionError('accepted wrong cancellation argument')


def compact_control(work):
    # Only dependency comments grow. Apply identity to the outermost local
    # across both the single-letter and numbered binder ranges.
    def packet(padding):
        width, extra = divmod(padding, 256)
        deps = []
        for i in range(256):
            level = b'u max(u,imax(v,w))' if i == 0 else b's 0'
            name = f'D{i}'.encode() + b'X' * (width + (i < extra))
            deps.append(b'dep ' + name + b' ' + level + b'\n')
        return (b'PF1\ntheorem T orig 256\n' + b''.join(deps) +
                b'target ' + b'p c 1 ' * 60 + b'c 1\nproof ' + b'f c 1 ' * 60 +
                b'a f c 1 b 0 b 59 end\n')

    def frame(stem, data):
        source = work/f'{stem}.form'
        source.write_bytes(data)
        return emitted(source, source.with_suffix('.bin'))[0]

    short, = packets(work, packet(0))
    # Probe inside the compact window, then fill the remaining byte budget.
    padding = 479 * 256
    probe, = packets(work, packet(padding))
    if len(short) + padding <= native.MAX_TEXT:
        raise AssertionError('padding no longer forces compaction')
    padding += native.MAX_TEXT - len(probe)
    exact = packet(padding)
    full, = packets(work, exact)
    if len(full) != native.MAX_TEXT or frame('Short', short) != frame('Compact', full):
        raise AssertionError('compact boundary changed the term frame')
    for bad in (packet(padding + 1), exact + b'garbage', exact + b'\ntheorem U orig 0 target'):
        if packets(work, bad) is not None:
            raise AssertionError('published invalid compact bundle')

    # The same identity spine uses the outer local repeatedly (including under a
    # lambda) and the lambda's own local twice. Only the former may move.
    def scoped(size):
        spine = b'a f c 1 b 0 ' * 12
        pair = b'a f c 1 '
        local = pair + spine + b'b 1 ' + spine + b'b 0 '
        body = pair + local + (pair + spine + b'b 60 ') * 5 + spine + b'b 59 '
        return packet(size).replace(b'a f c 1 b 0 b 59 end', body + b'end')

    inline, = packets(work, scoped(0))
    # Measure compact spelling, then exceed the budget by one byte.
    probe, = packets(work, scoped(padding - 3000))
    large = scoped(padding - 3000 + native.MAX_TEXT - len(probe) + 1)
    shared, = packets(work, large)
    if b'let r1' not in shared or b'let r1' in inline or frame('Inline', inline) != frame('Shared', shared):
        raise AssertionError('sharing changed the inline frame')

    if subprocess.check_output([work/'port'], input=large, timeout=20) != shared:
        raise AssertionError('standalone sharing differs from bundle')
    for bad in (large.replace(b'b 60 ', b'b 61 ', 1), large + b'garbage',
                large + b'theorem U orig 0 target b 0 proof b 0 end\n'):
        result = subprocess.run([work/'port'], input=bad, capture_output=True, timeout=20)
        if result.returncode != 1 or result.stdout or result.stderr or packets(work, bad) is not None:
            raise AssertionError('published malformed shared proof')


def short_dependency_control(work):
    # Every leaf has type P. A swapped local can still typecheck, so check
    # every postfix operand independently, including the 1024th dependency.
    deps = [b'dep P s 0\n', *(f'dep H{i} c 0\n'.encode() for i in range(1, 1023)),
            b'dep Pair p c 0 p c 0 c 0\n']
    expected = []

    def tree(i, size):
        if size == 1:
            dep = 1 + (i + 37 * (i // 1022)) % 1022
            expected.append((1, 1024-dep))
            return f'c {dep} '.encode()
        expected.append((1, 1))
        left = tree(i, size//2)
        expected.append((6, 0))
        right = tree(i+size//2, size-size//2)
        expected.append((6, 0))
        return b'a a c 1023 ' + left + right

    raw = (b'PF1\ntheorem T sample 1024\n' + b''.join(deps) + b'target c 0\nproof '
           + tree(0, 9500) + b'end\n')
    data, = packets(work, raw)
    ids = re.findall(rb'(?m)^# ([A-Z][A-Z0-9a-d]) ', data)
    if len(ids) != 1024 or len(set(ids)) != 1024:
        raise AssertionError('expected 1024 distinct short dependency names')
    source = work/'ShortDependencies.form'
    source.write_bytes(data)
    frame = emitted(source, source.with_suffix('.bin'))[0]
    expected.extend([(5, 0)] * 1024 + [(8, 0)])
    if list(struct.iter_unpack('<2Q', frame[-16*len(expected):])) != expected:
        raise AssertionError('short spelling changed a proof operand')
    for bad in (raw.replace(b'dep H', b'dep ' + b'X'*64 + b'H'), raw + b'garbage'):
        if packets(work, bad) is not None:
            raise AssertionError('published an oversized or malformed short packet')


def clock_minor_control(work):
    raw = (work/'FormLang.Architecture.ServiceResidentAbortBudget'/'packet').read_bytes()
    header, proof = raw.split(b'\nproof ', 1)
    deps = re.findall(rb'(?m)^dep (\S+) ', header)
    refl = deps.index(b'Eq.refl@1')
    result = deps.index(b'FormLang.Architecture.ServicePilotWirePoll.Result')
    zero = deps.index(b'nat:0')
    # Replace the Eq.rec minor (Eq.refl Result x) with ((fun _ : Result => 0) x).
    minor = f'a a c {refl} c {result} '.encode()
    if proof.count(minor) != 1 or b'rec:Eq.rec' not in deps:
        raise AssertionError('expected unique clock reflexivity minor')
    bad = proof.replace(minor, f'a f c {result} c {zero} '.encode())
    parts = packets(work, header+b'\nproof '+bad)
    if not parts:
        raise AssertionError('wrong clock minor must reach native checking')
    source = work/'WrongClockMinor.form'
    source.write_bytes(parts[0])
    try:
        emitted(source, source.with_suffix('.bin'))
    except subprocess.CalledProcessError as ex:
        if ex.returncode == 1 and ex.stderr == b'declaration M_T0_clock failed type checking\n':
            return
        raise
    raise AssertionError('accepted zero instead of clock equality evidence')


def reject_edit(src, source, data, theorem):
    """A type error in the intended theorem must preserve the prior frame."""
    source.write_bytes(data)
    output = source.with_suffix('.bin')
    prior = src.with_suffix('.bin').read_bytes()
    output.write_bytes(prior)
    try:
        emitted(source, output)
    except subprocess.CalledProcessError as ex:
        if (ex.returncode == 1 and ex.stderr == b'declaration '+theorem+b' failed type checking\n'
                and output.read_bytes() == prior):
            return
        raise
    raise AssertionError(f'accepted {source.name}')


def literal_match_control(work):
    # In the zero case, select the branch for one instead. Do not change the
    # motive, statement, or either branch's declared result type.
    directory = work/'FormLang.Sys.KReadyProgressBatch'
    marker = b'.Progress.seed.match_1.eq_1\n'
    src, = [p for p in directory.glob('Part*.form') if marker in p.read_bytes()]
    data = src.read_bytes()
    # The dependency comments also start with '# ', so delimit by theorem.
    row = data.split(marker, 1)[1].split(b'\ntheorem ', 1)[1].split(b'\n', 1)[0]
    header, proof = row.split(b':= (fun')
    changed, count = re.subn(rb'\(x1 (d\d+)\)', rb'(x2 \1)', proof)
    if count != 1:
        raise AssertionError('expected one selected zero branch')
    reject_edit(src, work/'WrongLiteral.form', data.replace(row, header+b':= (fun'+changed, 1),
                header.split()[0])


def query_owner_control(work):
    # The inner read and outer read have distinct owners, both Nat. Change
    # only the inner combinator application, not its continuation or motive.
    directory = work/'FormLang.Sys.KReadyProgressScan'
    marker = b'.Progress.Query.brecOn.eq\n'
    src, = [p for p in directory.glob('Part*.form') if marker in p.read_bytes()]
    data = src.read_bytes()
    record = data.split(marker, 1)[1].split(b'\n# FormLang.', 1)[0]
    header, proof = record.split(b':= (fun')
    read, = re.findall(rb'(?m)^# (d\d+) index:\S+\.Query\.read$', header)
    call = b'('+read+b' x0 x2 x7 x8 x9)'
    if proof.count(call) != 1:
        raise AssertionError('expected one nested read specialization')
    changed = proof.replace(call, call.replace(b'x7', b'x3'))
    theorem = header.split(b'\ntheorem ')[1].split()[0]
    reject_edit(src, work/'WrongQuery.form', data.replace(record, header+b':= (fun'+changed, 1), theorem)


def operand_controls(work):
    def wrong(module, target, dependency, old, new, output, **labels):
        marker = b'# ' + target + b'\n'
        src, = [p for p in (work/module).glob('Part*.form') if marker in p.read_bytes()]
        data = src.read_bytes()
        deps, rest = data.split(marker, 1)[1].split(b'\ntheorem ', 1)
        row = rest.split(b'\n', 1)[0]
        header, proof = row.split(b':= (fun')

        def dep(label):
            name, = re.findall(rb'(?m)^# (d\d+) ' + re.escape(label) + rb'$', deps)
            return name

        ids = {key.encode(): dep(label) for key, label in labels.items()}
        prefix = b'(' + dep(dependency)
        call = prefix + old % ids
        if proof.count(call) != 1:
            raise AssertionError(f'expected one {dependency!r} application')
        changed = proof.replace(call, prefix + new % ids)
        reject_edit(src, work/output, data.replace(row, header+b':= (fun'+changed, 1), header.split()[0])

    # Exchange the low and high length bytes only in the writes_exact step.
    wrong('FormLang.Sys.KServicePacketAccess', b'FormLang.Sys.KServicePacketAccess.decoded_path',
          b'lemma:FormLang.Sys.KServicePacketAccess.Path.writes_exact',
          b' x1 x4 x5 x6 ', b' x1 x4 x6 x5 ', 'WrongLengthBytes.form')
    # Instantiate the fragment recursor with the front list instead of the tail.
    wrong('FormLang.Sys.KReadyProgressRounds',
          b'_private.FormLang.Sys.KReadyProgressRounds.0.FormLang.Sys.KReady.Progress.join',
          b'rec:FormLang.Sys.KReady.Progress.Fragment.rec',
          b' x1 x2 x5 ', b' x1 x2 x4 ', 'WrongRoundTail.form')
    # Keep the scrub proof, but prepare reset from the pre-guest machine state.
    wrong('FormLang.Sys.KInvoke', b'FormLang.Sys.KInvoke.contract',
          b'index:FormLang.Sys.KInvoke.prepareReset', b' B D ', b' B C ', 'WrongResetState.form')
    # Both constructors take the same Job. Only a grant contradicts the
    # no-grant premise, so reflexivity at prepare cannot close this arm.
    action = b'FormLang.Sys.KServiceRecovery.Action'
    wrong('FormLang.Sys.KServiceRecovery',
          b'_private.FormLang.Sys.KServiceRecovery.0.' + action + b'.approval.match_1.eq_2',
          b'Eq.refl@1', b' %(ty)s (%(grant)s x5))', b' %(ty)s (%(prepare)s x5))',
          'WrongApproval.form', ty=action, grant=action+b'.grant', prepare=action+b'.prepare')


def image_fetch_control(work):
    # Keep the supplied image and theorem fixed. Instantiate fetchW_load at
    # zero rather than OUT in just one proof step, still a Nat argument.
    src = work/'FormLang.Sys.KImage'/'Part000000.form'
    data = src.read_bytes()
    record = data.split(b'# FormLang.Sys.KImage.execution\n')[1].split(b'\n# FormLang.')[0]
    header, proof = record.split(b':= (fun')
    ids = {name: var for var, name in re.findall(rb'(?m)^# (d[0-9]+) (\S+)$', header)}
    fetch, base, zero = (ids[x] for x in (b'FormLang.Isa.fetchW_load', b'FormLang.SelfHost.OUT', b'nat:0'))
    call = b'('+fetch+b' x0 '+base+b' '
    if proof.count(call) != 1:
        raise AssertionError('expected one fetchW_load from OUT')
    changed = proof.replace(call, b'('+fetch+b' x0 '+zero+b' ')
    theorem = header.split(b'\ntheorem ')[1].split()[0]
    reject_edit(src, work/'WrongFetch.form', data.replace(record, header+b':= (fun'+changed, 1), theorem)


def ready_load_control(work):
    # A blocked probe reads both the link and the flag. On the idle branch
    # instantiate probe_count n with one load, not two. Keep the goal intact.
    src = work/'FormLang.Sys.KReady'/'Part000005.form'
    data = src.read_bytes()
    header, rest = data.split(b':= (fun', 1)
    if not header.splitlines()[0].endswith(b'.KReady.scan_spec'):
        raise AssertionError('expected the scheduler scan proof')
    proof = rest.split(b'\n# ', 1)[0]
    probes = re.findall(rb'(?m)^# (d\d+) lemma:\S+\.KReady\.probe_count$', header)
    nums = {n: d for d, n in re.findall(rb'(?m)^# (d\d+) nat:(\d+)$', header)}
    # Only the idle recurrence uses n directly, rather than a distance k - (d+1).
    use = rb'(\((?:' + b'|'.join(probes) + rb') x\d+ )' + nums[b'2'] + rb'\)'
    changed, count = re.subn(use, rb'\1'+nums[b'1']+b')', proof)
    if count != 1:
        raise AssertionError('expected one idle load recurrence')
    theorem = header.split(b'\ntheorem ')[1].split()[0]
    reject_edit(src, work/'WrongLoads.form', data.replace(proof, changed, 1), theorem)


def shared_address_control(work):
    # Keep the statement and types fixed; change a single address inside a
    # shared subterm of the compact Refill.extend proof, not its telescope.
    src = work/'FormLang.Architecture.ServiceResidentRefillExtend'/'Part000001.form'
    header, proof = src.read_bytes().split(b':= (fun')
    ids = {name: var for var, name in re.findall(rb'(?m)^# (d[0-9]+) (nat:[0-9]+)$', header)}
    old, new = (ids[f'nat:{a}'.encode()] for a in (0x11b400, 0x11b408))
    use = rb'(let r[0-9]+:=[^;]*?\b)' + old + rb'\b'
    changed, count = re.subn(use, lambda m: m[1]+new, proof)
    if count != 1:
        raise AssertionError('expected a unique shared address in extend')
    reject_edit(src, work/'WrongCell.form', header+b':= (fun'+changed, b'M_T1_extend')


def shared_premise_control(work):
    # Both operands are bound outside two successive premises. Replace the
    # left operand only in the first, leaving the second and proof intact.
    src = work/'FormLang.Architecture.ServiceResidentResponsiveFirstBill'/'Part000000.form'
    data = src.read_bytes()
    pair = re.search(rb'let (r\d+):=[^;]+;let (r\d+):=[^;]+;'
                     rb'\(forall\(\w+:[^,;]*? (\1) \2\)[^,;]*,'
                     rb'\(forall\(\w+:[^,;]*?\b\1\b[^,;]*?\b\2\b', data)
    if not pair or pair.start() >= data.index(b':= (fun'):
        raise AssertionError('expected shared operands across bill premises')
    changed = data[:pair.start(3)] + pair[2] + data[pair.end(3):]
    reject_edit(src, work/'WrongPremise.form', changed, b'M_T0_1')


def expression_budget_control(work, env):
    # The rfl witness repeats an open, cast-valued list 8192 times. One more
    # doubling exceeds the expanded budget even with a tiny application DAG.
    # Keep these synthetic modules out of the published inventory and counts.
    (work/'FormLang').mkdir()
    small, large = 'FormLang.ReplayOpen', 'FormLang.ReplayLarge'
    for module, depth in ((small, 13), (large, 14)):
        path = work.joinpath(*module.split('.')).with_suffix('.lean')
        lines = [f'namespace {module}', 'def pair (xs ys : List Int) := xs ++ ys',
                 'theorem repeated (n : Nat) :', '    let x0 := [(n : Int)]']
        lines.extend(f'    let x{i+1} := pair x{i} x{i}' for i in range(depth))
        lines.extend([f'    x{depth} = x{depth} := rfl', f'end {module}'])
        path.write_text('\n'.join(lines) + '\n')
        subprocess.run(['lean', '-R', work, '-o', path.with_suffix('.olean'), path],
                       cwd=native.ROOT, env=env, check=True, timeout=30)
    local = dict(env, LEAN_PATH=str(work) + os.pathsep + env['LEAN_PATH'])
    good, errors = migrate(work, local, [small, large])
    if good.get(small, (0,))[0] != 1 or errors != {large: f'{large}.repeated: expression budget'}:
        raise AssertionError(('open application budget', good, errors))
    if (work/large/'packet').exists() or b'\ndep List.cons:Int.ofNat ' not in (work/small/'packet').read_bytes():
        raise AssertionError('unexpected valuation or oversized packet')


def migration_controls(work, env):
    # Check the published examples before any of the mutation and repacking tests.
    for stem, module in PORT_ROOTS.items():
        parts = list((work/module).glob('*.form'))
        source = LIBRARY/f'{stem}.form'
        if len(parts) != 1 or parts[0].read_bytes() != source.read_bytes():
            raise AssertionError(f'regenerate {source.name} from {module}')
    index_evidence_control(work)
    index_spine_control(work)
    offset_control(work)
    clock_minor_control(work)
    compact_control(work)
    short_dependency_control(work)
    literal_match_control(work)
    query_owner_control(work)
    operand_controls(work)
    shared_address_control(work)
    shared_premise_control(work)
    image_fetch_control(work)
    ready_load_control(work)
    expression_budget_control(work, env)
    delivery = work/'FormLang.Architecture.ServiceResidentFulfillDelivery'/'packet'
    if b'\ndep lemma:noConfusion_of_Nat ' not in delivery.read_bytes():
        raise AssertionError('missing constructor discrimination case')
    name = PORT_ROOTS['XpsTiming']
    directory = work/name
    raw = (directory/'packet').read_bytes()
    for bad in (raw[:-4], raw+b'\0', raw + raw[4:], raw.replace(b'proof ', b'proof c 1025 ', 1)):
        if packets(work, bad) is not None:
            raise AssertionError('accepted malformed bundle')
    normal = packets(work, raw)
    legacy = subprocess.check_output([work/'port'], input=raw, timeout=20)
    if b''.join(normal) != legacy:
        raise AssertionError('bundle changed the proof source')
    # Force the two theorems into separate replay environments.
    def matches(why=''):
        ok, errors = reference(work, env, [name], True)
        if why and why in errors.get(name, ''):
            return
        if not why and ok.get(name, (0,))[0] == 2:
            return
        raise AssertionError((why, ok, errors))

    if build_proofs(work, name, 2, 1):
        raise AssertionError('could not split proof module')
    matches()
    first, last = sorted(directory.glob('*.bin'))
    saved = last.read_bytes()
    last.unlink()
    matches('different inventory')
    last.write_bytes(saved)
    first.write_bytes(saved)
    matches('different interface')
    # Wrap a witness in an identity redex. Both kernels still check this
    # proof of exactly the same proposition; the syntax comparison must fail.
    target = raw.split(b'\ntarget ', 1)[1].split(b'\n', 1)[0]
    changed = raw.replace(b'\nproof ', b'\nproof a f '+target+b' b 0 ', 1)
    (directory/'packet').write_bytes(changed)
    if build_proofs(work, name, 2, 1):
        raise AssertionError('mutation was not well typed')
    matches('different witness')


def publish_sources(work, destination, accepted, *, tree):
    """Publish only complete matched sources, once, under a stable private parent."""
    if not accepted or (not tree and len(accepted) != 1):
        raise ValueError('expected complete matched inventories')
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        stage = Path(tmp)/'verified'
        stage.mkdir()
        # A rejected module can leave a valid prefix in work. Never discover
        # inventories by scanning the work directory, even on a successful sweep.
        for name, (count, _) in accepted.items():
            target = stage
            if tree:
                target = stage/name
                target.mkdir()
            first = 0
            for part in sorted((work/name).glob('*.form')):
                data = part.read_bytes()
                indices = [int(i) for i in re.findall(rb'(?m)^theorem M_T(\d+)_', data)]
                if (part.name != f'Part{first:06}.form' or not part.with_suffix('.bin').is_file()
                        or not indices or len(indices) != data.count(b'\ntheorem ')
                        or indices != list(range(first, first+len(indices)))):
                    raise ValueError(f'inconsistent checked part: {part}')
                first += len(indices)
                (target/part.name).write_bytes(data)
            if first != count:
                raise ValueError(f'incomplete checked inventory: {name}')
        if os.path.lexists(destination):
            raise FileExistsError(destination)
        stage.rename(destination)


def publication_control(work, accepted):
    # One flat part and one split inventory, surrounded by other private work.
    timing = PORT_ROOTS['XpsTiming']
    refill = 'FormLang.Architecture.ServiceResidentRefillExtend'
    pair = {name: accepted[name] for name in (timing, refill)}
    flat = work/'Flat'
    publish_sources(work, flat, {refill: pair[refill]}, tree=False)
    tree = work/'Published'
    publish_sources(work, tree, pair, tree=True)
    expected = {p.relative_to(work): p.read_bytes() for name in pair for p in (work/name).glob('*.form')}
    actual = {p.relative_to(tree): p.read_bytes() for p in tree.rglob('*') if p.is_file()}
    if {p.name for p in tree.iterdir()} != set(pair) or len(expected) != 3 or actual != expected:
        raise AssertionError('different published inventories')
    single = {p.name: p.read_bytes() for p in flat.iterdir()}
    if single != {p.name: data for p, data in expected.items() if p.parent.name == refill}:
        raise AssertionError('different single-inventory publication')
    try:
        publish_sources(work, tree, pair, tree=True)
    except FileExistsError:
        pass
    else:
        raise AssertionError('replaced a prior export')
    # No part of the first module can escape if the second is incomplete.
    count, params = pair[refill]
    pair[refill] = (count+1, params)
    incomplete = work/'Incomplete'
    try:
        publish_sources(work, incomplete, pair, tree=True)
    except ValueError:
        if not os.path.lexists(incomplete):
            return
    raise AssertionError('published a partial collection')


def inventory_size(env, modules, accepted):
    # Count independently of extraction, including modules that fail partway
    # through. An accepted prefix must never be advertised as a complete port.
    run = subprocess.run(['lean', '--run', 'scripts/PortInventory.lean', *modules],
                         cwd=native.ROOT, env=env, check=True, text=True,
                         stdout=subprocess.PIPE, timeout=120)
    rows = [line.split() for line in run.stdout.splitlines()]
    if [name for name, _ in rows] != modules:
        raise ValueError('different compiled module inventory')
    total = 0
    for name, number in rows:
        count = int(number)
        if name in accepted and accepted[name][0] != count:
            raise ValueError(f'incomplete theorem inventory: {name}')
        total += count
    return total


def inventory_control(env, accepted):
    # A consistent extractor and matcher could both omit the same theorem.
    name = 'FormLang.Sys.KImage'
    count, params = accepted[name]
    if count <= 1:
        raise AssertionError('expected multiple image theorems')
    try:
        inventory_size(env, [name], {name: (count - 1, params)})
    except ValueError as ex:
        if str(ex) == f'incomplete theorem inventory: {name}':
            return
        raise
    raise AssertionError('accepted truncated image inventory')


def ports(work, args):
    survey = args.sweep or args.sweep_sys
    sweep = bool(survey)
    destination = survey.absolute() if isinstance(survey, Path) else None
    if sweep:
        pattern = 'FormLang/Sys/*.lean' if args.sweep_sys else 'FormLang/Architecture/ServiceResident*.lean'
        tracked = subprocess.check_output(['git', 'ls-files', pattern],
                                           cwd=native.ROOT, text=True).splitlines()
        modules = [path[:-5].replace('/', '.') for path in tracked]
    elif args.port:
        name, output = args.port
        modules = [name]
        destination = Path(output).absolute()
    else:
        modules = PORT_CASES
    if destination is not None and (os.path.lexists(destination) or not destination.parent.is_dir()):
        raise ValueError('expected a new output directory in an existing parent')
    if not modules or len(set(modules)) != len(modules):
        raise ValueError('empty or duplicate inventory')
    env = migration_tools(work, modules)
    accepted, rejected = {}, {}
    # Keep each extraction process inside the same resource guard as the
    # supported single-inventory invocation, including its bounded retry.
    # Sys contains particularly large compiled witnesses. Survey it in
    # smaller sequential batches, still reimporting each match in isolation.
    batch_size = 24 if args.sweep_sys else 128

    def replay(start):
        batch = modules[start:start+batch_size]
        good, errors = migrate(work, env, batch, sweep)
        return start, batch, good, errors, inventory_size(env, batch, good)

    starts = range(0, len(modules), batch_size)
    entries = 0
    for start, batch, good, errors, count in ordered_jobs(replay, starts, 3 if args.sweep else 1):
        entries += count
        if not sweep and errors:
            raise ValueError(errors)
        accepted.update(good)
        rejected.update(errors)
        if sweep:
            for name in batch:
                if name in errors:
                    print('reject', name, errors[name])
                else:
                    print('match', name, *good[name])
            print(f'Processed {start+len(batch)}/{len(modules)}', flush=True)
    if sweep:
        print(f'Theorem entries in complete inventories: {sum(x for x, _ in accepted.values())}/{entries}')
        print('Rejections:', Counter(error.split(': ')[-1] for error in rejected.values()).most_common())
    if destination is not None:
        publish_sources(work, destination, accepted, tree=sweep)
    elif not sweep:
        inventory_control(env, accepted)
        publication_control(work, accepted)
        migration_controls(work, env)
        print('PASS: complete inventories, single and batch publication, bundle and frame boundaries, '
              'interfaces, wrong index, missing successor, shifted offset, wrong minor, shared address, '
              'shared premise, wrong literal branch, wrong query owner, wrong fetch base, '
              'wrong probe loads and changed proofs')
    print(f'Validated {len(accepted)}/{len(modules)} complete theorem inventories, '
          f'{sum(x for x, _ in accepted.values())} theorems, '
          f'{sum(y for _, y in accepted.values())} typed parameters')


def migrated(work):
    """Select real closed declarations; do not silently discard unsupported fields."""
    tool = work/'values'
    for cmd in ([FORM, '--assembly', native.ROOT/'scripts/PortValues.form', work/'values.s', '--unverified'],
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


def architecture_witnesses(model):
    authority = form_source.declarations(native.sibling(LIBRARY/'Authority.form', native.MAX_TEXT))
    expected = [f'{i} '.encode() + line for i, line in enumerate(authority, 850)]
    rows = (native.ROOT/'bootstrap/host.txt').read_bytes().splitlines()
    if len(expected) != 9 or [row for row in rows if re.match(rb'85[0-8] ', row)] != expected:
        raise ValueError('embedded architecture prelude differs from Authority.form')

    # Native checking validates profile syntax, signatures and closure pins.
    # Independently account for every local witness, never a trusted entry.
    profile = model.read_bytes().decode('ascii').splitlines()
    version = 2 if model in (SYSTEM/'Architecture.form', XPS/'XpsFirmware.form', XPS/'XpsEvent.form') else 1
    if not profile or profile[0] != f'architecture {version}':
        raise ValueError(f'{model}: expected architecture {version}')
    witnesses = {}
    module = None
    prefixes = {'proc': 'ArchProc_', 'law': 'ArchLaw_', 'result': 'ArchResult_',
                'flow': 'ArchFlow_'}
    for line in profile[1:]:
        kind, name, *args = line.split(' ')
        if kind == 'module' and name not in witnesses:
            module = name
            witnesses[module] = Counter()
        elif module and kind == 'cut':
            witnesses[module][f'ArchFlow_{name}_{args[0]}'] += 1
        elif module and kind in prefixes:
            witnesses[module][prefixes[kind] + name] += 1
            if kind == 'proc' and '/' in args[1]:
                witnesses[module]['ArchLocal_' + name] += 1
        elif not module or kind != 'trust':
            raise ValueError(f'unexpected architecture record: {line!r}')
    if not witnesses or not all(witnesses.values()):
        raise ValueError('empty kernel architecture or witness inventory')
    return witnesses


def hosted(work, modules):
    # Include every proof-bearing kernel root and its actual imports. Do not
    # silently omit new layout and policy consumers as the kernel evolves.
    terms = re.compile(rb'(?m)^[ \t]*(?:import|def|theorem|structure|inductive|layout|bitlayout|policy|dispatch|(?:mask|word)(?![ \t]+=))[ \t]+')
    # Key by full path: the Linux application and firmware roots both
    # contain a Probe.form, and their architecture obligations differ.
    models = (SYSTEM/'Architecture.form', SYSTEM/'XpsHardware.form',
              XPS/'XpsFirmware.form', XPS/'XpsDevices.form', XPS/'XpsEvent.form')
    witnesses, owners = {}, {}
    for model in models:
        for name, expected in architecture_witnesses(model).items():
            root = model.parent/f'{name}.form'
            if root in owners:
                raise ValueError(f'{root}: multiple architecture profiles')
            witnesses[root], owners[root] = expected, model.stem
    # Replay the legacy fixtures' imports and the private v1 device profiles.
    # Never exempt a v2 module, including the returning probe and OS relay.
    plain = {'Console', 'LeafProbe', 'Monitor', 'PolicyProbe', 'RouteProbe', 'Stream', 'WordProbe'}
    fixtures = set()
    kernel, marked = [], set()
    for path in sorted([*SYSTEM.glob('*.form'), *XPS.glob('*.form')]):
        if path == XPS/'Lanes.form':  # Affine only, exercised by the VPADDQ gate.
            continue
        source = native.sibling(path, native.MAX_TEXT)
        if re.search(rb'(?m)^system implements ', source):
            if path not in owners or f'system implements {owners[path]}'.encode() not in source.splitlines():
                raise ValueError(f'{path}: unexpected architecture')
            marked.add(path)
            if owners[path] in ('XpsHardware', 'XpsDevices'):
                fixtures.add(path)
        elif path.parent == SYSTEM and path.stem in plain and b'system' in source.splitlines():
            fixtures.add(path)
        if path in marked or terms.search(source):
            kernel.append(path)
    if marked != witnesses.keys():
        raise ValueError(f'architecture inventory mismatch: {sorted(marked ^ witnesses.keys())}')
    if not {'Frame', 'Charges', 'Pages', 'Pte', 'PageMasks', 'WordProbe', 'Words', 'WordLaw',
            'Leaves', 'LeafGuard', 'LeafResults', 'LeafProbe', 'RunLaw', 'Routes', 'RouteLaw'} <= {p.stem for p in kernel}:
        raise ValueError('missing system proof roots')
    roots = [LIBRARY/'Equality.form', *(LIBRARY/f'{n}.form' for n in sorted(HOSTED)),
             native.ROOT/'examples/conversion.form', native.ROOT/'examples/dialogue.form',
             *kernel, native.ROOT/'scripts/LevelLaw.form',
             LIBRARY/'XpsBounds.form', *migrated(work)]
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        results = [emitted(path, Path(tmp)/f'raw{i}', unverified=path in fixtures)
                   for i, path in enumerate(roots)]
    eq = modules['Equality'].terms
    if results[0][0] != parsed(*eq.values()) or results[0][2] != [n.decode() for n in eq]:
        raise AssertionError('hosted Equality differs from bare oracle')
    distinct = {}
    for path, (data, verdict, names) in zip(roots, results):
        if path.parent in (SYSTEM, XPS):
            commits = (op for op, _ in struct.iter_unpack('<2Q', data[8:]) if op in (7, 8))
            actual = Counter()
            for name, op in zip(names, commits, strict=True):
                if name.startswith(('ArchProc_', 'ArchLocal_', 'ArchLaw_', 'ArchResult_', 'ArchFlow_')):
                    if op != 8:
                        raise ValueError(f'{path}: {name} is not a theorem')
                    actual[name] += 1
            expected = witnesses.get(path, Counter())
            if actual != expected:
                raise ValueError(f'{path}: missing {expected - actual}, extra {actual - expected}')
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


def route_abi():
    # Read only the frozen BSS initializer, not the later success-message stores.
    probe = (SYSTEM/'RouteProbe.form').read_text()
    _, start, body = probe.partition('\np = addr expected\n')
    body, end, _ = body.partition('\n\nn = 0\nscan:\n')
    if not start or not end or '\nspace expected 512\n' not in probe:
        raise ValueError('unexpected RouteProbe initializer')
    tags, routes = [], {}
    for line in body.splitlines():
        tag = re.fullmatch(r'if (Gate_[A-Za-z0-9_]+) != ([0-9]+) goto fail', line)
        if tag and int(tag[2]) == len(tags) and tag[1] not in tags:
            tags.append(tag[1])
            continue
        store = re.fullmatch(r'store8 p ([0-9]+) ([0-9]+)', line)
        if store and 0 < int(store[1]) == len(tags)-1:
            key = int(store[2])
            if key < 512 and key not in routes:
                routes[key] = tags[-1]
                continue
        raise ValueError(f'unexpected RouteProbe assertion: {line!r}')
    if (len(tags) != 35 or tags[0] != 'Gate_Miss' or len(routes) != 312
            or set(routes.values()) != set(tags[1:])):
        raise ValueError('frozen routing ABI changed')
    return routes


def routing_frames(work):
    routes = route_abi()
    root = work/'Routes.form'
    root.write_bytes(native.sibling(SYSTEM/'Routes.form', native.MAX_TEXT))
    _, verdict, imports = emitted(root, work/'routes.bin')
    proofs = int(verdict.split()[-1])
    cases = []
    for start in range(0, 512, 128):
        lines, names = ['import Routes'], imports.copy()
        for key in range(start, start+128):
            ref = f'Gate_K{key}'
            if key not in routes:
                # Unlisted keys have no generated constant. Pack low bit first.
                ref = f'Hole{key}'
                bits = ' '.join('Gate_Hi' if key & (1 << i) else 'Gate_Lo' for i in range(9))
                lines.append(f'def {ref} : Gate_Key := Gate_Pack {bits}')
                names.append(ref)
            tag = routes.get(key, 'Gate_Miss')
            lines.append(f'theorem key{key} : Gate_At {ref} {key} {tag} := Gate_Here {ref}')
            names.append(f'key{key}')
        path = work/f'Part{start//128}.form'
        path.write_text('\n'.join(lines)+'\n')
        case = emitted(path, path.with_suffix('.bin'))
        if case[1:] != (f'ok {len(names)} {proofs+128}', names):
            raise AssertionError(f'{path}: unexpected routing proof inventory')
        cases.append(case)
    source = (work/'Part0.form').read_text()
    needle = ' 39 Gate_pid :='
    if source.count(needle) != 1:
        raise AssertionError('missing or ambiguous routing tag for key39')
    line = source.count('\n', 0, source.index(needle)) + 1
    bad, output = work/'WrongTag.form', work/'wrong.bin'
    bad.write_text(source.replace(needle, ' 39 Gate_tid :='))
    try:
        emitted(bad, output)
    except subprocess.CalledProcessError as exc:
        expected = f'{bad}:{line}: declaration key39 failed type checking\n'.encode()
        if exc.returncode != 1 or exc.stderr != expected or output.exists():
            raise
    else:
        raise AssertionError('accepted changed routing tag for key39')
    return cases


def routing_parity(work):
    check(work, routing_frames(work), 0)
    print('PASS: Lean replay of 512 routing numerals and tags, wrong tag rejected by Form')


def test(work):
    routing_parity(work)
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
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--port', nargs=2, metavar=('MODULE', 'NEW_DIRECTORY'),
                      help='publish a complete rechecked FormLang theorem inventory')
    mode.add_argument('--ports', action='store_true', help='run compiled proof migration controls')
    mode.add_argument('--sweep', nargs='?', const=True, type=Path, metavar='NEW_DIRECTORY',
                      help='report all resident outcomes; optionally publish matched inventories by module')
    mode.add_argument('--sweep-sys', nargs='?', const=True, type=Path, metavar='NEW_DIRECTORY',
                      help='report all tracked Sys outcomes; optionally publish matched inventories by module')
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        if args.port or args.ports or args.sweep or args.sweep_sys:
            try:
                ports(Path(tmp).resolve(), args)
            except (ValueError, FileExistsError, FileNotFoundError) as ex:
                cli.exit(1, f'proof migration refused: {ex}\n')
        else:
            test(Path(tmp).resolve())
