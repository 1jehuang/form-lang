"""Observe the deployed .form path and replay bytes, not producer verdicts.

The RV64 witnesses, input files, module stream, and installed ELF go to one
Lean verifier. In particular a stale frame cannot replace the proof of a
changed source. This is a differential test, not a guest execution proof.
"""
from copy import deepcopy
import importlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

native = importlib.import_module('native-build')
ROOT = native.ROOT
COMPILER = ROOT/'bootstrap/native.elf'


def words(data):
    return [w for w, in struct.iter_unpack('<Q', data)]


def capture(work, path, siblings=(), *, proof_only=False, reservations=None, unverified=False):
    files = [[list(os.fsencode(f.stem)), list(f.read_bytes())] for f in (path, *siblings)]
    # No host text parser or generated proof syntax is passed to Lean.
    resolved = native.resolve(path, path.read_bytes(), COMPILER, work)
    module = native.kernel('module', COMPILER, work)
    n, code, raw = native.stage(module, resolved, native.SERIAL, 1100000,
                                large=True, start=10000000)
    if code or not raw:
        raise AssertionError(f'{path}: module status {code}')
    tag, program, jobs = native.decode_jobs(n, raw)
    t = dict(count=n, bytes=list(native.narrow(raw)), logic=[], affine=[], terms=None)
    if proof_only:
        assert not program and n
        image = payload = b''
        artifact = None
        args = ['--check', path]
    else:
        sys = program if tag == 1 else native.assemble(
            program, native.kernel('registers-seed', COMPILER, work))
        if isinstance(sys, native.VectorProgram):
            elf, image, payload = native.compile_simd(sys, COMPILER, 'elf', work)
            if reservations is not None:
                # These are real, well-formed scalar artifacts, not corrupted bytes.
                # None may stand in for the final image verified by the host.
                old, isa, raw_body = native.compile_snapshot(
                    sys.scalar, COMPILER, 'elf', need_image=True)
                assert old[:0x5000] == elf[:0x5000] and len(old) == len(elf)
                assert old != elf and isa != image and raw_body != payload
                reservations['elf'] = list(old)
        else:
            elf, image, payload = native.compile_snapshot(sys, COMPILER, 'elf', need_image=True)
        assert elf[0x5000:] == payload
        artifact = list(elf)
        out = work/f'{path.stem}.elf.out'
        args = ['--kind', 'elf', path, out]
    # Replay the common grammar on the exact cold core as well as the live
    # command. Independent RV64 runs determine the expected ELF, not either
    # candidate. Never accept a prior publication as a fresh one.
    for host in [work/'cold/core', ROOT/'form']:
        if not proof_only:
            out.write_bytes(b'prior')
        # The frozen cold command predates proof-link admission. Exercise it
        # on the same source, not an option outside its command grammar.
        extra = ['--unverified'] if unverified and host == ROOT/'form' else []
        subprocess.run([host, *args, *extra], check=True, env={'PATH': ''}, timeout=60)
        if not proof_only and out.read_bytes() != elf:
            raise AssertionError(f'{path}: {host.name} installed ELF differs from RV64 run')

    for rule, names, text in jobs:
        if rule == 'term':
            assert t['terms'] is None
            frame = native.parse_terms(text, COMPILER, work, names, image, large=True,
                                       program=program, payload=payload)
            t['terms'] = words(frame)
            if reservations is not None:
                for label, rows, code in [('ISA', isa, payload), ('payload', image, raw_body)]:
                    stale = native.parse_terms(text, COMPILER, work, names, rows, large=True,
                                               program=program, payload=code)
                    assert stale != frame
                    reservations[label] = words(stale)
        elif rule == 'logic':
            frame = native.parse_logic(text, COMPILER, work)
            t['logic'].append(words(frame))
        elif rule == 'affine':
            frame = native.parse_affine(text, image, COMPILER, work)
            t['affine'].append(words(frame))
        else:
            raise AssertionError(rule)
        kernel = native.kernel(rule, COMPILER, work)
        _, index, verdict = native.stage(kernel, frame, None, 1, large=rule == 'term')
        if verdict != 1 or (rule == 'term' and index != len(names)):
            raise AssertionError((path, rule, names, verdict, index))
    return dict(files=files, transcript=t, elf=artifact)


def mutations(case):
    for name, field, index in [('magic', 'elf', 0), ('entry', 'elf', 24),
                               ('monitor', 'elf', 0x1004), ('page table', 'elf', 0x4000),
                               ('first payload', 'elf', 0x5000), ('terminal', 'elf', -1)]:
        bad = deepcopy(case)
        bad[field][index] ^= 1
        yield name, bad
    for key in ['logic', 'affine', 'terms']:
        bad = deepcopy(case)
        bad['transcript'][key] = None if key == 'terms' else []
        yield 'missing ' + key, bad
        bad = deepcopy(case)
        if key == 'terms':
            bad['transcript'][key][-1] += 1
        elif key == 'logic':
            # Change a canonical unused operand without affecting the raw tactic.
            bad['transcript'][key][0][3] += 1
        else:
            bad['transcript'][key][0][3] += 1  # a different ISA
        yield 'changed ' + key, bad
    bad = deepcopy(case)
    bad['transcript']['logic'].reverse()
    yield 'reordered frames', bad
    bad = deepcopy(case)
    bad['transcript']['logic'].append(case['transcript']['logic'][0])
    yield 'extra frame', bad
    bad = deepcopy(case)
    bad['transcript']['bytes'].append(0)
    yield 'job suffix', bad
    bad = deepcopy(case)
    bad['transcript']['count'] -= 1
    yield 'count', bad
    bad = deepcopy(case)
    bad['files'].pop()
    yield 'absent import', bad
    bad = deepcopy(case)
    bad['files'][1][1] = list(b'import Mixed\n')
    yield 'import cycle', bad
    bad = deepcopy(case)
    bad['files'].append([list(b'Extra'), list(b'def V : Type := Prop\n')])
    yield 'unreachable sibling', bad
    bad = deepcopy(case)
    bad['files'][1:] = reversed(bad['files'][1:])
    yield 'wrong read order', bad
    bad = deepcopy(case)
    bad['files'][0][1][0] += 256
    yield 'source narrowing', bad
    bad = deepcopy(case)
    bad['elf'][0] += 256
    yield 'output narrowing', bad
    bad = deepcopy(case)
    bad['elf'] = None
    yield 'executable offered as proof-only', bad
    # A use directive itself is erased, so change only the source here.
    bad = deepcopy(case)
    root = bad['files'][0][1]
    root[:] = bytes(root).replace(b'use first;', b'use later;')
    yield 'self reference', bad
    # Replace both the module bytes and their source. A proof of the previous
    # goal is still a valid raw stack execution, but cannot prove this claim.
    for label, old, new in [('unproved goal', b'A -> A', b'A -> B'),
                            ('stale program', b'P 2 0 1', b'P 2 1 0')]:
        bad = deepcopy(case)
        for stream in [bad['files'][0][1], bad['transcript']['bytes']]:
            before = bytes(stream)
            assert old in before
            stream[:] = before.replace(old, new)
        yield label, bad


def check_denials(work):
    """Stage a valid prefix, fail the final claim and preserve a real destination."""
    bad = work/'Bad.form'
    out = work/'kept.elf'
    out.write_bytes(b'previous\x00bytes')
    prior = out.stat()
    for program, claim, diagnostic in [
            (b'P 2 0 1', b'A -> B by logic intro; exact 1', b'theorem bad failed'),
            (b'P 2 0 1', b'out2 = in0 by affine', b'theorem bad failed'),
            (b'P 2 0 1', b'forall (P : Prop), P by term fun (P : Prop) => P',
             b'declaration bad failed type checking'),
            (b'registers\nvectors a\na = a + a', b'out2 = in0 by affine',
             b'affine requires only RV64 register loads')]:
        bad.write_bytes(program + b'\ntheorem ok : A -> A by logic intro; exact 1\n'
                        b'theorem bad : ' + claim + b'\n')
        p = subprocess.run([ROOT/'form', '--kind', 'elf', bad, out, '--unverified'], env={'PATH': ''}, timeout=60,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode != 1 or diagnostic not in p.stdout:
            raise AssertionError((claim, p.returncode, p.stdout))
        if not os.path.samestat(out.stat(), prior) or out.read_bytes() != b'previous\x00bytes':
            raise AssertionError(f'{claim!r}: failed proof replaced destination')


def main(work):
    core = importlib.import_module('check-lean-free').cross_build(work)
    check_denials(work)
    path = work/'Mixed.form'
    lib = work/'Base.form'
    common = work/'Common.form'
    common.write_bytes(b'def U : Type := Prop\n')
    lib.write_bytes(b'import Common\ndef V : Type := U\n')
    path.write_bytes(b'''import Base
P 2 0 1
theorem first : A -> A by logic intro; exact 1
theorem copy : forall (P : U), P -> P by term fun (P : U) (h : P) => h
theorem sum : out2 = in0 + in1 by affine
theorem later : A -> A by logic use first; exact 1
def ByteFold : Type4 := forall (B : Type2) (L : Type3),
  (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L
def source : ByteFold := @source
def payload : ByteFold := @payload
''')
    loop = work/'Loop.form'
    loop.write_bytes(b'registers x\nx = 0\nloop:\nx = x + 1\nif x < 4 goto loop\n')
    mixed = capture(work, path, [lib, common])
    positive = [('mixed', mixed), ('labels', capture(work, loop, unverified=True))]
    for f in ('double', 'image'):
        positive.append((f, capture(work, ROOT/f'examples/{f}.form')))
    for f in ('Ledger', 'BoundLedger'):
        positive.append((f, capture(work, ROOT/f'FormLang/{f}.form', proof_only=True)))
    negative = list(mutations(mixed))
    vector = work/'Vector.form'
    vector.write_bytes(b'''registers
vectors a
a = a + a
theorem sound : A -> A by logic intro; exact 1
def ImageFold : Type4 := forall (W : Type2) (I : Type3),
  (W -> W) -> (W -> W) -> W -> (W -> W -> W -> W -> I -> I) -> I -> I
def compact : ImageFold := @image
def ByteFold : Type4 := forall (B : Type2) (L : Type3),
  (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L
def original : ByteFold := @source
def patched : ByteFold := @payload
''')
    stale = {}
    simd = capture(work, vector, reservations=stale, unverified=True)
    positive.extend([('vector quotes', simd), ('mixed loop', capture(work, ROOT/'examples/simd.form', unverified=True))])
    for name in ('elf', 'ISA', 'payload'):
        bad = deepcopy(simd)
        if name == 'elf':
            bad['elf'] = stale[name]
        else:
            bad['transcript']['terms'] = stale[name]
        negative.append((f'unpatched {name}', bad))
    cases = positive + negative
    paths = []
    for i, (_, c) in enumerate(cases):
        target = work/f'capture{i}.json'
        target.write_text(json.dumps(c, separators=(',', ':')))
        paths.append(target)
    result = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/ProofReplay.lean', core, *paths],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, timeout=200, check=True)
    answers = result.stdout.splitlines()
    if len(answers) != len(cases):
        raise AssertionError(result.stdout[:2000])
    failures = [(label, actual) for i, ((label, _), actual) in enumerate(zip(cases, answers))
                if actual != ('ok' if i < len(positive) else 'reject')]
    if failures:
        raise AssertionError(failures)
    print(f'PASS: {len(positive)} proof replays with verified core and live ELFs, '
          f'{len(negative)} rejected mutations; 4 CLI failures preserved the prior file')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        main(Path(tmp).resolve())
