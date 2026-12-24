#!/usr/bin/env python3
"""Check surface equivalence, the closed toy proof and its QEMU comparator.

No candidate arguments, policy selection, publication, or alternate release path.
"""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from rv64_guest import halted


ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT/'scripts/native-build.py'
SPEC = 'demo-copy/toy-v6/exact-scope'
EXPECTED = {
    'policy': 'FormLang.Experiments.RuntimeReleaseDemo.releasePolicy',
    'architecture': 'demoArch',
    'scope': ('Toy copy-and-halt instruction set only. Inputs: short and long. Competitors: '
              'all legal terminating copy programs in the toy model. Not x86 or RV64.'),
    'assumptions': [
        'A toy instruction has its specified effect and per-case cost.',
        ('The two-byte data address space contains a read-only initialized input at 0 and a '
         'write-only output at 1. Each copy reads then writes one byte.'),
        'Common per-case timing overhead can be any natural number.',
    ],
    'metrics': ['artifact bytes', 'modeled cycles'],
    'runtime': True,
}


def spec(registry):
    # Pin the reviewed entry, including scope, not just the spelling of its key.
    entry = registry.get(SPEC)
    if entry != EXPECTED or entry['runtime'] is not True:
        raise ValueError('unrecognized toy release spec')


def check_spec():
    spec(json.loads((ROOT/'config/runtime-policies.json').read_text()))
    for other in ({'other': EXPECTED}, {SPEC: dict(EXPECTED, policy='Other.policy')},
                  {SPEC: dict(EXPECTED, metrics=['modeled cycles'])}, {SPEC: dict(EXPECTED, architecture='addArch')},
                  {SPEC: dict(EXPECTED, runtime=False)}, {SPEC: dict(EXPECTED, assumptions=[])}):
        try:
            spec(other)
        except ValueError:
            continue
        raise AssertionError('accepted a different spec')
    print('PASS: pinned', SPEC, 'and rejected altered specs')


def check_surfaces(work):
    # Keep the statement fixed. Substitute only in the proof, once on the
    # emission side and once on each of the artifact, architecture and runtime obligations.
    library = work / 'surfaces'
    library.mkdir()
    for source in (ROOT / 'FormLang').glob('*.form'):
        shutil.copyfile(source, library / source.name)
    source = library / 'SysRelease.form'
    frame = work / 'surfaces.frame'
    cmd = [ROOT / 'form', '--proof-frame', source, frame]
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
    if result.returncode or 'checked sys_release_iff_asm by term' not in result.stdout.splitlines():
        raise AssertionError(result)
    checked = frame.read_bytes()
    statement, proof = source.read_text().rsplit('  by term ', 1)
    for old, new in [('emit d a', 'emit d rNil'), ('runtime a))', 'runtime rNil))'),
                     ('arch runtime a))', '(fun (f : RArchFields) => RTrue) runtime a))'),
                     ('runtime a))', 'RFalse a))')]:
        if proof.count(old) != 1:
            raise AssertionError(old)
        source.write_text(statement + '  by term ' + proof.replace(old, new))
        result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
        if (result.returncode != 1 or result.stderr.strip() !=
                f'{source}:29: declaration sys_release_iff_asm failed type checking' or frame.read_bytes() != checked):
            raise AssertionError((new, result))
    print('PASS: native Sys/assembly release parity, changed output, artifact, architecture and runtime rejected')


def check_terms(work):
    for source in (ROOT/'FormLang').glob('Release*.form'):
        shutil.copyfile(source, work/source.name)
    probe = work/'Probe.form'

    def check(declaration, failure=None):
        probe.write_text('import ReleaseDemo\n' + declaration + '\n')
        result = subprocess.run([sys.executable, BUILD, '--check', probe], cwd=ROOT,
                                capture_output=True, text=True, timeout=120)
        if failure:
            if (result.returncode != 1 or result.stderr.strip() !=
                    f'declaration {failure} failed type checking'):
                raise AssertionError((failure, result))
        elif result.returncode or 'checked dAdmission by term' not in result.stdout.splitlines():
            raise AssertionError(result)

    # Bind the closed proof to the literal bytes and complete policy, rather
    # than merely relying on the type aliases for the winner and release.
    binding = ('theorem literal : Released DWorld DChoice DAllowed DTag dModel DReference '
               'demoArch RTrue (rCons rOne (rCons rZero rNil)) by term dFullCert')
    check(binding)
    check(binding.replace('rCons rOne', 'rCons rTwo'), 'literal')
    check(binding.replace('DReference', '(fun (v : RView DChoice) => RTrue)'), 'literal')
    check('theorem timingOnly : DReleased dFirst by term dFastest dNoOverhead', 'timingOnly')
    check('theorem omittedGlue : RAccounted DChoice DChoice DTag DTag '
          '(dCost (dOverhead rOne rTwo)) dBody (dGlue dNoOverhead) dFirst '
          'by term dAccounted (dOverhead rOne rTwo)', 'omittedGlue')
    check('theorem noSafeReplacement : RSafetyZeroCost DChoice DChoice DTag DTag '
          '(dCost dNoOverhead) (dCycles dNoOverhead) DFunctional (fun (b : RBytes) => RFalse) '
          'by term dSafetyFree dNoOverhead', 'noSafeReplacement')
    check('theorem stale : RValid rTwo (rAttempt rOne rZero rOne RTrue RTrue RFalse RFalse '
          'DInputInit rTwo rZero rOne rOne rRead) by term dLoadValid', 'stale')
    # Omit all attempted accesses only from the model. The independently
    # stated reference still sees them, so the exactness proof must fail.
    source = work/'ReleaseToyCost.form'
    original = source.read_text()
    source.write_text(original.replace('DBoundary rTwo DSeen',
        'DBoundary rTwo (fun (i : DChoice) (b : RBytes) (e : RAttempt) => RFalse)'))
    check(binding, 'dExact')
    print('PASS: native dFullCert + dAdmission, wrong bytes/reference, timing-only proof, '
          'missing safe replacement, stale access, omitted accesses and omitted glue rejected')


def check_guest(work):
    image = work/'release.elf'
    subprocess.run([sys.executable, BUILD, '--unverified', ROOT/'bootstrap/release.form', image], cwd=ROOT,
                   check=True, timeout=120, stdout=subprocess.DEVNULL)
    base = 0x82000000 + 8*524287

    def run(length, words, expected):
        # Poison the output word to detect a missing write on either path.
        frame = struct.pack(f'<{len(words)+2}Q', 0xdeadbeef, length, *words)
        with tempfile.TemporaryDirectory(dir=work) as td:
            tmp = Path(td)
            snapshot = tmp/'frame'
            snapshot.write_bytes(frame)
            loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
            with halted(image, tmp, loaders, expected_input=(base, frame)) as dump:
                found = dump(base, len(frame), 'verdict')
            if found != struct.pack('<Q', expected) + frame[8:]:
                raise AssertionError((length, words, expected, found))

    run(2, (1, 0), 1)
    bad = [b'', b'\x01', b'\x02\x00', b'\x00\x01', b'\x01\x00\x00', b'\x01\x00\xff',
           b'\x01\x01\x00', b'\xff\xff']
    bad.extend((1 ^ (1 << bit)).to_bytes(2, 'little') for bit in range(16))
    for data in bad:
        run(len(data), data, 0)
    # Full-word comparisons. A stale winning pair must not override length.
    for length, words in ((0, (1, 0)), (1, (1, 0)), ((1 << 32) + 2, (1, 0)),
                          (2, (257, 0)), (2, (1, 256)), (2, ((1 << 63) + 1, 0))):
        run(length, words, 0)
    print('PASS: QEMU accepts 01 00 only in byte controls, rejects all 16 bit flips, '
          'length mismatches and non-octet words')


if __name__ == '__main__':
    check_spec()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        root = Path(directory).resolve()
        check_surfaces(root)
        check_terms(root)
        check_guest(root)
