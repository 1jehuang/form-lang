#!/usr/bin/env python3
"""Rehearse native certification, replay and rejection without any PATH tools.

The test harness can use Python. The publisher receives no scripts, Git,
Lean modules or external tools, including when run against the extracted ZIP.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SPEC = 'demo-copy/toy-v6/exact-scope'
CERT = 'ReleaseWitness.demoLiteral'
LEAN = 'FormLang.Experiments.RuntimeReleaseDemo.fullCert'
SNAPSHOT = 'dacb54d7ccc90eac417c9f33eb5fc7714435694d'


def check_source_pins():
    """The revision identifies proof inputs, not the mutable current HEAD."""
    table = {int(k): v for k, v in (line.split(' ', 1) for line in
             (ROOT/'bootstrap/host.txt').read_text().splitlines())}
    if table[577] != SNAPSHOT:
        raise AssertionError('review the changed release source revision')
    for i in (*range(170, 180), 470, *range(500, 507)):
        name = table[i]
        pinned = subprocess.check_output(['git', '--no-replace-objects', 'cat-file', 'blob',
                                          f'{SNAPSHOT}:{name}'], cwd=ROOT)
        if pinned != (ROOT/name).read_bytes() or sha256(pinned).hexdigest() != table[i+10]:
            raise AssertionError(f'changed audited source: {name}')
    print('PASS: Form and Lean proof, comparator, tool and registry pins at', SNAPSHOT)


def exercise(work):
    def publish(where, candidate='candidate', certificate=CERT, spec=SPEC, *, ok=False):
        result = subprocess.run(['./form', '--publish', candidate, 'proof.zip', '--spec',
                                 spec, '--certificate', certificate], cwd=where, env={'PATH': ''},
                                capture_output=True, timeout=150)
        if result.returncode != (0 if ok else 1):
            raise AssertionError((candidate, certificate, spec, result.returncode, result.stderr))
        if ok and not {b'checked demoLiteral by term', b'checked sealedArchitecture by term'} <= set(result.stdout.splitlines()):
            raise AssertionError('missing literal or architecture proof')
        return result

    # The toy closure has eight sources. Other registered specs also use
    # Release*.form names and must not leak into this bundle.
    sources = [ROOT / 'FormLang' / f'Release{s}.form' for s in
               ('Witness', 'Demo', 'Rules', 'ToyCost', 'Toy', '', 'Memory', 'Data')]
    sources += [ROOT/'bootstrap/release.form', ROOT/'bootstrap/form.sha256',
                ROOT/'config/runtime-policies.json']
    for path in [ROOT/'form', *sources]:
        target = work/path.relative_to(ROOT)
        target.parent.mkdir(exist_ok=True)
        shutil.copy2(path, target)
    raw, bundle = work/'candidate', work/'proof.zip'
    raw.write_bytes(b'\1\0')
    publish(work, ok=True)
    original = bundle.read_bytes()
    identity = bundle.stat()
    extracted = work/'replay'
    with ZipFile(bundle) as z:
        expected = ['manifest.json', 'artifact.bin', *(str(p.relative_to(ROOT)) for p in sources)]
        if sorted(z.namelist()) != sorted(expected) or z.testzip() is not None:
            raise AssertionError('unexpected archive contents')
        manifest = json.loads(z.read('manifest.json'))
        if (manifest['format'] != 'formlang-form-certificate-v2' or manifest['certificate'] != CERT
                or manifest['spec'] != SPEC or 'profile' in manifest or manifest['trusted_axioms'] != []
                or f'--spec {SPEC}' not in manifest['replay']
                or manifest['proof_inputs_revision'] != SNAPSHOT
                or manifest['contract']['architecture'] != 'demoArch'
                or manifest['contract'] != json.loads(z.read('config/runtime-policies.json'))[SPEC]
                or manifest['reference_witness_sha256'] != sha256((ROOT/'scripts/ReleaseWitness.lean').read_bytes()).hexdigest()
                or manifest['sha256'] != sha256(raw.read_bytes()).hexdigest()
                or manifest['checker_sha256'] != sha256((work/'form').read_bytes()).hexdigest()
                or z.read('artifact.bin') != raw.read_bytes()):
            raise AssertionError('wrong certificate identity, coverage or candidate')
        for path in sources:
            if z.read(str(path.relative_to(ROOT))) != path.read_bytes():
                raise AssertionError(f'archived bytes differ: {path.name}')
        z.extractall(extracted)
    shutil.copy2(work/'form', extracted/'form')
    publish(extracted, 'artifact.bin', ok=True)
    if (extracted/'proof.zip').read_bytes() != original:
        raise AssertionError('replayed archive differs')

    def unchanged():
        if not os.path.samestat(identity, bundle.stat()) or original != bundle.read_bytes():
            raise AssertionError('publication despite rejection')

    def refuse(**kw):
        publish(work, **kw)
        unchanged()

    # An otherwise valid request must carry exactly one --spec. Exercise
    # both parsers against an existing destination, not just the usage text.
    for selector in (['--profile', SPEC], ['--spec', SPEC, '--spec', SPEC]):
        for args in (['--publish', raw, bundle, *selector, '--certificate', CERT],
                     ['--check-release', raw, *selector, '--evidence', bundle]):
            result = subprocess.run(['./form', *args], cwd=work, env={'PATH': ''},
                                    capture_output=True, timeout=150)
            if result.returncode != 1 or b'--spec KEY' not in result.stderr:
                raise AssertionError((args, result.returncode, result.stderr))
            unchanged()

    for certificate in (CERT+'x', 'ReleaseDemo.dFullCert', LEAN, 'fullCert', CERT+'\n'):
        refuse(certificate=certificate)
    for spec in ('form-isa/kernel/real', SPEC+'x', SPEC.upper()):
        refuse(spec=spec)
    for data in [b'', b'\1', b'\1\0\0', b'\2\0', *((1 ^ (1 << i)).to_bytes(2, 'little') for i in range(16))]:
        raw.write_bytes(data)
        refuse()
    raw.write_bytes(b'\1\0')
    for path in sources:
        target = work/path.relative_to(ROOT)
        data = target.read_bytes()
        target.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        refuse()
        target.write_bytes(data)
    print('PASS: empty PATH, byte-identical Form certificate replay, all bit flips, policy, proof, pin and fallback refusals')


if __name__ == '__main__':
    check_source_pins()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as temp:
        exercise(Path(temp).resolve())
