#!/usr/bin/env python3
"""Exercise native release admission for a fallthrough fragment, not a function."""
import json
import os
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
FORM = ROOT / 'form'
SPEC = 'x86-64-inline/levenshtein-vertical/avx2-v1'
CERT = 'ReleaseInline.inlineLiteral'
ASM = '''.intel_syntax noprefix
.text
vpandn ymm1, ymm6, ymm3
vpandn ymm0, ymm5, ymm3
vpandn ymm0, ymm0, ymm6
'''


def assemble(work, name, source):
    obj = work / (name + '.o')
    raw = work / (name + '.bin')
    subprocess.run(['as', '--64', '-o', obj], input=source.encode(), check=True)
    subprocess.run(['objcopy', '-j', '.text', '-O', 'binary', obj, raw], check=True)
    return raw


def test(work):
    raw = assemble(work, 'inline', ASM)
    data = raw.read_bytes()
    if data != bytes.fromhex('c5cddfcb c5d5dfc3 c5fddfc6'):
        raise AssertionError(f'unexpected inline encoding: {data.hex()}')
    archive = work / 'release.zip'

    def publish(image, certificate):
        return subprocess.run([FORM, '--publish', image, archive, '--spec', SPEC,
                               '--certificate', certificate], cwd=ROOT, env={'PATH': ''},
                              capture_output=True)

    result = publish(raw, CERT)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    approved = archive.read_bytes()
    policy = json.loads((ROOT / 'config/runtime-policies.json').read_bytes())[SPEC]
    digest = sha256(data).hexdigest()
    expected = dict(format='formlang-form-certificate-v2', spec=SPEC,
                    contract=policy, certificate=CERT, sha256=digest,
                    checker_sha256=sha256(FORM.read_bytes()).hexdigest())
    with ZipFile(archive) as bundle:
        manifest = json.loads(bundle.read('manifest.json'))
        for key, value in expected.items():
            if manifest[key] != value:
                raise AssertionError(f'wrong manifest {key}')
        if bundle.read('artifact.bin') != data or f'{digest}  {CERT}' not in policy['proofs']:
            raise AssertionError('artifact differs from assembled or pinned bytes')
        for pin in policy['inputs']:
            checksum, module = pin.split()
            member = f'FormLang/{module}.form'
            if sha256(bundle.read(member)).hexdigest() != checksum:
                raise AssertionError(f'wrong input: {member}')
            bundle.extract(member, work)
        bundle.extract('FormLang/Witness.form', work)
    subprocess.run([FORM, '--check', 'FormLang/Witness.form'], cwd=work,
                   env={'PATH': ''}, stdout=subprocess.DEVNULL, check=True)

    def reject(name, image, cert=CERT):
        if (image.read_bytes() == data) != (cert != CERT):
            raise AssertionError(f'invalid control: {name}')
        result = publish(image, cert)
        if result.returncode != 1 or b'release refused:' not in result.stderr:
            raise AssertionError((name, result.returncode, result.stdout, result.stderr))
        if archive.read_bytes() != approved:
            raise AssertionError(f'{name} clobbered approved release')
    reject('wrong proof', raw, 'ReleaseWitness.demoLiteral')
    for name, source in [('operand', ASM.replace('ymm3', 'ymm4', 1)),
                         ('register', ASM.replace('ymm6', 'ymm2')),
                         ('wrapper', ASM + 'ret\n')]:
        reject(name, assemble(work, name, source))
    # Other valid placements in the legacy benchmark are not this spec.
    for p, m in [(9, 10), (11, 12), (7, 8)]:
        name = f'pair-{p}-{m}'
        source = ASM.replace('ymm1', f'ymm{m}').replace('ymm0', f'ymm{p}')
        reject(name, assemble(work, name, source))
    for name, altered in [('truncated', data[:-1]), ('extra', data + b'\x90'),
                          ('memory', data[:3] + b'\x0b' + data[4:]),
                          ('opcode', data[:2] + b'\xdb' + data[3:])]:
        image = work / (name + '.bin')
        image.write_bytes(altered)
        reject(name, image)
    print('inline AVX2: assembled 12 bytes, replayed witness, rejected 11 controls')


if __name__ == '__main__':
    with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='inline-release-') as tmp:
        test(Path(tmp))
