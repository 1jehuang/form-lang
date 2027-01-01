#!/usr/bin/env python3
"""Strict reflected copy build, native payload publication and isolated replay."""
import json
import os
import subprocess
from hashlib import sha256
from pathlib import Path
from shutil import copy2
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from release_replay import replay_bundle

ROOT = Path(__file__).resolve().parents[1]
SPEC = 'rv64/copy-zero/v1'
CERT = 'ReleaseCopy.copyLiteral'
BRIDGE = '''
theorem emittedCopy : copySpec (copyOctets reflectedPayload)
  by term copyReflected reflectedPayload reflected_payload

theorem emittedCopyShortest (b : RBytes) (task : CopyTask b)
    (short : RLe (rLength b) (rLength (copyOctets reflectedPayload))) :
    REq RBytes (copyOctets reflectedPayload) b :=
  copyOnly (copyOctets reflectedPayload) emittedCopy
    (fun (image : RBytes) => RLe (rLength b) (rLength image) -> REq RBytes image b)
    (copyShortest b task) short
'''


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def test(root, work):
    form = work / 'form'
    copy2(root / 'form', form)
    for directory in ('config', 'bootstrap'):
        (work / directory).mkdir()
    for path in ('config/runtime-policies.json', 'bootstrap/form.sha256'):
        copy2(root / path, work / path)
    modules = work / 'FormLang'
    modules.mkdir()
    for module in (root / 'FormLang').glob('*.form'):
        copy2(module, modules)
    policy = json.loads((work / 'config/runtime-policies.json').read_text())[SPEC]

    def run(*args, cwd=work, reject=False):
        p = subprocess.run([form, *args], cwd=cwd, env={'PATH': ''},
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(p.returncode > 0 if reject else p.returncode == 0,
                f'{args}: exit {p.returncode}: {p.stdout[-800:]!r}')
        return p.stdout

    source = 'import ReleaseCopyControls\n' + (modules / 'ReflectedCopy.form').read_text() + BRIDGE
    fixture = modules / 'CopyMatrix.form'
    fixture.write_text(source)
    elf = work / 'copy.elf'
    run('--kind', 'elf', fixture, elf)
    image = elf.read_bytes()
    payload = image[0x5000:]
    require(image.startswith(b'\x7fELF') and payload == bytes.fromhex('93030000 33837200 73000000'),
            'unexpected ELF or RV64 suffix')
    require(source.count('\ndst = src\n') == 1, 'missing copy operation')
    fixture.write_text(source.replace('\ndst = src\n', '\ndst = dst\n'))
    bad = work / 'bad.elf'
    error = run('--kind', 'elf', fixture, bad, reject=True)
    require(b'reflected_copy_image failed type checking' in error, error[-800:])
    require(not bad.exists(), 'published changed source')

    raw = work / 'copy.raw'
    raw.write_bytes(payload)
    archive = work / 'copy.zip'
    flags = ('--spec', SPEC, '--certificate', CERT)
    run('--publish', raw, archive, *flags)
    replay = work / 'replay'
    with ZipFile(archive) as z:
        manifest = json.loads(z.read('manifest.json'))
        for key, value in dict(format='formlang-form-certificate-v2', spec=SPEC,
                               certificate=CERT, contract=policy,
                               sha256=sha256(payload).hexdigest(),
                               checker_sha256=sha256(form.read_bytes()).hexdigest()).items():
            require(manifest[key] == value, f'wrong manifest {key}')
        require(z.read('artifact.bin') == payload, 'wrong archived payload')
        for pin in policy['inputs']:
            digest, module = pin.split()
            name = f'FormLang/{module}.form'
            require(sha256(z.read(name)).hexdigest() == digest, name)
    replay_bundle(form, archive, replay, SPEC, CERT, policy)
    witness = replay / 'FormLang/Witness.form'
    text = witness.read_text()
    witness.write_text(text.replace('rByte rx9 rx3', 'rByte rx9 rx2', 1))
    error = run('--check', 'FormLang/Witness.form', cwd=replay, reject=True)
    require(b'sealedImage failed type checking' in error, error[-800:])
    raw.write_bytes(bytes([payload[0] ^ 1]) + payload[1:])
    sentinel = work / 'existing.zip'
    sentinel.write_bytes(b'keep')
    run('--publish', raw, sentinel, *flags, reject=True)
    require(sentinel.read_bytes() == b'keep', 'overwrote existing output')
    rejected = work / 'bad.zip'
    run('--publish', raw, rejected, *flags, reject=True)
    require(not rejected.exists(), 'published mutated payload')
    print(SPEC, policy['scope'], *policy['assumptions'], sep='\n')


if __name__ == '__main__':
    with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='copy-release-') as tmp:
        test(ROOT, Path(tmp))
