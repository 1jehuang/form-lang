"""Replay locally produced non-toy certificates in the release tests."""
import re
import subprocess
from zipfile import ZipFile


def replay_bundle(form, bundle, dest, spec, certificate, contract):
    # Only the reviewed catalog, not an archive's manifest, selects input paths.
    expected = {'artifact.bin', 'manifest.json', 'bootstrap/form.sha256',
                'config/runtime-policies.json', 'FormLang/Witness.form'}
    for pin in contract['inputs']:
        _, module = pin.split()
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,79}', module):
            raise AssertionError(f'invalid module name: {module}')
        expected.add(f'FormLang/{module}.form')
    dest.mkdir()
    with ZipFile(bundle) as archive:
        if sorted(archive.namelist()) != sorted(expected):
            raise AssertionError(f'{certificate}: missing, duplicate or unexpected archive members')
        archive.extractall(dest)

    # Checking the witness alone need not read the separate artifact.bin.
    for args in (['--check', 'FormLang/Witness.form'],
                 ['--publish', 'artifact.bin', 'replay.zip', '--spec', spec,
                  '--certificate', certificate]):
        result = subprocess.run([form.resolve(), *args], cwd=dest, env={}, timeout=240,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or b'checked sealedArchitecture by term' not in result.stdout.splitlines():
            raise AssertionError(f'{certificate} {args[0]}: {result.stdout[-1000:]!r}')
    if (dest / 'replay.zip').read_bytes() != bundle.read_bytes():
        raise AssertionError(f'{certificate}: isolated republication differs')
    print(f'PASS: {certificate} witness and byte-identical ZIP replay')
