"""Test-only controls for the production guest. Never cache a mutant or issue a pin."""
from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile


def request_tail(profile, builder):
    """Keep the approved contract and module order when challenging a source pin."""
    if not profile.startswith(b'architecture 2\nmodule Entry ') or profile.count(b'\ncontract ') != 1:
        raise AssertionError('expected one v2 guest contract')
    key, = re.findall(rb'^contract ([0-9a-f]{64})\n\Z', profile, re.M)
    modules = re.findall(r'^module (\w+) ', profile.decode(), re.M)
    if modules[:2] != ['Entry', 'Supervisor'] or len(modules) != 128 or len(set(modules)) != 128:
        raise AssertionError('unexpected kernel inventory')
    tail = ':' + key.decode() + ' ' + ' '.join(modules)
    requested, = re.findall(r'^string modules "(.*)"$', builder, re.M)
    if requested != '2:' + sha256(profile).hexdigest() + tail:
        raise AssertionError('builder and production profile differ')
    return tail


def admit(kernel, form):
    # Share one intact --assembly-set between boot and newc in a joint run.
    # Mutation calls are always fresh and never enter this cache.
    inputs = tuple((p.name, p.read_bytes()) for p in sorted(kernel.glob('*.form')))
    fields = dict(inputs)
    profile = fields['Architecture.form']
    tail = request_tail(profile, fields['Build.form'].decode())
    request = '2:' + sha256(profile).hexdigest() + tail
    binder = (kernel / 'machine/BindLower.form').read_text()
    expected, = re.findall(r'^string blrArchitecture "(.*)"$', binder, re.M)
    if request != expected:
        raise AssertionError('Binder and builder require different guest contracts')
    return _admitted(os.getpid(), form, sha256(form.read_bytes()).digest(), request, inputs)


@lru_cache(maxsize=1)
def _admitted(pid, form, digest, request, inputs):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp)
        for name, data in inputs:
            (root / name).write_bytes(data)
        out = root / 'out'
        out.mkdir()
        result = subprocess.run([form, '--assembly-set', '--architecture', request, 'Entry.form', out],
                                cwd=root, text=True, capture_output=True, timeout=1200)
        names = [name + '.s' for name in request.split()[1:]]
        if result.returncode or sorted(f.name for f in out.iterdir()) != sorted(names):
            raise AssertionError((result.returncode, result.stderr[-1024:]))
        if sha256(form.read_bytes()).digest() != digest:
            raise AssertionError('compiler changed during admission')
        assembly = tuple((name, (out / name).read_bytes()) for name in names)
        if not all(data for _, data in assembly):
            raise AssertionError('empty kernel assembly')
        return frozenset((result.stdout + result.stderr).splitlines()), assembly
