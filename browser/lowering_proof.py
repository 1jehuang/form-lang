"""Replay rfPublish from its pinned v2 source through the private RX bytes.

The ordinary whole-component architecture and machine checks remain required.
This extra Form root reflects the *verbatim* procedure against its original
flow, not a regenerated plan. Form checks the proposed linked sites against
machine_proof's encoding, and their spRun endpoint against ArchBody_rfPublish
and the renderer's shared published memory transition.
The source slice, ELF placement and quotation are trusted adapters. The theorem
is for an isolated call with immutable instruction fetch, no interrupts and
permitted accesses, not a loader or physical CPU theorem.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from . import machine_proof as machine

require = machine.require
# Additional proof closure. Machine.form and its imports are already pinned
# in machine.stage. Shared declarations must come from the approved source
# closure itself, not from a second copy of the ABI or memory transition.
SHARED = ('Types', 'FrameTypes', 'RenderModel', 'SurfaceModel', 'PixelMemory', 'PublishSpec')
EXTRA = ('AccessOps', 'AccessLiteral', 'AccessSize', 'AccessRound', 'AccessByteSpan', 'AccessRest')
PIN = 'be666a35e0e861d153eb2440c2a36c8beab5dfad23262b9cdfe12b9d727d7620'


def _libraries(source):
    kernel = machine.ROOT / 'scripts/kernel'
    return [source / 'Lowering.form', source / 'PixelRam.form', kernel / 'Words.form',
            *(kernel / 'access' / f'{name}.form' for name in EXTRA)]


def _closure(directory, root, required=()):
    """Same ordered import request batches as Form's architecture loader."""
    loaded, digest = {}, sha256()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name in loaded:
            for dep in loaded[name]:
                visit(dep)
        else:
            data = (directory / f'{name}.form').read_bytes()
            digest.update(name.encode('ascii') + b'\0' + data + b'\0')
            loaded[name] = re.findall(r'(?m)^import (\w+)$', data.decode())

    while True:
        count, seen = len(loaded), set()
        visit(root)
        if len(loaded) == count:
            require(set(required) <= loaded.keys(), 'missing shared publication model')
            return digest.hexdigest().encode('ascii')


def _layout(work, proc):
    """Candidate normal form only. blLayout checks seResolve for every base."""
    require(len(proc.code) == 34, 'unexpected rfPublish instruction count')
    machine.quote(work, 'RF', [proc])
    frame = machine.digit(int.from_bytes(proc.code[2].digits, 'little'))
    with (work / 'PublishLayout.form').open('w', encoding='ascii') as out:
        print('import JobRF\ndef blImage : SeImage := bmImage pp0_0 dd0_0', file=out)
        offset = 0
        for j, site in enumerate(proc.code):
            end = offset + site.size
            raw = machine.nested((f'ic{b:02x}' for b in proc.data[offset:end]), 'nil')
            offset = end
            # Slot operands are magnitudes. The two argument homes have no
            # explicit displacement in the assembly witness.
            value = {'U': 8, 'X': 16}.get(site.op, abs(int.from_bytes(site.digits, 'little', signed=True)))
            arg = machine.digit(value)
            print(f'def blS{j} : SeSite := seOrd so_{site.op} (seValue {arg}) {frame} ({raw})', file=out)
            print(f'def blT{j} : SxSite := sxOrd so_{site.op} {arg} {frame} ({raw})', file=out)
        sites = machine.nested((f'siPush blT{j}' for j in range(len(proc.code))), 'siEnd')
        print(f'def blLinked : SiImage := {sites}', file=out)


def check(work, source, pin, procs):
    """Called after machine.stage, with the same private link's procedures."""
    work, source = Path(work), Path(source)
    profile = (source / 'Profile.form').read_bytes()
    require(pin.split()[0].startswith('2:' + sha256(profile).hexdigest() + ':') and
            'Display' in pin.split()[1:], 'unapproved lowering profile')
    modules = re.findall(rb'(?m)^module Display ([0-9a-f]{64})$', profile)
    require(modules == [_closure(source, 'Display', SHARED)], 'changed Display lowering source closure')
    bodies = re.findall(rb'(?ms)^proc rfPublish [^\n]+\n.*?^end\n', (source / 'Display.form').read_bytes())
    flows = re.findall(rb'(?m)^proc rfPublish [^\n]+\nflow rfPublish : [^\n]+\n', profile)
    candidates = [p for p in procs if p.name == 'rfPublish']
    require(len(bodies) == len(flows) == len(candidates) == 1, 'missing or repeated rfPublish')

    digest = sha256()
    for path in _libraries(source):
        data = path.read_bytes()
        digest.update(path.name.encode('ascii') + b'\0' + data + b'\0')
        (work / path.name).write_bytes(data)
    require(digest.hexdigest() == PIN, 'lowering proof closure differs from review')
    for name in SHARED:
        (work / f'{name}.form').write_bytes((source / f'{name}.form').read_bytes())
    _layout(work, candidates[0])
    root = work / 'Publish.form'
    root.write_bytes(b'import Types\nimport FrameTypes\nimport Lowering\nsystem implements LowerProfile\n' + bodies[0])
    # Only the derived replay root gets a fresh closure hash. Its contract is
    # copied byte-for-byte from the reviewed profile, never from the code.
    local = b'architecture 2\nmodule Publish ' + _closure(work, 'Publish') + b'\n' + flows[0]
    (work / 'LowerProfile.form').write_bytes(local)
    key = '2:' + sha256(local).hexdigest() + ' Publish'
    result = subprocess.run([machine.FORM, '--check', '--architecture', key, root.name], cwd=work,
                            env={}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
    require(result.returncode == 0 and 'axioms:' not in result.stdout,
            'Form rejected rfPublish lowering:\n' + result.stdout[-700:])
    lines = result.stdout.splitlines()
    for name in ('ArchBody_rfPublish', 'ArchFlow_rfPublish', 'bytes_rfPublish_0', 'verifiedRF',
                 'pxColor', 'pxBGR0', 'pxPalette', 'pxPointFrame', 'pxWideFrame',
                 'blLayout', 'blRun', 'blLinkedRun', 'publishLowered', 'blEffect', 'publishEffect',
                 'blKeep', 'blObservedPixel', 'publishPixel'):
        require(lines.count(f'checked {name} by term') == 1, f'missing or repeated lowering claim: {name}')
