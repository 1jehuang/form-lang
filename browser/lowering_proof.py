"""Replay rfPublish and the rfRaster paths on the private RX bytes.

The ordinary whole-component architecture and machine checks remain required.
This extra Form root reflects the *verbatim* procedure against its original
flow, not a regenerated plan. Form checks the proposed linked sites against
machine_proof's encoding, and their spRun endpoint against ArchBody_rfPublish
and the renderer's shared published memory transition.
The source slice, ELF placement and quotation are trusted adapters. Both
the isolated entry and rfRaster's segments use immutable instruction fetch,
no interrupts and permitted accesses, not a loader or physical CPU theorem.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from . import machine_proof as machine, proof_sources

require = machine.require
# Additional proof closure. Machine.form and its imports are already pinned
# in machine.stage. Shared declarations must come from the approved source
# closure itself, not from a second copy of the ABI or memory transition.
SHARED = ('Types', 'FrameTypes', 'RenderModel', 'SurfaceModel', 'PixelMemory', 'PublishSpec')
RAM = ('PixelRam', 'ByteRam')
PROOFS = ('LoadedPrefix', 'LoadedSteps', 'Lowering', *RAM, 'BlCode', 'CallLayout', 'PublishCaller',
          'RasterSites', 'RasterPrepare', 'RasterEpilogue', 'RasterSaved', 'RasterTail',
          'RasterEntry', 'RasterGuard', 'RasterFailure', 'RasterArguments', 'RasterSuccess',
          'Words', 'AccessOps', 'AccessLiteral', 'AccessSize', 'AccessRound', 'AccessByteSpan', 'AccessRest')
PIN = '42d2d66c7243d7aed1a100d634cc415e6daf83b30f51d190eb2254f2ecc3c467'


def _libraries(source):
    kernel = machine.ROOT / 'scripts/kernel'
    return [*(source / f'{name}.form' for name in PROOFS), kernel / 'access/AccessRoom.form']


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


def _pair(work, procs):
    """Quote both frames, including the operand and RX bytes at the cut."""
    starts = [i for i, p in enumerate(procs) if p.name == 'rfRaster']
    require(len(starts) == 1, 'missing or repeated rfRaster')
    pair = procs[starts[0]:starts[0] + 2]
    require([(p.name, len(p.code)) for p in pair] == [('rfRaster', 36), ('rfPublish', 34)],
            'changed rfRaster + rfPublish placement')
    caller = pair[0]
    calls = [i for i, s in enumerate(caller.code) if s.op == 'C' and s.target == 'fk_2_rfPublish']
    require(calls == [28], 'changed rfPublish call ordinal')
    root, claims = machine.quote(work, 'CallPair', pair, prefix='cl_')
    # Form checks that this proposed cut really occurs in the assembled
    # pair. It computes the target by resolving the actual displacement.
    pc, = calls
    before = machine.nested((f'lrNext so_{s.op}' for s in caller.code[:pc]), 'lrNil')
    call = caller.code[pc]
    offset = sum(s.size for s in caller.code[:pc])
    raw = machine.nested((f'ic{x:02x}' for x in caller.data[offset:offset + call.size]), 'nil')
    args = ' '.join(map(machine.digit, call.digits))
    with (work / 'FramesCallPair.form').open('a', encoding='ascii') as out:
        print(f'def clCallArg : LcArgs := lcWord cl_bk0 {args}', file=out)
        print(f'def clCallBytes : NList := {raw}', file=out)
        print('theorem clCallEncoding : Eq NList (seBytes (bmSite so_C clCallArg)) clCallBytes'
              ' := refl NList clCallBytes', file=out)
    with root.open('a', encoding='ascii') as out:
        print(f'def clBefore : LrOps := {before}', file=out)
        print(f'def clDelta : Nat := encU32 {args}', file=out)
    return root, [*claims, 'clCallEncoding']


def check(work, source, pin, procs):
    """Called after machine.stage, with the same private link's procedures."""
    work, source = Path(work), Path(source)
    profile = (source / 'Profile.form').read_bytes()
    require(pin.split()[0].startswith('2:' + sha256(profile).hexdigest() + ':') and
            'Display' in pin.split()[1:], 'unapproved lowering profile')
    modules = re.findall(rb'(?m)^module Display ([0-9a-f]{64})$', profile)
    require(modules == [proof_sources.closure(source, 'Display', SHARED + RAM)],
            'changed Display lowering source closure')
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
    _, paired = _pair(work, procs)
    root = work / 'Publish.form'
    root.write_bytes(b'import Types\nimport FrameTypes\nimport RasterSuccess\nsystem implements LowerProfile\n' + bodies[0])
    # Only the derived replay root gets a fresh closure hash. Its contract is
    # copied byte-for-byte from the reviewed profile, never from the code.
    local = b'architecture 2\nmodule Publish ' + proof_sources.closure(work, 'Publish') + b'\n' + flows[0]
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
                 'blKeep', 'blObservedPixel', 'publishPixel', *paired,
                 'cl_bytes_rfRaster_0', 'cl_bytes_rfPublish_0', 'clSamePublish', 'clLandingOffset',
                 'clLoadedCall', 'clLoadedSites', 'clLoadedReturnSite', 'clLoadedCallIp',
                 'clLoadedReturnIp', 'clLoadedEntryIp', 'blWords', 'blByteStore', 'blPrefix',
                 'blSavedLink', 'blSavedRsp', 'blSavedRbp', 'blSavedExtra', 'blResume', 'blBack',
                 'clEffect', 'clPost', 'clEnter', 'clSteps', 'publishCalled', 'publishCalledPixel',
                 'rsLoaded26', 'rsLoaded27', 'rsLoaded29', 'rsLoaded30', 'rsLoaded31', 'rsLoaded32',
                 'rsPrepare', 'rsSafeLoad', 'reSteps', 'reResume', 'rtJoin', 'rtBytes', 'rtFinish',
                 'rtReturn', 'rtSuffix', 'rasterTail', 'rtEffect', 'rtDeliver', 'rasterDelivered',
                 'rpEntry', 'rpSaved', 'rpFrame', 'rpDoc', 'rpRdi', 'rpRbp', 'rpRsp', 'rpBytes', 'rpEffect',
                 'rgEncoding', 'rgTarget', 'rgLoaded11', 'rgBranch', 'rgZero', 'rgOne', 'rzResume', 'rzSteps',
                 'rzRax', 'rzRsp', 'rzRbp', 'rzExtra', 'rzOutside', 'raLoadedSites', 'raArguments',
                 'rxDoc', 'rxAnchor', 'rxExtent', 'rxMatch', 'rxRsp', 'rxRbp', 'rxOutside', 'rxBytes',
                 'rasterSuccess'):
        require(lines.count(f'checked {name} by term') == 1, f'missing or repeated lowering claim: {name}')
