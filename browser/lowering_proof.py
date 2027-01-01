"""Replay loaded rfRaster paths, idle overlay, publication, pixel, fill and paint.

Whole-component architecture and machine checks remain required. Each
semantic job reflects verbatim procedures with their approved flows. The
source slice, ELF placement and quotation are trusted adapters. Runs use
immutable instruction fetch, permitted accesses and no interrupts. They
are not loader or CPU theorems. The full fill job starts at the prologue,
executes both clipping axes as needed and reaches the actual outer RET.
The linked fill job starts one step earlier at the CALL in brPaint.
Paint executes the real canvas CALL up to the first comparison or the
white return and full Fill execution, including viewport readback and
original caller homes on return. Its post-fill dispatch either
returns after skipping the list or reaches the first visible draw. The
linked draw proof continues through its CALL to RET or the brLink site.
Independent loaded jobs execute exact brEq and brCompare, and the
complete brCanvas traversal with both physical comparison calls.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from . import interval_proof, machine_proof as machine, proof_slice, proof_sources

require = machine.require
# Additional proof closure. Machine.form and its imports are already pinned
# in machine.stage. Shared declarations must come from the approved source
# closure itself, not from a second copy of the ABI or memory transition.
SHARED = ('Types', 'FrameTypes', 'RenderModel', 'SurfaceModel', 'PixelMemory', 'PublishSpec')
RAM = ('PixelRam', 'ByteRam')
PROOFS = ('LoadedPrefix', 'LoadedSteps', 'Lowering', *RAM, 'BlCode', 'CallLayout', 'PublishCaller', 'PublishCalled',
          'RasterSites', 'RasterPrepare', 'RasterEpilogue', 'RasterSaved', 'RasterReturn', 'RasterTail',
          'RasterEntry', 'RasterGuard', 'RasterFailure', 'RasterArguments', 'RasterSuccess',
          'FillSites', 'FillPlacement', 'FillStep', 'FillSource', 'FillRun', 'FillChannels',
          'FillLoaded', 'FillLine', 'FillNext', 'FillGrid', 'FillReflect', 'FillObserve',
          'FillHomes', 'FillSequence', 'FillRectangle', 'FillExit', 'FillResult', 'FillReturn',
          'FillGeometry', 'FillScaleSites', 'FillScale', 'FillContinue', 'FillSurface', 'FillResume', 'FillNull',
          'FillStandalone', 'PairStack', 'PairSuffix', 'PairCode', 'PairJoin', 'PairMemory', 'PairReady',
          'PairResult', 'PairNull', 'PairPaint', 'PairAgreement', 'PairBoth',
          'ClipSites', 'ClipPlacement', 'ClipEntry', 'ClipLimit', 'ClipSubtract', 'ClipBounds', 'ClipTop',
          'ClipGuard', 'ClipSource', 'ClipRange', 'ClipReflect', 'ClipMemory', 'ClipArgs', 'ClipSpills',
          'ClipAmounts', 'ClipView', 'ClipRun', 'ClipWidth', 'ClipHeight', 'ClipFinish', 'ClipStack',
          'ClipDone', 'ClipBridge', 'ClipOutput', 'ClipUse', 'ClipRoute', 'ClipPositive', 'ClipFull',
          'PointerLanding', 'PointerImage', 'PairWindow', 'PairBounds', 'IntervalSizes', 'IntervalWidth',
          'IntervalProof', 'LiftWidth', 'TagWidth', 'LiftSites', 'LiftBranches', 'LiftPlacement', 'LiftPack',
          'SpanEnd', 'LiftLanding', 'LiftSpan', 'LiftRegs', 'LiftHook', 'LiftKit', 'LiftPush', 'LiftResident', 'LiftTrace', 'LiftCall',
          'LiftPaint', 'LiftUse', 'LiftPositive', 'LiftFull', 'LiftResult', 'LiftEffect', 'LiftOriginal', 'LiftAgreement',
          'CanvasColor', 'TagBranches', 'LiftMiddle', 'LiftWindow', 'LiftPrefix', 'LiftDistance', 'LiftCaller',
          'LiftContext', 'LiftLinked', 'LiftPort', 'LiftWhite', 'LiftReady', 'LiftFields', 'LiftWords',
          'LiftSafe', 'LiftStart', 'LiftBegin', 'LiftFrom',
          'FillProduct', 'LiftFrame', 'ClearGeo', 'ClearGrid', 'ClearSource', 'ClearReflect', 'ClearInvoke',
          'ClearHead', 'ClearShape', 'ClearSize', 'ClearCases', 'ClearFinal', 'ClearPainted', 'ClearDegenerate',
          'ClearResult', 'ClearFrom', 'ClearCaller', 'ClearPort', 'ClearBegin', 'ClearWhite', 'ClearStack',
          'ClearKeep', 'ClearHomes', 'ClearView', 'ClearOriginal', 'ClearReturn',
          'NameBits', 'TagShift', 'TagLanding', 'TagPlacement', 'TagSpan', 'TagWindow',
          'TagResident', 'TagFrame', 'TagPort', 'TagExit', 'TagHead', 'TagArgs',
          'TagPush', 'TagKeep', 'TagCall', 'TagRestore', 'TagBody', 'TagDecide',
          'TagNext', 'TagColor', 'TagLeave', 'TagRet', 'TagWalk', 'TagLimit',
          'TagBound', 'TagReflect', 'TagSource', 'TagStride', 'TagSemantic', 'TagValue',
          'TagMeaning', 'TagApply', 'TagCompare', 'TagKeys', 'TagVisit', 'TagFinish',
          'TagLoop', 'TagInitial', 'TagRun', 'TagMatch', 'TagLoaded', 'TagLiteral',
          'PaintSites', 'PaintPlacement', 'PaintSetup', 'PaintArgs', 'PaintHomes', 'PaintStart', 'PaintReady',
          'PaintReflect', 'PaintInvoke', 'PaintAgreement', 'PaintWalk', 'PaintSeek', 'PaintCount', 'PaintExit',
          'PaintCull', 'PaintNext', 'PaintFrame', 'PaintStop', 'PaintAdvance', 'PaintVisit', 'PaintLoop',
          'PaintVisible', 'PaintFirst', 'PaintDispatch',
          'PaintTable', 'PaintWindow', 'PaintMatch', 'LoadedContext',
          'CanvasTable', 'CanvasSites', 'CanvasPlacement', 'CanvasWord', 'CanvasStart', 'CanvasWhite',
          'CanvasTag', 'CanvasReflect', 'CanvasLoaded', 'CanvasPrefix', 'CanvasReturnIp', 'CanvasLanding',
          'CanvasCaller', 'CanvasHomes', 'CanvasBridge', 'CanvasRun', 'CanvasReach', 'CanvasPaths', 'CanvasActive',
          'CanvasSpan', 'CanvasView', 'CanvasWidth', 'CanvasResident', 'CanvasCalled',
          'PaintShift', 'PaintClock', 'PaintCases', 'PaintHandlers', 'PaintRecord',
          'DrawTable', 'DrawSites', 'DrawEntry', 'DrawEmpty', 'DrawLink', 'DrawPlacement', 'DrawReflect',
          'DrawLoaded', 'DrawCaller', 'DrawLanding', 'DrawWindow', 'DrawMemory', 'DrawBody', 'DrawFirst',
          'DrawResident',
          'NameSites', 'NamePlacement', 'NameLanding', 'NameScan', 'NameFrame', 'NameEntry', 'NameExit',
          'NameKeep', 'NameRead', 'NameStep', 'NameAgain', 'NameLoop', 'NameRun', 'NameBound', 'NameReflect',
          'NameCaller', 'NameInvoke', 'NameRestore', 'NameReturn', 'NamePair', 'NameMatch', 'NameLoaded',
          'OverlayImage', 'OverlayCall', 'OverlaySites', 'OverlayPlacement', 'OverlayEntry', 'OverlayFind',
          'OverlayFrame', 'StackWords', 'OverlayRun', 'OverlaySource', 'OverlayResult',
          'OverlayTailSites', 'OverlayTail', 'OverlayMemory', 'OverlayContinue', 'OverlayPublish',
          'PointerSites', 'PointerArguments', 'PointerCall', 'PointerEntry', 'PointerWidth', 'PointerPlacement',
          'PointerScroll', 'PointerHeight', 'PointerIndex', 'PointerAddress', 'PointerReturn', 'PointerSource',
          'PointerState', 'PointerFrame', 'PointerKeep', 'PointerResume', 'PointerProduct', 'PointerVertical',
          'PointerGuards', 'PointerChoice', 'PointerLoaded', 'PointerResult',
          'Words', 'AccessOps', 'AccessLiteral', 'AccessSize', 'AccessRound', 'AccessByteSpan', 'AccessRest')
PIN = '41c4107c0e4916b1c636f4a915184fe9afe5dfc621ce2da962177b518d3d564f'


# This is the transitive rfOverlay inventory in approved declaration order.
# Copy even inactive callees and all their cuts, not stubbed call handlers.
OVERLAY = {
    'Core': [('brUtf', ('more', 'read', 'bad'))],
    'Html': [('htmlEncode', ('middle', 'tail', 'one'))],
    'Raster': [('brGlyph', ('next',)), ('brPixel', ()), ('brBlend', ()),
               ('brGlyphRow', ('loop', 'visible', 'skip')), ('brBlit', ('row',)),
               ('brCellStep', ()), ('brAdjusted', ()), ('brText', ('loop',)), ('brMeasure', ())],
    'Selection': [('slInk', ('no',)), ('slText', ('no',)), ('slEdge', ('scan',)),
                  ('slTint', ('measure', 'limit', 'start', 'line', 'pixel', 'done')),
                  ('slGap', ('line', 'none')),
                  ('slRange', ('start', 'loop', 'checkRun', 'check', 'scalar')),
                  ('brHighlight', ()), ('brMatch', ())],
    'Overflow': [('ovCrop', ())],
    'Display': [('rfOverlay', ('find',))],
}

# In approved profile order, including the inactive, transitively called cuts.
PAINT = {
    'Core': [('brFold', ()), ('brCompare', ('next', 'same', 'no')), ('brEq', ()),
             ('brUtf', ('more', 'read', 'bad'))],
    'Raster': [('brGlyph', ('next',)), ('brPixel', ()),
               ('brFill', ('clipY', 'paint', 'line', 'fill', 'done')), ('brBlend', ()),
               ('brGlyphRow', ('loop', 'visible', 'skip')), ('brBlit', ('row',)),
               ('brCellStep', ()), ('brAdjusted', ()), ('brText', ('loop',)), ('brMeasure', ()),
               ('brImageRow', ('loop',)), ('brImage', ('loop', 'done'))],
    'Paint': [('brCanvas', ('loop', 'test')), ('brInset', ('next',)), ('bpEdge', ()),
              ('brBand', ('middle',)),
              ('brBox', ('rounded', 'bound', 'horizontal', 'vertical', 'clip', 'loop', 'done')),
              ('brDecorate', ('strike',)), ('brRing', ()),
              ('bpChoice', ('tick', 'dot', 'inset', 'small', 'done')),
              ('brPaintRun', ('text', 'outline', 'control', 'active', 'done')),
              ('brPaint', ('loop', 'skip'))],
    'Actions': [('brWatching', ()), ('brLink', ())],
    'Overflow': [('ovWidth', ()), ('ovCrop', ()), ('ovText', ('scan', 'paint'))],
}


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


def _stage(work, source, pin):
    """Bind all jobs to one approved source tree and one proof library."""
    profile = (source / 'Profile.form').read_bytes()
    fields = pin.split()
    sources = dict.fromkeys((*OVERLAY, *PAINT))
    require(fields and fields[0].startswith('2:' + sha256(profile).hexdigest() + ':') and
            sources.keys() <= set(fields[1:]), 'unapproved lowering profile')
    common = ('Types', 'RenderModel')
    models = {'Display': SHARED + RAM, 'Raster': (*common, 'SurfaceModel', 'PixelMemory', 'FillModel'),
              'Paint': (*common, 'CanvasModel', 'PaintModel'), 'Actions': (*common, 'CssTypes')}
    for module in sources:
        needed = models.get(module, common)
        seals = re.findall(rb'(?m)^module ' + module.encode() + rb' ([0-9a-f]{64})$', profile)
        require(seals == [proof_sources.closure(source, module, needed)],
                f'changed {module} lowering source closure')

    digest = sha256()
    for path in _libraries(source):
        data = path.read_bytes()
        digest.update(path.name.encode('ascii') + b'\0' + data + b'\0')
        (work / path.name).write_bytes(data)
    require(digest.hexdigest() == PIN, 'lowering proof closure differs from review')
    for name in (*SHARED, 'CssTypes'):
        (work / f'{name}.form').write_bytes((source / f'{name}.form').read_bytes())
    return profile


def _slice(source, profile, module, procedures):
    """Copy complete bodies and the exact approved rows, never infer a replacement flow."""
    system = (source / f'{module}.form').read_bytes()
    bodies, contracts, claims = [], [], []
    for name, cuts in procedures:
        token = name.encode('ascii')
        body = re.findall(rb'(?ms)^proc ' + token + rb' [^\n]+\n.*?^end\n', system)
        rows = re.findall(rb'(?m)^(?:proc|flow|cut) ' + token + rb' [^\n]+\n', profile)
        # The two address operands occur in use order, not string declaration order.
        operands = b' bpHtml bpBody' if name == 'brCanvas' else b''
        expected = [b'proc ' + token + b' ', b'flow ' + token + operands + b' : ']
        expected.extend(b'cut ' + token + b' ' + cut.encode('ascii') + b' ' for cut in cuts)
        require(len(body) == 1 and len(rows) == len(expected) and
                all(row.startswith(prefix) for row, prefix in zip(rows, expected)),
                f'missing, repeated or reordered {name} source obligations')
        bodies.extend(body)
        contracts.extend(rows)
        for label in (name, *(f'{name}_{cut}' for cut in cuts)):
            claims.extend((f'ArchBody_{label}', f'ArchFlow_{label}'))
    return b''.join(bodies), b''.join(contracts), claims


def _replay(work, job, entry, source_slice, claims):
    # Host 63 bounds the serialized proof, not just the source bytes. Keep
    # each entire semantic run in one job. All are required before publish.
    bodies, contracts, source_claims = source_slice
    root = work / f'{job}.form'
    profile = f'{job}Profile'
    root.write_bytes(f'import Types\nimport FrameTypes\nimport {entry}\nsystem implements {profile}\n'.encode('ascii')
                     + bodies)
    local = (f'architecture 2\nmodule {job} '.encode('ascii') + proof_sources.closure(work, job) + b'\n'
             + contracts)
    (work / f'{profile}.form').write_bytes(local)
    key = '2:' + sha256(local).hexdigest() + ' ' + job
    result = subprocess.run([machine.FORM, '--check', '--architecture', key, root.name], cwd=work,
                            env={}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
    require(result.returncode == 0 and 'axioms:' not in result.stdout,
            f'Form rejected {job} lowering:\n' + result.stdout[-700:])
    lines = result.stdout.splitlines()
    for name in (*source_claims, *claims):
        require(lines.count(f'checked {name} by term') == 1, f'missing or repeated lowering claim: {name}')


def _publication(work, source, profile, procs):
    candidates = [p for p in procs if p.name == 'rfPublish']
    require(len(candidates) == 1, 'missing or repeated rfPublish')
    _layout(work, candidates[0])
    _, paired = _pair(work, procs)
    rows = _slice(source, profile, 'Display', [('rfPublish', ())])
    claims = ('bytes_rfPublish_0', 'verifiedRF',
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
              'rasterSuccess')
    _replay(work, 'Publish', 'RasterSuccess', rows, claims)


def _fill_image(work, procs):
    candidates = [p for p in procs if p.name == 'brFill']
    require(len(candidates) == 1, 'missing or repeated brFill')
    require(len(candidates[0].code) == 113, 'unexpected brFill instruction count')
    return machine.quote(work, 'Fill', candidates, prefix='fl_')


def _raster_rows(source, profile):
    return _slice(source, profile, 'Raster', [('brPixel', ()),
                                              ('brFill', ('clipY', 'paint', 'line', 'fill', 'done'))])


def _rectangle(work, source, profile, image):
    rows = _raster_rows(source, profile)
    claims = (*image, 'fl_bytes_brFill_0', 'flReads', 'flBack', 'flDest', 'flLoadedCode',
              'fsStep', 'fsLt', 'fsLe', 'frSource', 'fmRun', 'fcPixel', 'fcOutside', 'fillLoadedRow',
              'fiLoadedCode', 'fiStep', 'fiReady', 'fnDest', 'fnLoadedCode', 'fnLt', 'fnLe',
              'fySource', 'fyPixel', 'fyOutside', 'ftHome', 'ftAfterPixels', 'ftAfterJump',
              'ftPixels', 'ftLine', 'ftRun', 'feLoadedCode', 'feExit', 'feReject', 'fzResult',
              'fzRead', 'fzLink', 'fzFinish', 'fzRun', 'fillLoadedRectangle',
              'fhAt', 'fhFit', 'fhByte', 'fhOutside', 'fkDest', 'fkLoadedCode', 'fuStep', 'fuState',
              'fwDone', 'fwPaint', 'fwZero', 'fvSpace', 'fvSafe', 'fvRestore', 'fvEffect', 'fvFrame',
              'fvPixels', 'fvRun', 'fillLoadedPaint', 'fqRun', 'fillLoadedNull',
              'flAtZero', 'flLoadedLoop', 'fiLoadedStep', 'fnLoadedLt', 'fnLoadedLe')
    _replay(work, 'Rectangle', 'FillStandalone', rows, claims)


def _pointer_image(work, procs):
    starts = [i for i, p in enumerate(procs) if p.name == 'brPixel']
    require(len(starts) == 1, 'missing or repeated brPixel')
    pair = procs[starts[0]:starts[0] + 2]
    require([(p.name, len(p.code)) for p in pair] == [('brPixel', 58), ('brFill', 113)],
            'changed brPixel + brFill placement')
    calls = [i for i, s in enumerate(pair[1].code) if s.op == 'C' and s.target == 'fk_3_brPixel']
    require(calls == [67], 'changed brPixel call ordinal')
    return machine.quote(work, 'PixelFill', pair, prefix='pf_')


def _pointer(work, source, profile, image):
    claims = (*image, 'pf_bytes_brPixel_0', 'pf_bytes_brFill_0', 'bpReads', 'bpLoad', 'bgTarget', 'bgLayout',
              'bgLoaded', 'paLoaded', 'paRun', 'paDoc', 'paX', 'paY', 'pcCut', 'pcTarget', 'pcLoadedCall',
              'pcLoadedReturnIp', 'pcLoadedEnter', 'peRun', 'pwInside', 'pwOutside', 'psInside', 'psOutside',
              'phSub', 'phInside', 'phOutside', 'piRun', 'piRead', 'pjRun', 'prHit', 'prMiss', 'prHitFault',
              'prMissFault', 'puBody', 'puWide', 'puAbove', 'puBelow', 'puHit', 'puExact', 'puInside', 'puHitNat',
              'pdLayout', 'pdLive', 'pdDoc', 'pdX', 'pdY', 'pdKeep', 'pdLoad', 'pqSaved', 'pqFinish', 'pqHit',
              'pqMiss', 'pkAddress', 'pkProduct', 'plHeight', 'plScroll', 'plWidth', 'plCalled', 'pvWide',
              'pvAbove', 'pvBelow', 'pvHit', 'pvTotal', 'pnStart', 'pnRam', 'pnRun', 'pnLoaded', 'pixelLoaded',
              'pixelLoadedAddress')
    _replay(work, 'Pointer', 'PointerResult', _raster_rows(source, profile), claims)


def _called_fill(work, source, profile):
    # Reuse both exact quotations already checked by the required standalone
    # jobs. Only the original paired image drives the single machine run.
    rows = _raster_rows(source, profile)
    claims = ('BmVerified', 'bmVerify', 'BmRuns', 'bmRuns', 'BmReads', 'bmReads',
              'verifiedFill', 'verifiedPixelFill', 'fl_bytes_brFill_0', 'pf_bytes_brPixel_0', 'pf_bytes_brFill_0',
              'bpReads', 'bpLoad', 'pmFields', 'pmSame', 'pmSkip', 'pmBeyond', 'pmLookup', 'pmLinked', 'pmLoaded',
              'fkPack', 'fiPack', 'flPack', 'fnPack', 'fePack', 'pmPack', 'pmReturnFit', 'pmJoin',
              'pmHome', 'pmRbp', 'pmIp', 'pmRead', 'pmLayout', 'pmSafe', 'pmOuter', 'pmReturned',
              'pvWide', 'pvAbove', 'pvBelow', 'pixelLoadedAddress', 'pnLoaded', 'puBody', 'fwPaint', 'fwZero',
              'fvRun', 'fqRun', 'pmMiss', 'pmReject', 'pmOutside', 'fillCalledNull', 'pmLine', 'pmSaved', 'pmStart',
              'pmSource', 'pmDeliver', 'pmDuration', 'fillCalledPaint')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        target = Path(tmp)
        proof_slice.stage(work, 'PairBoth', target)
        _replay(target, 'CalledFill', 'PairBoth', rows, claims)


def _entry_fill(work, source, profile):
    # Placement through RET uses just the original 171-site linked quotation.
    # PairBoth checks agreement to the standalone quotation independently.
    claims = ('verifiedPixelFill', 'pf_bytes_brPixel_0', 'pf_bytes_brFill_0', 'bpReads', 'bpLoad',
              'ckTo24', 'ckTo50', 'ckTo60', 'ckTo110', 'ckSkip', 'ckLayout', 'ckPlaced', 'ckLoaded',
              'ceRun', 'ceWidthRun', 'cuValue', 'cuSubtract', 'cuRun', 'cuWidth', 'cuHeight',
              'cbPositive', 'cbZero', 'cbRun', 'ctJbe', 'ctRun', 'ctKeep', 'ctRaise', 'cgJae', 'cgRun',
              'cvPush', 'cvStore', 'cvField', 'cvSpills', 'cvWidth', 'cvHeight', 'cvBounds', 'cvStay', 'cvRaise',
              'csEntry', 'csClipY', 'csSource', 'crCols', 'crTop', 'crRows', 'puHitNat', 'fwPaint',
              'cyZero', 'cyShort', 'cyPainted', 'cxJoin', 'cxLow', 'cxWindow', 'cxHigh', 'cxTop', 'cxBranch',
              'cjStack', 'cjLink', 'cxEmpty', 'cjDone', 'cjResident', 'cjSame', 'cjPointer', 'cjOuter', 'cjInputs',
              'pmLoaded', 'pixelLoadedAddress', 'pmDuration', 'fillCalledPaint', 'cjBack', 'cjEffect', 'cjPaint',
              'cjUse', 'cjCut', 'cjRoute', 'cjPositive', 'fillLoadedEntry')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        target = Path(tmp)
        proof_slice.stage(work, 'ClipFull', target)
        _replay(target, 'EntryFill', 'ClipFull', _raster_rows(source, profile), claims)


def _canvas_strings(source):
    paint = (source / 'Paint.form').read_bytes()
    strings = re.findall(rb'(?m)^string (?:bpBody|bpHtml) [^\n]+\n', paint)
    require(strings == [b'string bpBody "body"\n', b'string bpHtml "html"\n'], 'changed canvas strings')
    return strings


def _tag_literals(work, source):
    # native.globals_at checks these exact bytes, NUL and symbol addresses
    # in .rodata. The Form proof uses the addresses computed by both LEAs.
    lines = ['import Digits']
    for line in _canvas_strings(source):
        _, label, quoted = line.decode('ascii').split()
        data = quoted[1:-1].encode('ascii') + b'\0'
        octets = machine.nested((f'ic{x:02x}' for x in data), 'nil')
        lines.append(f'def wx{label[2:]} : NList := {octets}')
    (work / 'JobTagKeys.form').write_text('\n'.join(lines) + '\n', 'ascii')


def _paint_rows(source, profile):
    """Use the original strings and the entire approved brPaint call graph."""
    return _caller_rows(source, profile, PAINT)


def _caller_rows(source, profile, graph):
    strings = _canvas_strings(source)
    parts = [_slice(source, profile, module, procedures) for module, procedures in graph.items()]
    return (b''.join(strings) + b''.join(body for body, _, _ in parts), b''.join(flow for _, flow, _ in parts),
            [claim for _, _, claims in parts for claim in claims])


def _paint_image(work, procs):
    candidates = [p for p in procs if p.name == 'brPaint']
    require(len(candidates) == 1, 'missing or repeated brPaint')
    proc, = candidates
    require((len(proc.code), len(proc.data)) == (82, 319), 'changed brPaint placement')
    calls = [(j, s.target) for j, s in enumerate(proc.code) if s.op == 'C']
    require(calls == [(24, 'fk_1_brCanvas'), (32, 'fk_6_brFill'), (57, 'fk_2_brPaintRun')],
            'changed brPaint call inventory')
    return machine.quote(work, 'Paint', candidates, prefix='pt_')


# Each replay proves a complete history between its stated endpoints.
# Neither treats an external CALL instruction as a no-op or an oracle.
PAINT_SITES = ('pt_bytes_brPaint_0', 'ptReads', 'ptLoad', 'ptLayout', 'ptResolved', 'ptSigned', 'ptBack',
               'ptTo33', 'ptTo58', 'ptTo69', 'ptTo79', 'ptPlaced', 'ptResident')
PAINT_ARGS = ('tqPrefix', 'tqInvoke', 'tqInputs', 'tqResume', 'tzEntry', 'tzField', 'tzDraw', 'tzCount',
              'tzWidth', 'tzHeight', 'tzScroll', 'tzCanvas', 'tzFill', 'tuLayout', 'tuPush', 'tuStore',
              'tuField', 'tuKeep', 'tuReads', 'tuExec', 'tuCanvas', 'tuMove', 'tuSpill', 'tuFill', 'tuReady',
              'tuLoaded', 'tgLoop', 'tgArgs', 'tgFill', 'tgEntry', 'paintLoadedArguments')
PAINT_LOOP = ('paintBody', 'paintClear', 'paintFail', 'paintEmpty', 'pwTests', 'pwStep', 'pwWalk',
              'tsHere', 'tsLater', 'pyCount', 'pyCountZero', 'pyCountPos', 'pyError', 'pyCheck', 'pyArms',
              'pyRax', 'pyRbp', 'pyRsp', 'pyExit', 'tvFirstPass', 'tvFirstSkip', 'tvSecondPass', 'tvSecondSkip',
              'tvArgs', 'tvRemaining', 'tvNextRbp', 'tvNextRsp', 'tvNextCount', 'tvNextCursor', 'tvNext',
              'tmLive', 'tmRead', 'tmLink', 'tmValue', 'tmReturned', 'tmZero', 'tnAdvance', 'tnNext', 'tnHold',
              'tnDuration', 'tnReturnCost', 'tlCallCost', 'tnLater', 'tnVisit', 'tnLoop', 'paintLoadedCulled',
              'tlArgs', 'tlSecond', 'tlHere', 'tlSource',
              'tlSeek', 'paintLoadedVisible', 'tdTest', 'tdSplit', 'paintLoadedDispatch')


def _projected(work, job, entry, rows, claims):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        target = Path(tmp)
        proof_slice.stage(work, entry, target)
        _replay(target, job, entry, rows, claims)


def _paint(work, source, profile, procs):
    _, image = _paint_image(work, procs)
    rows = _paint_rows(source, profile)
    for job, entry, claims in (('PaintCalls', 'PaintAgreement', PAINT_ARGS),
                               ('PaintDraws', 'PaintDispatch', PAINT_LOOP)):
        _projected(work, job, entry, rows, (*image, *PAINT_SITES, *claims))


# Always select an interval of the linked RX stream. Filtering the
# procedures by membership would silently remove intervening bytes.
def _interval(procs, names):
    starts = [i for i, proc in enumerate(procs) if proc.name == names[0]]
    require(len(starts) == 1, f'missing or repeated {names[0]}')
    group = procs[starts[0]:starts[0] + len(names)]
    require([p.name for p in group] == names and sum(p.name in names for p in procs) == len(names),
            f'changed contiguous {names[0]} to {names[-1]} interval')
    return group


def _canvas_images(work, procs):
    span = _interval(procs, [name for name, _ in PAINT['Paint']])
    canvas = span[0]
    require((len(canvas.code), len(canvas.data)) == (61, 244), 'changed brCanvas placement')
    require([(j, s.target) for j, s in enumerate(canvas.code) if s.op == 'C'] ==
            [(21, 'fk_2_brEq'), (31, 'fk_2_brEq')], 'changed brCanvas call inventory')
    require((sum(len(p.code) for p in span), sum(len(p.data) for p in span)) == (1094, 4539),
            'changed canvas span')
    return (machine.quote(work, 'Canvas', [canvas], prefix='vc_'),
            machine.quote(work, 'Span', span, prefix='vx_'))


CANVAS_SOURCE = ('veWhiteBytes', 'veAt', 'veEntry', 'veInspect', 'veSource', 'veEmptyPost', 'veEmpty', 'vePositive')
CANVAS_SITES = ('vc_bytes_brCanvas_0', 'vcReads', 'vcLoad', 'vcHtmlField', 'vcEqField', 'vcBodyField',
                'vcSecondField', 'vcLimitField', 'vcWhiteField', 'vcCut', 'vcEncoded', 'vcView', 'vcLayout',
                'vcResolved', 'vcSigned', 'vcBack', 'vcTo55', 'vcTo37', 'vcTo44', 'vcTo58', 'vcTo10',
                'vcPlacedAt', 'vcPlaced', 'vcCode', 'vcResident', 'voHtml')
CANVAS_STEPS = ('vdPush', 'vdReads', 'vdEnter', 'vdStart', 'vdWord', 'vdCheck', 'vdRet', 'vdFinish',
                'vdWhite', 'vdFault', 'vdRdi', 'vdRsi', 'vdToCall', 'vdTag')
CANVAS_PATHS = ('ptBlockPrefix', 'ptWindow', 'tuCanvas', 'tuFill', 'vrEntry', 'vrNodes', 'vrCount', 'vrCopies',
                'vrResume', 'vwCall', 'vwLink', 'vwFrame', 'vwFinish', 'vwReturn', 'vwRun', 'vuRead', 'vuTag',
                'vuRun', 'vyPaths')
CANVAS_LINK = ('vkLookup', 'vkSites', 'vkPrefix', 'vgLayout', 'vgEntryIp', 'vgNextIp', 'vgSigned', 'vgTarget',
               'vgCanvas', 'vgWindow', 'vxReads', 'vxBalance', 'vxCanvas', 'vxPaint', 'vxView', 'vxLoad',
               'vxCallee', 'vxLinked', 'vxResident', 'vxWidth', 'vxRun', 'paintCalledCanvas')


def _linked(work, entry, claims):
    # No architecture declarations in this job. Both it and the sealed
    # source replay import the very same path definitions and proofs.
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        target = Path(tmp)
        proof_slice.stage(work, entry, target)
        machine.verify((target / f'{entry}.form', claims))


def _canvas(work, source, profile, procs):
    # Paint's own quotation is already staged by _paint. vxView checks
    # both endpoints against this build's entire ten-procedure image.
    (_, canvas), (_, span) = _canvas_images(work, procs)
    rows = _paint_rows(source, profile)
    for job, entry, claims in (
            ('CanvasEntry', 'CanvasLoaded', (*canvas, *CANVAS_SITES, 'canvasLoadedWhite', 'canvasLoadedTag')),
            ('CanvasCalls', 'CanvasActive', (*CANVAS_PATHS, 'tqPrefix', 'tqInvoke', 'tgLoop', 'tgArgs',
                                             'vyResume', 'vyFill', 'vyFront', 'vyConnect', 'paintCanvasAgreement'))):
        _projected(work, job, entry, rows, (*CANVAS_SOURCE, *CANVAS_STEPS, *claims))
    _linked(work, 'CanvasCalled', (*canvas, *span, *CANVAS_SITES, 'verifiedPaint', 'pt_bytes_brPaint_0',
                                   *CANVAS_STEPS, *CANVAS_PATHS, *CANVAS_LINK))


def _draw_images(work, procs):
    group = _interval(procs, ['brPaintRun', 'brPaint'])
    run, paint = group
    require((len(run.code), len(run.data), len(paint.code), len(paint.data)) == (156, 660, 82, 319),
            'changed draw pair placement')
    require(run.code[25].op == 'C' and run.code[25].target == 'fk_1_brLink', 'changed first draw call')
    return (machine.quote(work, 'Run', [run], prefix='vr_'),
            machine.quote(work, 'DrawPair', group, prefix='rs_'))


DRAW_SITES = ('vr_bytes_brPaintRun_0', 'rhReads', 'rhLoad', 'rhFirstCut', 'rhDoneField', 'rhCut', 'rhCount',
              'rhWidth',
              'rhHeadView', 'rhTailView', 'rsAfter', 'rhForward', 'rhAddress', 'rhLocal', 'rhDispatch',
              'rhFront', 'rhLast', 'rhSite', 'rhPlacedAt', 'rhResidentAt', 'rhResident', 'rhReturn')
DRAW_STEPS = ('riPush', 'riStore', 'riWord', 'riReads', 'riEnter', 'riTriple', 'riStart', 'riCheck', 'riRet',
              'riFinish', 'riEmpty', 'riLoads', 'riToLink', 'riLink', 'rjBody', 'rjPrefix', 'rjZero', 'rjPositive')
DRAW_PATH = ('tsHere', 'tsLater', 'tnVisit', 'tlArgs', 'tlHere', 'tlSource', 'tlSeek', 'tsVisible', 'rsRead',
             'rsEntry', 'rsWidthRead', 'rsNode', 'rsKind', 'rsHover', 'rsLink', 'rsFields', 'rlJump',
             'rlHistory', 'rlBody', 'rlFirst', 'paintCalledDraw')
DRAW_LINK = ('rsBoundary', 'rsPlaced', 'rsCaller', 'rsWidth', 'rsNext', 'rsMagnitude', 'rsTarget', 'rsShift',
             'rmReads', 'rmLoad', 'rmPlaced', 'drawPairResident')


def _draw(work, source, profile, procs):
    (_, run), (_, pair) = _draw_images(work, procs)
    rows = _paint_rows(source, profile)
    _projected(work, 'DrawEntryRun', 'DrawLoaded', rows,
               (*run, *DRAW_SITES, *DRAW_STEPS, 'riFault', 'rjInputs', 'rkRun', 'drawLoadedEntry'))
    _projected(work, 'FirstDraw', 'DrawFirst', rows, (*DRAW_STEPS, *DRAW_PATH))
    # drawPairResident supplies the shared RmSites premise of paintCalledDraw.
    # The two quotations have one lookup, including the backward CALL.
    _linked(work, 'DrawResident', (*run, *pair, *DRAW_SITES, 'verifiedPaint', 'pt_bytes_brPaint_0', *DRAW_LINK))


def _name_image(work, procs):
    group = _interval(procs, ['brCompare', 'brEq'])
    compare, equal = group
    require((len(compare.code), len(compare.data), len(equal.code), len(equal.data)) == (57, 227, 13, 46),
            'changed comparison pair placement')
    require([(j, s.target) for j, s in enumerate(compare.code) if s.op == 'C'] ==
            [(29, 'fk_1_brFold'), (32, 'fk_1_brFold')] and
            [(j, s.target) for j, s in enumerate(equal.code) if s.op == 'C'] == [(8, 'fk_3_brCompare')],
            'changed comparison calls')
    return machine.quote(work, 'Names', group, prefix='vn_')


NAME_SITES = ('vn_bytes_brCompare_0', 'vn_bytes_brEq_0', 'vnReads', 'vnLoad', 'vnLayout', 'vnCallCut',
              'vnCallCount', 'vnCallWidth', 'vnRetIp', 'vnIpFit', 'vnCallBack', 'vnLoopBack', 'vnToEntry',
              'vnToLoop', 'vnToSame', 'vnToMiss', 'vnToHit', 'vnResolved', 'vnPlace', 'vnResident', 'vsReturnIp')
NAME_STEPS = ('vlPush', 'vlInit', 'vlEnter', 'vnStart', 'vnFirstNull', 'vnSecondNull', 'vqByte', 'vqRead',
              'vqDifferent', 'vqSame', 'vqAgain', 'vnLoop', 'vlWord', 'vlCheck', 'vlRet', 'vnFinish',
              'vnResult', 'vnBit', 'vnScan', 'vnRun', 'vsEntry', 'vsCall', 'vmRead', 'vmWalk', 'vsTrace',
              'viFrame', 'viRbp', 'viLink', 'viCheck', 'viRet', 'viRun', 'vsFinish', 'vsFit', 'vsRun')
NAME_SOURCE = ('vnsCalled', 'vnsCycle', 'vnsWalkSource', 'vnsCompareSource', 'vnSource', 'vnsVisit',
               'vnsWalkBound', 'vnBound', 'nameAgreement', 'nameLoaded')


def _names(work, source, profile, procs):
    _, image = _name_image(work, procs)
    _projected(work, 'CompareNames', 'NameLoaded', _paint_rows(source, profile),
               (*image, *NAME_SITES, *NAME_STEPS, *NAME_SOURCE))


# This additional root executes the complete transitive brCanvas graph.
# The original Paint replays above still include all 31 procedures.
SEARCH = {'Core': [('brFold', ()), ('brCompare', ('next', 'same', 'no')), ('brEq', ())],
          'Paint': [('brCanvas', ('loop', 'test'))]}
SEARCH_SITES = ('verifiedNames', 'verifiedCanvas', 'vnReads', 'vnPlace', 'vnRetIp', 'vcReads', 'vcLayout',
                'wgFirstIp', 'wgSecondIp', 'wgFirstMagnitude', 'wgSecondMagnitude', 'wgFirstCall', 'wgSecondCall',
                'wgBoundary', 'wgBranches', 'wgPlaced', 'wmWidth', 'wmEnd', 'wmLoad', 'wmLinked', 'tagResident')
SEARCH_RUN = ('vdReads', 'whInit', 'wsInitial', 'wsRoom', 'wnEmpty', 'wnKey', 'wnArgs', 'wjEntry', 'wjDelta',
              'wjRead', 'wjTrace', 'wjBack', 'wjCall', 'wjFirst', 'wjSecond', 'wkSpill', 'wkTest', 'wkReload',
              'wkHtml', 'wkBody', 'wsApply', 'wsHtml', 'wsBody', 'wsKeys', 'woSaturate', 'woBackedge', 'woNext',
              'wpWord', 'wpReturn', 'wpWhite', 'wpFound', 'wpColor', 'wsVisit', 'wsSkip', 'wsWhite', 'wsFound',
              'wsReject', 'wsLoop', 'wsPost', 'wsRun')
SEARCH_SOURCE = ('veWhiteBytes', 'veEntry', 'vnSource', 'vnBound', 'wgsInspect', 'wgsInspectTest', 'wgsLoopHtml',
                 'wgsLoopBody', 'wgsTest', 'wgsEmpty', 'wgsSource', 'woStride', 'wrFill', 'wrKeys', 'wrRGB',
                 'wrAdvance', 'wrLoop', 'wrSource', 'wqTest', 'wqKeys', 'wqShift', 'wqBound', 'tagAgreement',
                 'canvasLoadedSearch', 'wxHtmlBytes', 'wxBodyBytes', 'wxIter', 'wxRead', 'wxTerm', 'wxSafe', 'canvasNamedSearch')


def _search(work, source, profile):
    # Both endpoint quotations are staged by the independent jobs above.
    # TagWidth checks the unchanged intervening image separately.
    _tag_literals(work, source)
    rows = _caller_rows(source, profile, SEARCH)
    _projected(work, 'CanvasSearch', 'TagLoaded', rows, (*NAME_STEPS, *SEARCH_SITES, *SEARCH_RUN, *SEARCH_SOURCE))


def _between(procs, first, last):
    ends = [(i, p.name) for i, p in enumerate(procs) if p.name in (first, last)]
    require([name for _, name in ends] == [first, last], f'changed {first} to {last} interval')
    return procs[ends[0][0]+1:ends[1][0]]


def _fill_gap(work, procs):
    before = _between(procs, 'brFill', 'brCanvas')
    canvas = _interval(procs, ['brCanvas'])
    rest = _between(procs, 'brCanvas', 'brPaint')
    require((len(before), len(rest)) == (74, 8), 'changed fill gap inventory')
    return interval_proof.quote(work, 'FillGap', (('Before', before), ('Canvas', canvas), ('Rest', rest)))


def _name_gap(work, procs):
    names = _between(procs, 'brEq', 'brCanvas')
    require(len(names) == 113, 'changed comparison gap inventory')
    return interval_proof.quote(work, 'NameGap', (('Names', names),))


# These jobs use the same frames, assembly fields and RX as machine.check.
# Each one reassembles the whole intervening interval before checking its
# width in Form. Neither the caller nor the linker relies on a fake pad.
GAP_STEPS = ('uiLead', 'vxByteWidth', 'vxDigitJoin', 'vxCarry', 'uiPart', 'uiLive', 'uiJoin', 'uiWidth', 'uiPositive')
FILL_SPAN = ('verifiedCanvas', 'ugSame', 'ugLive', 'ugPrefix', 'ugTail', 'ugWidth', 'fillGapWidth')


def _intervals(work, procs):
    fill = _fill_gap(work, procs)
    _linked(work, 'LiftWidth', (*fill, *GAP_STEPS, *FILL_SPAN))
    names = _name_gap(work, procs)
    _linked(work, 'TagWidth', (*names, *GAP_STEPS, 'tagGapWidth'))


LIFT_SITES = ('verifiedPixelFill', 'verifiedPaint', 'bpReads', 'ptReads', 'pcLinked', 'pmPack', 'pmReturnFit',
              'ckPlaced', 'uaTail', 'uaLayout', 'uaBind', 'uaResolved', 'uaPrefix', 'uaReturn', 'uaMove',
              'uaPack', 'ubMagnitude', 'ubTarget', 'ubEntry', 'ubLookup', 'ubShift', 'ubNext', 'ubPair',
              'ubFillWidth', 'ubDistance', 'ubEnd', 'ucLoad', 'ucBind', 'ucLinked', 'ucResident')
LIFT_STEPS = ('pcEnter', 'pnRun', 'pmStart', 'pmDeliver', 'pmDuration', 'fvRun', 'cjPaint', 'cjRoute',
              'cyZero', 'cyShort', 'cyPainted', 'uaPointer', 'uaPaint', 'uaUse', 'uaCut', 'uaPositive', 'uaFull',
              'ucWords', 'ucInputs', 'ucJump', 'paintCalledFill', 'udReads', 'udDone', 'udWritten', 'udOriginal',
              'paintFillAgreement')


WHITE_SITES = ('wgBoundary', 'wgBranches', 'ueHit', 'ueTarget', 'ueSite', 'ueMiddle', 'ufAssoc', 'ufMiddle',
               'ufHeadEnd', 'ufLive', 'ufBytes', 'ufDistance', 'ufSigned', 'ufTarget', 'ufCut', 'ufWindow',
               'ufReturn', 'vcReads', 'ucLinked', 'ufSites', 'ufLoad', 'paintWhiteResident')
WHITE_START = ('tuCanvas', 'vrEntry', 'vwLink', 'whInit', 'whGuard', 'ueCheck', 'ueRet', 'ueFinish', 'ueWhite',
               'vrCopies', 'vrResume', 'tuFill', 'ueContinue', 'ueReady', 'ueWords', 'ueField', 'ueFields',
               'veWhiteBytes', 'ueRGB', 'ueMove', 'ueSafe', 'paintWhiteStart')
WHITE_END = ('paintFillAgreement', 'ufAt', 'ufClock', 'paintFillFrom')

def _lift(work, source, profile):
    # ucResident derives UcSites for the RAM-decoded endpoints and any
    # gap of the proved width. The complete source and instruction run
    # consumes just these sites, not a result or an intermediate state.
    rows = _raster_rows(source, profile)
    _projected(work, 'FillPlacementRun', 'LiftResident', rows, LIFT_SITES)
    _projected(work, 'FillCallerRun', 'LiftAgreement', rows, LIFT_STEPS)
    # One link for the empty Canvas path and Fill. LiftBegin constructs
    # UfStart at 49 steps. LiftFrom lifts all three Fill outcomes to the
    # exact earlier history for every such cut, including this one.
    _projected(work, 'WhitePlacement', 'LiftLinked', rows, WHITE_SITES)
    _projected(work, 'WhiteStart', 'LiftBegin', rows, WHITE_START)
    _projected(work, 'WhiteFinish', 'LiftFrom', rows, WHITE_END)


CLEAR_SOURCE = ('tqPrefix', 'tqResume', 'veEntry', 'wgsEmpty', 'wrSource', 'wrRGB', 'wxSafe', 'wqBound',
                'cyZero', 'cyShort', 'cyPainted', 'fuFour', 'uxWidth', 'uxLine', 'uxBottom', 'uxOrigin',
                'uxGridZero', 'uxSource', 'uyCanvas', 'uyPaint', 'uyContinue', 'uyWalk', 'uySource', 'uyWhite',
                'paintClearSource')
CLEAR_START = ('paintWhiteStart', 'yhShape', 'yhWhiteFrame', 'yhBegin', 'yhShapeAt', 'paintClearWhite')
CLEAR_RUN = ('paintFillFrom', 'uxWidth', 'uxLine', 'uxBottom', 'uxOrigin', 'uxGridZero', 'yjSize', 'yjDims',
             'yjZero', 'yjShort', 'yjBoth', 'yiEmpty', 'yiZero', 'yiShort', 'yiOrigin', 'yiPainted', 'yhAt',
             'paintClearFrom')
CLEAR_END = ('tuMove', 'uzAway', 'uzApart', 'uzKeep', 'uzCopies', 'fvPoint', 'yhGuard', 'yhGridAt', 'yhKept',
             'yhResume', 'paintClearReturn')


def _clear(work, source, profile):
    # The source job needs the real 31-procedure Paint graph. The other
    # three roots apply the same loaded prefix, execution and returned
    # byte contracts as _lift, with no new clipping or branch premises.
    _projected(work, 'ViewportSource', 'ClearHead', _paint_rows(source, profile), CLEAR_SOURCE)
    rows = _raster_rows(source, profile)
    _projected(work, 'ViewportStart', 'ClearWhite', rows, CLEAR_START)
    _projected(work, 'ViewportRun', 'ClearFrom', rows, CLEAR_RUN)
    _projected(work, 'ViewportReturn', 'ClearReturn', rows, CLEAR_END)


def _overlay_image(work, procs):
    starts = [i for i, p in enumerate(procs) if p.name == 'rfOverlay']
    require(len(starts) == 1, 'missing or repeated rfOverlay')
    triple = procs[starts[0]:starts[0] + 3]
    require([(p.name, len(p.code)) for p in triple] == [('rfOverlay', 36), ('rfRaster', 36), ('rfPublish', 34)],
            'changed overlay placement')
    calls = [i for i, s in enumerate(triple[1].code) if s.op == 'C' and s.target == 'fk_4_rfOverlay']
    require(calls == [25], 'changed rfOverlay call ordinal')
    return machine.quote(work, 'OverlayPair', triple, prefix='op_')


def _overlay(work, source, profile, procs):
    _, image = _overlay_image(work, procs)
    parts = [_slice(source, profile, module, procedures) for module, procedures in OVERLAY.items()]
    rows = (b''.join(body for body, _, _ in parts), b''.join(flow for _, flow, _ in parts),
            [claim for _, _, claims in parts for claim in claims])
    claims = (*image, 'op_bytes_rfOverlay_0', 'op_bytes_rfRaster_0', 'op_bytes_rfPublish_0', 'opReads', 'opLoad',
              'ocRaw', 'ocReturnIp', 'ocSigned', 'ocTarget', 'ocLoadedCall', 'ocLoadedReturnIp', 'ocEnter',
              'ovPointerEncoding', 'ovResultEncoding', 'ovFindTarget', 'ovDoneTarget', 'ovPack', 'ovLoadedCode',
              'ooHomes', 'ooSaved', 'ooEffect', 'ooRunLeft', 'ooRunRight', 'ofRet', 'ofFind', 'ofReject', 'odEmpty', 'odLink', 'odOutside',
              'odReady', 'odResult', 'odFind', 'sgPop', 'sgLower', 'sgBound', 'sgApart', 'sgAbove',
              'ojFrame', 'ojJoin', 'ojRun', 'ojCalled', 'ojRam', 'osIdle', 'overlayIdle')
    _replay(work, 'IdleOverlay', 'OverlayResult', rows, claims)


def _idle_tail(work, source, profile):
    # Reuse the actual RF, CallPair and OverlayPair modules just checked.
    # In this job only the 106-site image drives the machine. The other
    # two quotations are used for equalities of code before relocation.
    rows = _slice(source, profile, 'Display', [('rfPublish', ())])
    claims = ('verifiedRF', 'verifiedCallPair', 'verifiedOverlayPair', 'blDone', 'blEffect', 'blPrefix',
              'clSteps', 'rtSuffix', 'rtEffect', 'ocLoadedCall', 'ovLoadedCode', 'ojCalled',
              'otRasterFields', 'otSame', 'opTailSites', 'opTailReturn', 'otRun', 'omOutside', 'omField',
              'omBytes', 'omMove', 'omCall', 'omReady', 'omSaved', 'omOuter', 'omPublished', 'omEffect',
              'otMove', 'otFinish', 'otNext', 'rasterIdleTail', 'otDeliver')
    _replay(work, 'IdleTail', 'OverlayPublish', rows, claims)


def check(work, source, pin, procs):
    """Called after machine.stage, with the same private link's procedures."""
    work, source = Path(work), Path(source)
    profile = _stage(work, source, pin)
    _publication(work, source, profile, procs)
    # Quote each image once. Shared placement names the brFill part of
    # the linked job, even at ordinal zero in the standalone proof.
    _, fill = _fill_image(work, procs)
    _, pair = _pointer_image(work, procs)
    _rectangle(work, source, profile, fill)
    _overlay(work, source, profile, procs)
    _idle_tail(work, source, profile)
    _pointer(work, source, profile, pair)
    _called_fill(work, source, profile)
    _entry_fill(work, source, profile)
    _paint(work, source, profile, procs)
    _canvas(work, source, profile, procs)
    _draw(work, source, profile, procs)
    _names(work, source, profile, procs)
    _intervals(work, procs)
    _search(work, source, profile)
    _lift(work, source, profile)
    _clear(work, source, profile)
