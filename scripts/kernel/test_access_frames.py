"""Exercise the checked eleven-leaf applications without building a guest."""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
ACCESS = ROOT / 'scripts/kernel/access'

# Deliberately convertible domains: the checker accepts alternate arguments,
# so the binder itself must enforce the exact syntactic wiring.
COMMON = '''def Slab : Prop := forall (P : Prop), P -> P
def ftId (P : Prop) (p : P) : P := p
def jmAll : Slab := ftId
def JvRoute (a b : Slab) : Prop := Slab
def KcBundle : Prop := Slab
def KrBundle : Prop := Slab
def KcInstalled (a : Slab) : Prop := Slab
def JwInstalled (a : Slab) : Prop := Slab
def slabPair (a b : Slab) : Slab := a
def GePort (a : Slab) : Prop := Slab
def WholeKernel (a : Slab) : Prop := Slab
def GeFirst (a s o : Slab) : Prop := Slab
def SlabHas (a s o : Slab) : Prop := Slab
'''
UNITS = (0, 1, 402, 862, 5254, 5688, 6154, 7542, 8016, 102125, 102589)
# Receipt suffix, owning slab, predicate. The last two jobs share a slab,
# not a theorem or a position in the dock application.
TICKETS = (('0', 0, 'WzRaw'), ('402', 402, 'WzHeap'), ('5254', 5254, 'DjMasks'),
           ('5688', 5688, 'WzCall'), ('6154', 6154, 'DjPolicy'),
           ('102125', 102125, 'WzRam'), ('102125Tail', 102125, 'WzTail'))
WINDOWS = {402: 'FlRaw', 862: 'EwBoot', 5688: 'FlWalk', 6154: 'FlFill', 7542: 'TpPages', 8016: 'BnOk'}
for i in UNITS:
    COMMON += f'def JxSlot{i} (a : Slab) : Prop := Slab\n'
    COMMON += f'def VrSlot{i} (a : Slab) : Prop := Slab\n'
    COMMON += f'def sites{i} : Slab := ftId\ndef octets{i} : Slab := ftId\n'
for pred in (*(pred for _, _, pred in TICKETS), 'WzLeaf', 'WzInstalled', 'XqInstalled', 'BeInstalled', 'BgInstalled', 'ByInstalled', 'WvInstalled', 'HqInstalled', 'QjInstalled', 'JxViews', 'JxInstalled', 'DjLeaf', 'DjPrepared', 'DjInstalled', 'DrInstalled', *WINDOWS.values(), 'RxPrepared', 'EfStarted', 'EwInstalled', 'WdInstalled', 'VrExtent', 'VrInstalled', 'FlBook', 'PjLeaf', 'PjInstalled', 'BnLeaf', 'BtInstalled', 'TpLeaf', 'TcInstalled', 'TrInstalled', 'FlLeaf', 'FlInstalled', 'FbInstalled', 'WkBegan', 'WholeOS'):
    COMMON += f'def {pred} (a : Slab) : Prop := Slab\n'

# Job, local argument, exported theorem, extra input, conclusion.
PIECES = (
    ('CheckedKernel', 'kernel', 'installedKernel', '', 'WholeKernel'),
    ('Tables', 'reset', 'installedReset', '', 'RxPrepared'),
    ('Start', 'entry', 'installedEntry', '', 'EfStarted'),
    ('Dispatch', 'dispatch', 'installedDispatch', 'EwInstalled a -> ', 'WdInstalled'),
    ('Bare', 'bare', 'installedPure', 'VrExtent a -> ', 'VrInstalled'),
    ('Limit', 'range', 'installedLimit', 'PjLeaf a -> ', 'PjInstalled'),
    ('Bytes', 'guard', 'installedBytes', 'BnLeaf a -> PjInstalled a -> WdInstalled a -> ', 'BtInstalled'),
    ('Chart', 'chart', 'installedChart', 'TpLeaf a -> BnLeaf a -> PjInstalled a -> ', 'TcInstalled'),
    ('Trail', 'trail', 'installedTrail', 'TcInstalled a -> WdInstalled a -> BtInstalled a -> ', 'TrInstalled'),
    ('Fleet', 'fleet', 'installedFleet', 'FlLeaf a -> ', 'FlInstalled'),
    ('Flight', 'flight', 'installedFlight', 'FlInstalled a -> TrInstalled a -> ', 'FbInstalled'),
    ('Crate', 'crate', 'installedCrate', 'DjLeaf a -> ', 'DjPrepared'),
    ('Dock', 'dock', 'installedDock', 'DjLeaf a -> TpLeaf a -> DjPrepared a -> ', 'DjInstalled'),
    ('Draw', 'draw', 'installedDraw', 'DjInstalled a -> FbInstalled a -> ', 'DrInstalled'),
    ('Wash', 'wash', 'installedWash', 'WzLeaf a -> ', 'WzInstalled'),
    ('Spring', 'spring', 'installedSpring', 'WzInstalled a -> ', 'XqInstalled'),
    ('Bend', 'bend', 'installedBend', 'WzLeaf a -> ', 'BeInstalled'),
    ('Brook', 'brook', 'installedBrook', 'WzLeaf a -> BeInstalled a -> ', 'BgInstalled'),
    ('Bay', 'bay', 'installedBay', 'XqInstalled a -> BgInstalled a -> ', 'ByInstalled'),
    ('Wave', 'wave', 'installedWave', 'ByInstalled a -> DrInstalled a -> ', 'WvInstalled'),
    ('Hoist', 'hoist', 'installedHoist', 'VrExtent a -> VrInstalled a -> WvInstalled a -> ', 'HqInstalled'),
    ('Quartz', 'quartz', 'installedQuartz', 'HqInstalled a -> ', 'QjInstalled'),
    ('Jet', 'jet', 'installedJet', 'EwInstalled a -> JxViews a -> VrInstalled a -> HqInstalled a -> QjInstalled a -> ', 'JxInstalled'),
    ('Routes', 'links', 'jvCovered', '', 'JvRoute jmAll jmAll'),
    ('Kite', 'law', 'krBundle', '', 'KrBundle'),
    ('Jetway', 'way', 'installedJetway', 'WzLeaf a -> VrInstalled a -> JxInstalled a -> JvRoute jmAll jmAll -> KrBundle -> ', 'JwInstalled'),
    ('Kestrel', 'keys', 'kcBundle', '', 'KcBundle'),
    ('Keep', 'keep', 'installedKeep', 'HqInstalled a -> QjInstalled a -> KcBundle -> ', 'KcInstalled'),
    ('Bridge', 'bridge', 'installedHandoff', 'EfStarted a -> WdInstalled a -> ', 'WkBegan'),
)
FUNCTIONS = {}
DOMAINS = ''
for job, arg, name, extra, result in PIECES:
    if job in ('Routes', 'Kite', 'Kestrel'):
        DOMAINS += f'  ({arg} : {result})\n'
        FUNCTIONS[job] = f'theorem {name} : {result} := ftId\n'
        continue
    domain = f'forall (a : Slab), GePort a -> {extra}{result} a'
    DOMAINS += f'  ({arg} : {domain})\n'
    more = ''.join(f' ({v} : {ty})' for v, ty in zip('wxyzq', extra.split(' -> ')[:-1]))
    FUNCTIONS[job] = f'theorem {name} (a : Slab) (p : GePort a){more} : {result} a := p\n'
KERNEL = FUNCTIONS['CheckedKernel']
RESET = FUNCTIONS['Tables']
TREE = '(slabPair (slabPair (slabPair (slabPair u0 u1) u402) (slabPair (slabPair u862 u5254) u5688)) (slabPair (slabPair (slabPair u6154 u7542) u8016) (slabPair u102125 u102589)))'
INPUTS = '(u0 u1 u402 u862 u5254 u5688 u6154 u7542 u8016 u102125 u102589 : Slab)\n'
SYNTAX = 'theorem admittedSyntax ' + INPUTS
PROVIDERS = {}
for i in UNITS:
    SYNTAX += f'  (v{i} : VrSlot{i} u{i})\n'
    pred = 'SlabHas' if i else 'GeFirst'
    INPUTS += f'  (m{i} : {pred} u{i} sites{i} octets{i})\n'
    body = (f'def imBlock{i} : Slab := ftId\n'
            f'theorem vrBlock{i} : VrSlot{i} imBlock{i} := ftId\n'
            f'theorem imPort{i} : SlabHas imBlock{i} sites{i} octets{i} := ftId\n')
    if not i:
        body += 'theorem guFirst : GeFirst imBlock0 sites0 octets0 := ftId\n'
    if i in WINDOWS:
        body += f'theorem ewPort{i} : {WINDOWS[i]} imBlock{i} := ftId\n'
    PROVIDERS[f'Provider{i}'] = body
SYNTAX += f'  : VrExtent {TREE} := v0\n'
JADE = SYNTAX.replace('admittedSyntax', 'admittedJade').replace('VrSlot', 'JxSlot').replace('VrExtent', 'JxViews')
JEWELS = {
    f'Jewel{i}': (f'def imBlock{i} : Slab := ftId\n'
                  f'theorem jmUnit{i} : JxSlot{i} imBlock{i} := ftId\n')
    for i in UNITS
}
SECOND = PROVIDERS['Provider1']
PORT = f'theorem admittedPort {INPUTS}  : GePort {TREE} := m0\n'
ATLAS = (f'theorem admittedWindows {INPUTS}'
        '  (r : FlRaw u402) (b : EwBoot u862) (t : FlWalk u5688) (f : FlFill u6154) (p : TpPages u7542) (o : BnOk u8016)\n'
        f'  : FlBook {TREE} := b\n')
RECEIPTS = {
    f'Receipt{suffix}': (f'def imBlock{i} : Slab := ftId\n'
                    f'theorem djPort{suffix} : {pred} imBlock{i} := ftId\n')
    for suffix, i, pred in TICKETS
}
SHORE = (f'theorem admittedDock {INPUTS}'
         '  (h : WzRaw u0) (r : WzHeap u402) (m : DjMasks u5254) (e : WzCall u5688) (d : DjPolicy u6154) (a : WzRam u102125) (z : WzTail u102125)\n'
         f'  : WzLeaf {TREE} := m0\n')
JOIN = ('theorem publishedOS (a : Slab) (p : GePort a) (w : FlBook a) (c : WzLeaf a) (g : VrExtent a) (j : JxViews a)\n'
        f'{DOMAINS}  : WholeOS a := w\n')
BIND = ('awk', '-v', 'launcher=launcher/units', '-f', ACCESS / 'Bind.awk', 'units')
LAUNCHER = (0, 17, 93)
COMMON += '''def LmHost (a : Slab) : Prop := Slab
def LhReady (a : Slab) : Prop := Slab
def LvInstalled (h a : Slab) : Prop := Slab
def WorldOS (h a : Slab) : Prop := Slab
def MxLaw : Prop := Slab
def MxReset : Prop := Slab
def MxSim : Prop := Slab
def MappedOS (h a : Slab) : Prop := Slab
def NxDispatch : Prop := Slab
def NexusOS (h s : Slab) : Prop := Slab
def OxCheck : Prop := Slab
def OiInstall : Prop := Slab
def OrbitOS (h s : Slab) : Prop := Slab
def PgInspect : Prop := Slab
def PqFlush : Prop := Slab
def ParadeOS (h s : Slab) : Prop := Slab
def QvCert : Prop := Slab
def QyBuild : Prop := Slab
def QcCut : Prop := Slab
def QuestOS (h s : Slab) : Prop := Slab
def YjBoth : Prop := Slab
def YmLaw : Prop := Slab
def YnLaw : Prop := Slab
def YpLaw : Prop := Slab
def YuLaw : Prop := Slab
def YvWeave : Prop := Slab
def YieldOS (h s : Slab) : Prop := Slab
def ZcLaw : Prop := Slab
def ZiLaw : Prop := Slab
def ZeLaw : Prop := Slab
def ZenOS (h s : Slab) : Prop := Slab
def LwReset : Prop := Slab
def LwFoundation : Prop := Slab
def LwFinish : Prop := Slab
'''
FUSES = {}
for i in LAUNCHER:
    COMMON += f'def LmSlot{i} (a : Slab) : Prop := Slab\n'
    FUSES[f'Fuse{i}'] = (f'def HimBlock{i} : Slab := ftId\n'
                         f'theorem lmUnit{i} : LmSlot{i} HimBlock{i} := ftId\n')
WORLD = {
    'Host': '''theorem admittedHost (x y z : Slab)
  (p : LmSlot0 x) (q : LmSlot17 y) (r : LmSlot93 z)
  : LmHost (slabPair (slabPair x y) z) := ftId
''',
    'Launch': 'theorem launchHost (h : Slab) (p : LmHost h) : LhReady h := ftId\n',
    'Lift': '''theorem installedLift (h a : Slab) (p : GePort a) (q : LhReady h)
  : LvInstalled h a := ftId
''',
    'Crest': 'theorem lwReset : LwReset := ftId\n',
    'Origin': 'theorem lwFoundation : LwFoundation := ftId\n',
    'Landing': 'theorem lwFinish : LwFinish := ftId\n',
    'World': '''theorem joinedOS (h a : Slab) (p : GePort a) (w : WholeOS a) (m : LmHost h)
  (l : forall (x : Slab), LmHost x -> LhReady x)
  (v : forall (x y : Slab), GePort y -> LhReady x -> LvInstalled x y)
  (r : KrBundle) (c : KcBundle) (b : LwReset) (f : LwFoundation) (e : LwFinish)
  : WorldOS h a := ftId
''',
    'March': 'theorem mxLaw : MxLaw := ftId\n',
    'Mast': 'theorem mxReset : MxReset := ftId\n',
    'Muse': 'theorem mxSim : MxSim := ftId\n',
    'Maple': """theorem mappedOS (h a : Slab) (p : GePort a) (w : WorldOS h a)
  (l : MxLaw) (r : MxReset) (s : MxSim) : MappedOS h a := ftId
""",
    'Node': 'theorem nxDispatch : NxDispatch := ftId\n',
    'Nexus': """theorem nexusOS (h s : Slab) (installed : MappedOS h s)
  (dispatch : NxDispatch) : NexusOS h s := ftId
""",
    'Optic': 'theorem oxCheck : OxCheck := ftId\n',
    'Onset': 'theorem oiInstall : OiInstall := ftId\n',
    'Orbit': """theorem orbitOS (h s : Slab) (port : GePort s) (old : NexusOS h s)
  (check : OxCheck) (install : OiInstall) : OrbitOS h s := ftId
""",
    'Pageant': 'theorem pgInspect : PgInspect := ftId\n',
    'Purge': 'theorem pqFlush : PqFlush := ftId\n',
    'Parade': """theorem paradeOS (h s : Slab) (port : GePort s) (views : WzLeaf s)
  (old : OrbitOS h s) (check : PgInspect) (flush : PqFlush) : ParadeOS h s := ftId
""",
    'Quiver': 'theorem qvCert : QvCert := ftId\n',
    'Query': 'theorem qyBuild : QyBuild := ftId\n',
    'Quorum': 'theorem qcCut : QcCut := ftId\n',
    'Quest': """theorem questOS (h s : Slab) (old : ParadeOS h s)
  (live : QvCert) (rules : QyBuild) (cut : QcCut) : QuestOS h s := ftId
""",
    'Yonder': 'theorem yjBoth : YjBoth := ftId\n',
    'Yam': 'theorem ymLaw : YmLaw := ftId\n',
    'Yawn': 'theorem ynLaw : YnLaw := ftId\n',
    'Yardstick': 'theorem ypLaw : YpLaw := ftId\n',
    'Yule': 'theorem yuLaw : YuLaw := ftId\n',
    'Yale': 'theorem yvWeave : YvWeave := ftId\n',
    'Yield': """theorem yieldOS (h s : Slab) (port : GePort s) (book : FlBook s) (old : QuestOS h s)
  (pair : YjBoth) (grant : YmLaw) (cut : YnLaw) (write : YpLaw) (audit : YuLaw) (weave : YvWeave)
  : YieldOS h s := ftId
""",
    'Zest': 'theorem zcLaw : ZcLaw := ftId\n',
    'Zinc': 'theorem ziLaw : ZiLaw := ftId\n',
    'Zenith': 'theorem zeLaw : ZeLaw := ftId\n',
    'Zen': """theorem zenOS (h s : Slab) (old : YieldOS h s)
  (run : ZcLaw) (trace : ZiLaw) (serve : ZeLaw) : ZenOS h s := ftId
""",
}
JOBS = ('CheckedKernel', 'InstalledPort', 'Admission', 'Tables',
        *tuple(FUNCTIONS)[2:], 'Syntax', 'Atlas', *RECEIPTS, 'Shore', 'Jade', 'Whole', *WORLD, *PROVIDERS, *JEWELS, *FUSES)


class AccessFrames(unittest.TestCase):
    def command(self, *args, data=None, reject=None):
        p = subprocess.run(args, cwd=self.path, text=True, input=data, capture_output=True)
        if reject is None:
            self.assertEqual(p.returncode, 0, (args, p.stdout, p.stderr))
        else:
            self.assertEqual(p.returncode, 1, (args, p.stdout, p.stderr))
            self.assertIn(reject, p.stderr)
        return p.stdout

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        units = ''.join(f'BoundUnit{i}.form\n' for i in UNITS)
        (self.path / 'units').write_text(units + 'BoundWhole.form\n')

        (self.path / 'launcher').mkdir()
        self.inventory = self.path / 'launcher/units'
        self.inventory.write_text(''.join(f'BoundUnit{i}.form\n' for i in LAUNCHER) + 'BoundWhole.form\n')

        def generate(mode):
            text = self.command('awk', '-v', f'apply={mode}', '-f', ACCESS / 'Install.awk', 'units')
            return ''.join(line for line in text.splitlines(True) if not line.startswith('import '))

        self.apply = generate('1')
        self.tables = generate('reset')
        self.os = generate('os')
        self.whole = PORT + JOIN + self.os
        bodies = {**FUNCTIONS, 'InstalledPort': PORT, 'Admission': KERNEL + PORT + self.apply,
                  'Tables': RESET + PORT + self.tables, 'Syntax': SYNTAX, 'Atlas': ATLAS, **RECEIPTS, 'Shore': SHORE,
                  'Jade': JADE, 'Whole': self.whole, **PROVIDERS, **JEWELS, **WORLD, **FUSES}
        for job in JOBS:
            self.check_job(job, COMMON + bodies[job])
        args = (' @imBlock0 * @imBlock1 * @imBlock402 * @imBlock862 * @imBlock5254 * @imBlock5688 * @imBlock6154 * @imBlock7542 * @imBlock8016 * @imBlock102125 * @imBlock102589 *'
                ' @guFirst * @imPort1 * @imPort402 * @imPort862 * @imPort5254 * @imPort5688 * @imPort6154 * @imPort7542 * @imPort8016 * @imPort102125 * @imPort102589 *')
        extra = ' @admittedWindows' + args + ' @ewPort402 * @ewPort862 * @ewPort5688 * @ewPort6154 * @ewPort7542 * @ewPort8016 * *'
        dock = ' @admittedDock' + args + ' @djPort0 * @djPort402 * @djPort5254 * @djPort5688 * @djPort6154 * @djPort102125 * @djPort102125Tail * *'
        windows = extra
        extra += dock
        extra += ' @admittedSyntax' + ''.join(f' @imBlock{i} *' for i in UNITS)
        extra += ''.join(f' @vrBlock{i} *' for i in UNITS) + ' *'
        extra += ' @admittedJade' + ''.join(f' @imBlock{i} *' for i in UNITS)
        extra += ''.join(f' @jmUnit{i} *' for i in UNITS) + ' *'
        extra += ''.join(f' @{piece[2]} *' for piece in PIECES)
        root = (' @slabPair @slabPair @slabPair @slabPair @imBlock0 * @imBlock1 * * @imBlock402 * * @slabPair @slabPair @imBlock862 * @imBlock5254 * * @imBlock5688 * * *'
                ' @slabPair @slabPair @slabPair @imBlock6154 * @imBlock7542 * * @imBlock8016 * * @slabPair @imBlock102125 * @imBlock102589 * * * *\n')
        host = ' @slabPair @slabPair @HimBlock0 * @HimBlock17 * * @HimBlock93 *'
        self.assertEqual(self.bind(), '@installedImage' + args + ' : @WholeKernel' + root +
                         '@installedTables' + args + ' : @RxPrepared' + root +
                         '@zenOS' + host + ' *' + root.rstrip() +
                         ' @yieldOS' + host + ' *' + root.rstrip() + ' @admittedPort' + args + ' *' + windows +
                         ' @questOS' + host + ' *' + root.rstrip() + ' @paradeOS' + host + ' *' + root.rstrip() + ' @admittedPort' + args + ' *' + dock +
                         ' @orbitOS' + host + ' *' + root.rstrip() + ' @admittedPort' + args + ' *' +
                         ' @nexusOS' + host + ' *' + root.rstrip() + ' @mappedOS' + host + ' *' + root.rstrip() + ' @admittedPort' + args + ' *' +
                         ' @joinedOS' + host + ' *' + root.rstrip() + ' @admittedPort' + args + ' *' +
                         ' @installedOS' + ''.join(f' @imBlock{i} *' for i in UNITS) +
                         ' @admittedPort' + args + ' *' + extra + ' * @admittedHost @HimBlock0 * @HimBlock17 * @HimBlock93 *' +
                         ' @lmUnit0 * @lmUnit17 * @lmUnit93 * * @launchHost * @installedLift *' +
                         ' @krBundle * @kcBundle * @lwReset * @lwFoundation * @lwFinish * * @mxLaw * @mxReset * @mxSim * * @nxDispatch * * @oxCheck * @oiInstall * * @pgInspect * @pqFlush * * @qvCert * @qyBuild * @qcCut * * @yjBoth * @ymLaw * @ynLaw * @ypLaw * @yuLaw * @yvWeave * * @zcLaw * @ziLaw * @zeLaw * : @ZenOS' + host + ' *' + root.rstrip() + '\n')

    def test_closed(self):
        # Replay the exact postfix output as explicit closed Form applications.
        def term(tokens):
            stack = []
            for token in tokens.split():
                if token == '*':
                    arg = stack.pop()
                    stack.append(f'({stack.pop()} {arg})')
                else:
                    self.assertTrue(token.startswith('@'))
                    stack.append(token[1:])
            self.assertEqual(len(stack), 1)
            return stack[0]

        source = COMMON + ''.join(PROVIDERS.values())
        source += ''.join(body.split('\n', 1)[1] for body in (*RECEIPTS.values(), *JEWELS.values()))
        source += ''.join(FUNCTIONS.values()) + PORT + ATLAS + SHORE + SYNTAX + JADE
        source += JOIN + self.apply + self.tables + self.os
        source += ''.join(FUSES.values()) + ''.join(WORLD.values())
        for i, line in enumerate(self.bind().splitlines()):
            proof, result = line.split(' : ')
            source += f'theorem ftClosed{i} : {term(result)} := {term(proof)}\n'
        (self.path / 'Closed.form').write_text(source)
        self.command(ROOT / 'form', '--check', 'Closed.form')

    def test_launcher_inventory(self):
        text = self.inventory.read_text()
        self.command('awk', '-f', ACCESS / 'Bind.awk', 'units', reject='missing launcher inventory')
        for old, new, reason in [
            ('Unit17', 'Unit017', 'name'), ('Unit0', 'Unit1', 'order'),
            ('Unit93', 'Unit17', 'order'), ('Unit17', 'Unit94', 'order'),
            ('BoundWhole.form\n', '', 'count'),
            ('BoundWhole.form', 'BoundWhole.form\nBoundUnit99.form', 'extra'),
            ('BoundUnit17.form\nBoundUnit93.form\n', '', 'count'),
        ]:
            self.inventory.write_text(text.replace(old, new))
            self.bind('extra launcher unit' if reason == 'extra' else 'launcher unit ' + reason)
        self.inventory.write_text(text.replace('Unit17', 'Unit18'))
        self.bind('wrong launcher application')

    def test_world_jobs(self):
        for job in (*WORLD, *FUSES):
            i = JOBS.index(job)
            for middle, reason in [
                ((), 'expected ' + job if i+1 < len(JOBS) else 'incomplete kernel'),
                ((job, job), 'expected ' + JOBS[i+1] if i+1 < len(JOBS) else 'unit count'),
            ]:
                jobs = JOBS[:i] + middle + JOBS[i+1:]
                self.command(*BIND, *(j + '.shape' for j in jobs), reject=reason)
            jobs = JOBS[:i-1] + (job, JOBS[i-1]) + JOBS[i+1:]
            self.command(*BIND, *(j + '.shape' for j in jobs), reject='expected ' + JOBS[i-1])
            shape = self.path / (job + '.shape')
            original = shape.read_text()
            shape.write_text(original + original.splitlines()[-1] + '\n')
            self.bind('duplicate ')
            shape.write_text(original)

    def test_fuses(self):
        for i in LAUNCHER:
            job = f'Fuse{i}'
            other = 0 if i else 17
            body = FUSES[job]
            self.check_job(job, COMMON + body.replace('def HimBlock', 'theorem HimBlock'))
            self.bind(f'not a launcher slab {i}')
            # A second, checked copy of the same launcher block must agree.
            self.check_job('Host', COMMON + body.split('theorem')[0] + WORLD['Host'])
            self.check_job(job, COMMON + body.replace(':= ftId', ':= sites0', 1))
            self.bind(f'incompatible declaration HimBlock{i}')
            self.check_job('Host', COMMON + WORLD['Host'])
            self.check_job(job, COMMON + body.split('theorem')[0])
            self.bind(f'missing launcher provider {i}')
            for old, new in [('theorem', 'def'), (f'LmSlot{i}', f'LmSlot{other}'),
                             (f' HimBlock{i} :=', ' ftId :='),
                             (f' HimBlock{i} :=', f' imBlock{i} :=')]:
                self.check_job(job, COMMON + f'def imBlock{i} : Slab := ftId\n' + body.replace(old, new))
                self.bind(f'wrong launcher provider {i}')
            self.check_job(job, COMMON.replace(f'LmSlot{i} (a : Slab) : Prop := Slab',
                                               f'LmSlot{i} (a : Slab) : Prop := LmHost a') + body)
            self.bind(f'incompatible declaration LmSlot{i}')
            self.check_job(job, COMMON + body)

    def test_world_domains(self):
        changes = {
            'Host': [('slabPair x y', 'slabPair y x'), ('(slabPair x y) z', 'x (slabPair y z)'),
                     ('LmSlot0 x) (q : LmSlot17 y', 'LmSlot17 y) (q : LmSlot0 x'),
                     ('LmSlot0 x', 'LmSlot0 y'), ('LmSlot17 y', 'LmSlot93 y'),
                     (' (r : LmSlot93 z)', ''), ('LmHost', 'GePort')],
            'Launch': [('LmHost h', 'LmHost ftId'), ('LhReady h', 'LhReady ftId'), (' (p : LmHost h)', '')],
            'Lift': [('GePort a', 'GePort h'), ('LhReady h', 'LhReady a'),
                     ('LvInstalled h a', 'LvInstalled a h'), (' (q : LhReady h)', '')],
            'Crest': [('LwReset', 'LwFinish')], 'Origin': [('LwFoundation', 'LwReset')],
            'Landing': [('LwFinish', 'LwFoundation')],
            'March': [('MxLaw', 'MxReset'), ('mxLaw :', 'mxLaw (x : Slab) :')],
            'Mast': [('MxReset', 'MxSim'), ('mxReset :', 'mxReset (x : Slab) :')],
            'Muse': [('MxSim', 'MxLaw'), ('mxSim :', 'mxSim (x : Slab) :')],
            'Optic': [('OxCheck', 'OiInstall'), ('oxCheck :', 'oxCheck (x : Slab) :')],
            'Onset': [('OiInstall', 'OxCheck'), ('oiInstall :', 'oiInstall (x : Slab) :')],
            'Quiver': [('QvCert', 'QyBuild'), ('qvCert :', 'qvCert (x : Slab) :')],
            'Query': [('QyBuild', 'QcCut'), ('qyBuild :', 'qyBuild (x : Slab) :')],
            'Quorum': [('QcCut', 'QvCert'), ('qcCut :', 'qcCut (x : Slab) :')],
            'Yonder': [('YjBoth', 'YmLaw'), ('yjBoth :', 'yjBoth (x : Slab) :')],
            'Yam': [('YmLaw', 'YnLaw'), ('ymLaw :', 'ymLaw (x : Slab) :')],
            'Yawn': [('YnLaw', 'YpLaw'), ('ynLaw :', 'ynLaw (x : Slab) :')],
            'Yardstick': [('YpLaw', 'YuLaw'), ('ypLaw :', 'ypLaw (x : Slab) :')],
            'Yule': [('YuLaw', 'YvWeave'), ('yuLaw :', 'yuLaw (x : Slab) :')],
            'Yale': [('YvWeave', 'YjBoth'), ('yvWeave :', 'yvWeave (x : Slab) :')],
            'Zest': [('ZcLaw', 'ZiLaw'), ('zcLaw :', 'zcLaw (x : Slab) :')],
            'Zinc': [('ZiLaw', 'ZeLaw'), ('ziLaw :', 'ziLaw (x : Slab) :')],
            'Zenith': [('ZeLaw', 'ZcLaw'), ('zeLaw :', 'zeLaw (x : Slab) :')],
            'Zen': [(pred + ' h s', pred + ' ' + trees)
                    for pred in ('YieldOS', 'ZenOS')
                    for trees in ('s h', 'h h', 's s', 'ftId s', 'h ftId', 'h (slabPair s h)')] + [
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : GePort h)'),
                ('(old : YieldOS h s)', ''), ('(old :', '(port : GePort s) (old :'),
                ('YieldOS', 'QuestOS'), ('ZenOS', 'YieldOS'),
                ('ZenOS h s', 'ZenOS old run'), ('ZenOS h s', 'ZenOS trace serve'),
                ('ZcLaw', 'GePort old'), ('ZiLaw', 'GePort run'), ('ZeLaw', 'GePort trace'),
                ('(run : ZcLaw)', ''), ('(trace : ZiLaw)', ''), ('(serve : ZeLaw)', ''),
                ('ZcLaw', 'ZiLaw'), ('ZiLaw', 'ZeLaw'), ('ZeLaw', 'ZcLaw'),
                ('(run : ZcLaw) (trace : ZiLaw)', '(trace : ZiLaw) (run : ZcLaw)'),
                ('(trace : ZiLaw) (serve : ZeLaw)', '(serve : ZeLaw) (trace : ZiLaw)')],
            'Yield': [(pred + ' h s', pred + ' ' + trees)
                      for pred in ('QuestOS', 'YieldOS')
                      for trees in ('s h', 'h h', 's s', 'port s', 'h book', 'h (slabPair s h)')] + [
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : KrBundle)'),
                ('GePort s', 'GePort h'), ('GePort s', 'GePort ftId'),
                ('FlBook s', 'FlBook h'), ('FlBook s', 'FlBook port'), ('FlBook s', 'GePort s'),
                ('(port : GePort s) (book : FlBook s)', '(book : FlBook s) (port : GePort s)'),
                ('(port : GePort s)', ''), ('(book : FlBook s)', ''), ('(old : QuestOS h s)', ''),
                ('QuestOS', 'ParadeOS'), ('YieldOS', 'QuestOS'), ('YieldOS h s', 'YieldOS old weave'),
                ('(pair : YjBoth)', ''), ('YjBoth', 'YmLaw'),
                ('(grant : YmLaw)', ''), ('YmLaw', 'YnLaw'),
                ('(cut : YnLaw)', ''), ('YnLaw', 'YpLaw'),
                ('(write : YpLaw)', ''), ('YpLaw', 'YuLaw'),
                ('(audit : YuLaw)', ''), ('YuLaw', 'YvWeave'),
                ('(weave : YvWeave)', ''), ('YvWeave', 'YjBoth'),
                ('(pair : YjBoth) (grant : YmLaw)', '(grant : YmLaw) (pair : YjBoth)')],
            'Quest': [(pred + ' h s', pred + ' ' + trees)
                      for pred in ('ParadeOS', 'QuestOS')
                      for trees in ('s h', 'ftId s', 'h ftId', 'h h', 's s', 'h (slabPair s h)')] + [
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : KrBundle)'),
                ('(old : ParadeOS h s)', ''), ('(live : QvCert)', ''),
                ('(rules : QyBuild)', ''), ('(cut : QcCut)', ''),
                ('ParadeOS', 'OrbitOS'), ('QuestOS', 'ParadeOS'),
                ('QvCert', 'QyBuild'), ('QyBuild', 'QcCut'), ('QcCut', 'QvCert'),
                ('(live : QvCert) (rules : QyBuild)', '(rules : QyBuild) (live : QvCert)'),
                ('(rules : QyBuild) (cut : QcCut)', '(cut : QcCut) (rules : QyBuild)')],
            'Pageant': [('PgInspect', 'PqFlush'), ('pgInspect :', 'pgInspect (x : Slab) :')],
            'Purge': [('PqFlush', 'PgInspect'), ('pqFlush :', 'pqFlush (x : Slab) :')],
            'Parade': [(pred + ' h s', pred + ' ' + trees)
                       for pred in ('OrbitOS', 'ParadeOS')
                       for trees in ('s h', 'ftId s', 'h ftId', 'h h', 's s')] + [
                (pred + ' s', pred + ' ' + tree) for pred in ('GePort', 'WzLeaf')
                for tree in ('h', 'ftId', '(slabPair s h)')] + [
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : KrBundle)'),
                ('(port : GePort s)', ''), ('(views : WzLeaf s)', ''),
                ('(old : OrbitOS h s)', ''), ('(check : PgInspect)', ''), ('(flush : PqFlush)', ''),
                ('OrbitOS', 'NexusOS'), ('ParadeOS', 'OrbitOS'), ('WzLeaf', 'GePort'),
                ('PgInspect', 'PqFlush'), ('PqFlush', 'PgInspect'),
                ('(port : GePort s) (views : WzLeaf s)', '(views : WzLeaf s) (port : GePort s)'),
                ('(check : PgInspect) (flush : PqFlush)', '(flush : PqFlush) (check : PgInspect)')],
            'Orbit': [(pred + ' h s', pred + ' ' + trees)
                      for pred in ('NexusOS', 'OrbitOS')
                      for trees in ('s h', 'ftId s', 'h ftId', 'h h', 's s')] + [
                ('GePort s', 'GePort h'), ('GePort s', 'GePort (slabPair s h)'),
                ('NexusOS', 'MappedOS'), ('OrbitOS', 'NexusOS'),
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : KrBundle)'),
                ('(port : GePort s)', ''), ('(old : NexusOS h s)', ''),
                ('(check : OxCheck)', ''), ('(install : OiInstall)', ''),
                ('OxCheck', 'OiInstall'), ('OiInstall', 'OxCheck'),
                ('(port : GePort s) (old : NexusOS h s)', '(old : NexusOS h s) (port : GePort s)'),
                ('(check : OxCheck) (install : OiInstall)', '(install : OiInstall) (check : OxCheck)')],
            'Node': [('NxDispatch', 'MxSim'), ('nxDispatch :', 'nxDispatch (x : Slab) :')],
            'Nexus': [(pred + ' h s', pred + ' ' + trees)
                      for pred in ('MappedOS', 'NexusOS')
                      for trees in ('s h', 'ftId s', 'h ftId', 'h h', 's s')] + [
                ('MappedOS', 'WorldOS'), ('NexusOS', 'MappedOS'), ('NxDispatch', 'MxLaw'),
                ('(h s : Slab)', '(h : KrBundle) (s : Slab)'),
                ('(h s : Slab)', '(h : Slab) (s : KrBundle)'),
                ('(installed : MappedOS h s)', ''), ('(dispatch : NxDispatch)', ''),
                ('(installed : MappedOS h s)', '(x : MappedOS h s) (installed : MappedOS h s)'),
                ('(dispatch : NxDispatch)', '(x : NxDispatch) (dispatch : NxDispatch)'),
                ('(installed : MappedOS h s)\n  (dispatch : NxDispatch)',
                 '(dispatch : NxDispatch) (installed : MappedOS h s)')],
            'Maple': [('GePort a', 'GePort h'), ('GePort a', 'GePort ftId'),
                      ('WorldOS h a', 'WorldOS a h'), ('WorldOS h a', 'WorldOS ftId a'),
                      ('WorldOS h a', 'WorldOS h ftId'), ('MappedOS h a', 'MappedOS a h'),
                      ('MappedOS h a', 'MappedOS ftId a'), ('MappedOS h a', 'MappedOS h ftId'),
                      (' (p : GePort a)', ''), (' (w : WorldOS h a)', ''),
                      (' (l : MxLaw)', ''), (' (r : MxReset)', ''), (' (s : MxSim)', ''),
                      ('MxLaw', 'MxReset'), ('MxReset', 'MxSim'), ('MxSim', 'MxLaw'),
                      ('(l : MxLaw) (r : MxReset)', '(r : MxReset) (l : MxLaw)'),
                      ('(r : MxReset) (s : MxSim)', '(s : MxSim) (r : MxReset)'),
                      ('(p : GePort a)', '(x : Slab) (p : GePort x)'),
                      ('(w : WorldOS h a)', '(x : Slab) (w : WorldOS x a)')],
            'World': [('GePort a', 'GePort h'), ('WholeOS a', 'WholeOS h'), ('LmHost h', 'LmHost a'),
                      ('LmHost x', 'LmHost h'), ('LhReady x', 'LhReady a'), ('GePort y', 'GePort x'),
                      ('LvInstalled x y', 'LvInstalled y x'), ('KrBundle', 'KcBundle'), ('KcBundle', 'KrBundle'),
                      ('LwReset', 'LwFinish'), ('LwFoundation', 'LwReset'), (' (e : LwFinish)', ''),
                      ('WorldOS h a', 'WorldOS a h'), ('WorldOS h a', 'WorldOS h h')],
        }
        for job, source in WORLD.items():
            reason = {'Zen': 'wrong physical switch type', 'Yield': 'wrong physical guard type', 'Quest': 'wrong coherent cache type', 'Parade': 'wrong cache type', 'Orbit': 'wrong paging type', 'Nexus': 'wrong interleaving type', 'Host': 'wrong launcher application', 'Maple': 'wrong mapped type', 'World': 'wrong world type'}.get(
                job, 'wrong launcher argument ' + source.split()[1])
            self.check_job(job, COMMON)
            self.bind({'Zen': 'missing physical switch application', 'Yield': 'missing physical guard application', 'Quest': 'missing coherent cache application', 'Parade': 'missing cache application', 'Orbit': 'missing paging application', 'Nexus': 'missing interleaving application', 'Host': 'missing launcher proof', 'Maple': 'missing mapped application', 'World': 'missing world application'}.get(job, reason))
            for old, new in [('theorem', 'def'), *changes[job]]:
                with self.subTest(job=job, old=old):
                    self.check_job(job, COMMON + source.replace(old, new))
                    self.bind(reason)
            stale = COMMON.replace('LmHost (a : Slab) : Prop := Slab', 'LmHost (a : Slab) : Prop := GePort a')
            self.check_job(job, stale + source)
            self.bind('incompatible declaration LmHost')
            self.check_job(job, COMMON + source)

    def test_orbit_provenance(self):
        for left, right in [('Yield', 'Zen'), ('Zest', 'Zinc'), ('Zinc', 'Zenith'),
                            ('Quest', 'Yield'), ('Yonder', 'Yam'), ('Yawn', 'Yardstick'), ('Yule', 'Yale'),
                            ('Quiver', 'Query'), ('Query', 'Quorum'), ('Parade', 'Quest'),
                            ('Optic', 'Onset'), ('Nexus', 'Orbit'),
                            ('Pageant', 'Purge'), ('Orbit', 'Parade')]:
            self.check_job(left, COMMON + WORLD[right])
            self.check_job(right, COMMON + WORLD[left])
            self.bind({'Yield': 'missing physical guard application', 'Zest': 'wrong launcher argument zcLaw',
                       'Zinc': 'wrong launcher argument ziLaw', 'Quest': 'missing coherent cache application', 'Yonder': 'wrong launcher argument yjBoth',
                       'Yawn': 'wrong launcher argument ynLaw', 'Yule': 'wrong launcher argument yuLaw',
                       'Quiver': 'wrong launcher argument qvCert', 'Query': 'wrong launcher argument qyBuild',
                       'Parade': 'missing cache application',
                       'Nexus': 'missing interleaving application', 'Optic': 'wrong launcher argument oxCheck',
                       'Pageant': 'wrong launcher argument pgInspect', 'Orbit': 'missing paging application'}[left])
            for job in (left, right):
                self.check_job(job, COMMON + WORLD[job])

    def test_mapped_stale(self):
        for job, pred in [('Zen', 'YieldOS (h s : Slab)'), ('Zen', 'ZenOS (h s : Slab)'),
                          ('Zest', 'ZcLaw'), ('Zen', 'ZcLaw'),
                          ('Zinc', 'ZiLaw'), ('Zen', 'ZiLaw'),
                          ('Zenith', 'ZeLaw'), ('Zen', 'ZeLaw'),
                          ('Yield', 'GePort (a : Slab)'), ('Yield', 'FlBook (a : Slab)'),
                          ('Yield', 'QuestOS (h s : Slab)'), ('Yield', 'YieldOS (h s : Slab)'),
                          ('Yonder', 'YjBoth'), ('Yield', 'YjBoth'),
                          ('Yam', 'YmLaw'), ('Yield', 'YmLaw'),
                          ('Yawn', 'YnLaw'), ('Yield', 'YnLaw'),
                          ('Yardstick', 'YpLaw'), ('Yield', 'YpLaw'),
                          ('Yule', 'YuLaw'), ('Yield', 'YuLaw'),
                          ('Yale', 'YvWeave'), ('Yield', 'YvWeave'),
                          ('Quiver', 'QvCert'), ('Query', 'QyBuild'), ('Quorum', 'QcCut'),
                          ('Quest', 'QvCert'), ('Quest', 'QyBuild'), ('Quest', 'QcCut'),
                          ('Quest', 'ParadeOS (h s : Slab)'), ('Quest', 'QuestOS (h s : Slab)'),
                          ('Pageant', 'PgInspect'), ('Purge', 'PqFlush'),
                          ('Parade', 'PgInspect'), ('Parade', 'PqFlush'),
                          ('Parade', 'GePort (a : Slab)'), ('Parade', 'WzLeaf (a : Slab)'),
                          ('Parade', 'OrbitOS (h s : Slab)'), ('Parade', 'ParadeOS (h s : Slab)'),
                          ('Optic', 'OxCheck'), ('Onset', 'OiInstall'),
                          ('Orbit', 'OxCheck'), ('Orbit', 'OiInstall'), ('Orbit', 'GePort (a : Slab)'),
                          ('Orbit', 'NexusOS (h s : Slab)'), ('Orbit', 'OrbitOS (h s : Slab)'),
                          ('Node', 'NxDispatch'), ('Nexus', 'NxDispatch'),
                          ('Nexus', 'MappedOS (h a : Slab)'), ('Nexus', 'NexusOS (h s : Slab)'),
                          ('March', 'MxLaw'), ('Mast', 'MxReset'), ('Muse', 'MxSim'),
                          ('Maple', 'MappedOS (h a : Slab)'), ('Maple', 'WorldOS (h a : Slab)')]:
            stale = COMMON.replace(pred + ' : Prop := Slab', pred + ' : Prop := KrBundle')
            self.check_job(job, stale + WORLD[job])
            self.bind('incompatible declaration ' + pred.split()[0])
            self.check_job(job, COMMON + WORLD[job])
            source = WORLD[job]
            self.check_job('Provider0', COMMON + source.replace(':= ftId', ':= sites0') + PROVIDERS['Provider0'])
            self.bind('incompatible declaration ' + source.split()[1])
            self.check_job('Provider0', COMMON + PROVIDERS['Provider0'])

    def test_port_inputs(self):
        for arg, pred in [('port', 'GePort'), ('grammar', 'VrExtent'), ('callers', 'JxViews')]:
            body = self.os.replace(f'  ({arg} : {pred} {TREE})', '')
            body = body.replace(f' {arg}\n', ' ftId\n').replace(f' {arg} ', ' ftId ')
            self.check_job('Whole', COMMON + PORT + JOIN + body)
            self.bind('wrong OS application type')

    def test_jewels(self):
        shapes = [job + '.shape' for job in JOBS]
        cmd = BIND
        self.command(*cmd, *shapes, shapes[-1], reject='unit count')
        (self.path / 'Empty.shape').touch()
        self.command(*cmd, *shapes, 'Empty.shape', reject='empty trailing job')
        self.command(*cmd, 'Empty.shape', *shapes, reject='empty job before CheckedKernel')
        for i in UNITS:
            job = f'Jewel{i}'
            source = JEWELS[job]
            other = 1 if not i else 0
            with self.subTest(unit=i):
                self.command(*cmd, *(s for s in shapes if s != job + '.shape'),
                             reject='incomplete kernel' if job == JOBS[-1] else 'expected ' + job)
                self.check_job(job, COMMON + source.split('theorem')[0])
                self.bind(f'missing caller provider {i}')
                self.check_job(job, COMMON + source.replace(f'JxSlot{i}', f'JxSlot{other}'))
                self.bind(f'wrong caller provider {i}')
                self.check_job(job, COMMON + f'def imBlock{other} : Slab := ftId\n' +
                               source.replace(f'JxSlot{i} imBlock{i}', f'JxSlot{i} imBlock{other}'))
                self.bind(f'wrong caller provider {i}')
                self.check_job(job, COMMON + source.replace(':= ftId', ':= sites0', 1))
                self.bind(f'incompatible declaration imBlock{i}')
                self.check_job(job, COMMON + source)
        self.bind()

    def test_jade(self):
        self.check_job('Jade', COMMON)
        self.bind('missing caller proof')
        for old, new in [('JxViews', 'VrExtent'), ('slabPair u0 u1', 'slabPair u1 u0'),
                         ('JxSlot0 u0)\n  (v1 : JxSlot1 u1', 'JxSlot1 u1)\n  (v1 : JxSlot0 u0')]:
            self.check_job('Jade', COMMON + JADE.replace(old, new))
            self.bind('wrong caller application')
        for i in UNITS:
            for replacement in ('', f'  (v{i} : JxSlot{i} ftId)'):
                body = JADE.replace(f'  (v{i} : JxSlot{i} u{i})', replacement).replace(':= v0', ':= ftId')
                self.check_job('Jade', COMMON + body)
                self.bind('wrong caller application')

    def test_routes(self):
        for job in ('Routes', 'Jetway'):
            i = JOBS.index(job)
            duplicate = JOBS[:i+1] + JOBS[i:]
            self.command(*BIND,
                         *(j + '.shape' for j in duplicate), reject='expected ' + JOBS[i+1])
            source = FUNCTIONS[job]
            self.check_job(job, COMMON.replace('jmAll : Slab := ftId', 'jmAll : Slab := (ftId Slab ftId)') + source)
            self.bind('incompatible declaration jmAll')
            for target in ('ftId jmAll', 'jmAll ftId'):
                self.check_job(job, COMMON + source.replace('jmAll jmAll', target))
                self.bind('wrong kernel type ' + ('jvCovered' if job == 'Routes' else 'installedJetway'))
            self.check_job(job, COMMON + source)
        self.check_job('Routes', COMMON + FUNCTIONS['Routes'].replace('jvCovered :', 'jvCovered (a : Slab) :'))
        self.bind('wrong kernel type jvCovered')

    def test_keep_jobs(self):
        i = JOBS.index('Kestrel')
        for middle, expected in [
            (('Keep', 'Kestrel', 'Bridge'), 'Kestrel'),
            (('Kestrel', 'Bridge', 'Keep'), 'Keep'),
            (('Kestrel', 'Kestrel', 'Keep', 'Bridge'), 'Keep'),
            (('Kestrel', 'Keep', 'Keep', 'Bridge'), 'Bridge'),
        ]:
            with self.subTest(middle=middle):
                jobs = JOBS[:i] + middle + JOBS[i+3:]
                self.command(*BIND,
                             *(j + '.shape' for j in jobs), reject='expected ' + expected)

    def test_keep(self):
        stale = COMMON.replace('KcBundle : Prop := Slab', 'KcBundle : Prop := JvRoute jmAll jmAll')
        for job in ('Kestrel', 'Keep'):
            self.check_job(job, stale + FUNCTIONS[job])
            self.bind('incompatible declaration KcBundle')
            self.check_job(job, COMMON + FUNCTIONS[job])
        source = FUNCTIONS['Kestrel']
        for mutation in (source.replace('theorem', 'def'), source.replace('KcBundle', 'KrBundle'),
                         source.replace('kcBundle :', 'kcBundle (a : Slab) :')):
            self.check_job('Kestrel', COMMON + mutation)
            self.bind('wrong kernel type kcBundle')
        self.check_job('Kestrel', COMMON + source)
        source = FUNCTIONS['Keep']
        for pred in ('GePort', 'HqInstalled', 'QjInstalled', 'KcInstalled'):
            self.check_job('Keep', COMMON + source.replace(pred + ' a', pred + ' ftId'))
            self.bind('wrong kernel type installedKeep')
        self.check_job('Keep', COMMON + source.replace('HqInstalled a) (x : QjInstalled a',
                                                      'QjInstalled a) (x : HqInstalled a'))
        self.bind('wrong kernel type installedKeep')

    def test_kite_jobs(self):
        i = JOBS.index('Kite')
        for middle, expected in [
            (('Routes', 'Jetway'), 'Kite'),
            (('Routes', 'Kite', 'Kite', 'Jetway'), 'Jetway'),
            (('Kite', 'Routes', 'Jetway'), 'Routes'),
            (('Routes', 'Jetway', 'Kite'), 'Kite'),
            (('Jetway', 'Routes', 'Kite'), 'Routes'),
        ]:
            with self.subTest(middle=middle):
                jobs = JOBS[:i-1] + middle + JOBS[i+2:]
                self.command(*BIND,
                             *(j + '.shape' for j in jobs), reject='expected ' + expected)

    def test_kite(self):
        source = FUNCTIONS['Kite']
        stale = COMMON.replace('KrBundle : Prop := Slab', 'KrBundle : Prop := JvRoute jmAll jmAll')
        self.check_job('Kite', stale + source)
        self.bind('incompatible declaration KrBundle')
        for mutation in (source.replace('theorem', 'def'), source.replace('KrBundle', 'Slab'),
                         source.replace('krBundle :', 'krBundle (a : Slab) :')):
            self.check_job('Kite', COMMON + mutation)
            self.bind('wrong kernel type krBundle')
        self.check_job('Kite', COMMON + source)
        self.check_job('Whole', COMMON + source.replace(':= ftId', ':= ftId Slab ftId') + self.whole)
        self.bind('incompatible declaration krBundle')

    def test_jetway(self):
        source = FUNCTIONS['Jetway']
        self.check_job('Jetway', COMMON + source.replace('(z : JvRoute jmAll jmAll) (q : KrBundle)',
                                                         '(q : KrBundle) (z : JvRoute jmAll jmAll)'))
        self.bind('wrong kernel type installedJetway')
        for pred in ('GePort', 'WzLeaf', 'VrInstalled', 'JxInstalled', 'JwInstalled'):
            self.check_job('Jetway', COMMON + source.replace(pred + ' a', pred + ' ftId'))
            self.bind('wrong kernel type installedJetway')
        self.check_job('Jetway', COMMON + source.replace('VrInstalled a) (y : JxInstalled a',
                                                         'JxInstalled a) (y : VrInstalled a'))
        self.bind('wrong kernel type installedJetway')

    def test_jet(self):
        source = FUNCTIONS['Jet']
        for pred in ('GePort', 'EwInstalled', 'JxViews', 'VrInstalled', 'HqInstalled', 'QjInstalled', 'JxInstalled'):
            self.check_job('Jet', COMMON + source.replace(pred + ' a', pred + ' ftId'))
            self.bind('wrong kernel type installedJet')
        self.check_job('Jet', COMMON + source.replace('JxViews', 'ftTmp').replace('VrInstalled', 'JxViews').replace('ftTmp', 'VrInstalled'))
        self.bind('wrong kernel type installedJet')

    def test_receipts(self):
        for suffix, i, pred in TICKETS:
            job = f'Receipt{suffix}'
            source = RECEIPTS[job]
            other, wrong = (5254, 'DjMasks') if i == 402 else (402, 'WzHeap')
            self.command(*BIND,
                         *(j + '.shape' for j in JOBS if j != job), reject='expected ' + job)
            self.check_job(job, COMMON + source.split('theorem')[0])
            self.bind(f'missing receipt {suffix}')
            self.check_job(job, COMMON + f'def imBlock{other} : Slab := ftId\n' +
                           source.replace(f'{pred} imBlock{i}', f'{pred} imBlock{other}'))
            self.bind(f'wrong receipt {suffix}')
            self.check_job(job, COMMON + source.replace(pred, wrong))
            self.bind(f'wrong receipt {suffix}')
            self.check_job(job, COMMON + source)

    def test_stale_receipt_slabs(self):
        # The old shared slab and its former successor are not interchangeable
        # with the new owner, even when their Slab values are convertible.
        for suffix, pred, stale in (('102125', 'WzRam', 101916), ('102125Tail', 'WzTail', 101916),
                                    ('102125Tail', 'WzTail', 102380)):
            with self.subTest(suffix=suffix, stale=stale):
                job = 'Receipt' + suffix
                source = RECEIPTS[job].replace(f'{pred} imBlock102125', f'{pred} imBlock{stale}')
                self.check_job(job, COMMON + f'def imBlock{stale} : Slab := ftId\n' + source)
                self.bind('wrong receipt ' + suffix)
                self.check_job(job, COMMON + RECEIPTS[job])

    def test_tail_next_slab(self):
        job = 'Receipt102125Tail'
        source = RECEIPTS[job].replace('WzTail imBlock102125', 'WzTail imBlock102589')
        self.check_job(job, COMMON + 'def imBlock102589 : Slab := ftId\n' + source)
        self.bind('wrong receipt 102125Tail')

    def test_shore(self):
        self.command(*BIND,
                     *(j + '.shape' for j in JOBS if j != 'Shore'), reject='expected Shore')
        self.check_job('Shore', COMMON)
        self.bind('missing dock')
        for old, new in [('SlabHas u1 ', 'SlabHas u0 '), ('WzLeaf', 'FlBook'),
                         ('slabPair u0 u1', 'slabPair u1 u0'),
                         ('slabPair u102125 u102589', 'slabPair u102589 u102125'),
                         ('WzRam u102125', 'WzCall u102125'),
                         ('WzTail u102125', 'WzTail u102589'),
                         ('WzHeap u402) (m : DjMasks u5254', 'DjMasks u5254) (m : WzHeap u402')]:
            self.check_job('Shore', COMMON + SHORE.replace(old, new))
            self.bind('wrong window application')
        for v, (_, i, pred) in zip('hrmedaz', TICKETS, strict=True):
            for replacement in ('', f' ({v} : {pred} u1)'):
                self.check_job('Shore', COMMON + SHORE.replace(f' ({v} : {pred} u{i})', replacement))
                self.bind('wrong window application')

    def test_windows(self):
        for i, pred in WINDOWS.items():
            job = f'Provider{i}'
            source = PROVIDERS[job]
            self.check_job(job, COMMON + source.replace(f'{pred} imBlock{i}', f'{pred} ftId'))
            self.bind(f'wrong window {i}')
            self.check_job(job, COMMON + source.split('theorem ewPort')[0])
            self.bind(f'missing window {i}')
            self.check_job(job, COMMON + source)

    def test_physical_provider(self):
        for source in [SECOND.replace('theorem vrBlock1', 'theorem ftOther'),
                       SECOND.replace('VrSlot1', 'VrSlot0'),
                       SECOND.replace('VrSlot1 imBlock1', 'VrSlot1 ftId')]:
            self.check_job('Provider1', COMMON + source)
            self.bind('wrong physical provider 1')

    def test_syntax(self):
        self.check_job('Syntax', COMMON)
        self.bind('missing physical proof')
        for source in [SYNTAX.replace('  (v1 : VrSlot1 u1)', ''),
                       SYNTAX.replace('VrSlot0 u0', 'VrSlot1 u1').replace('v1 : VrSlot1 u1', 'v1 : VrSlot0 u0'),
                       SYNTAX.replace('VrSlot1 u1', 'VrSlot1 u0'),
                       SYNTAX.replace('slabPair u0 u1', 'slabPair u1 u0')]:
            self.check_job('Syntax', COMMON + source)
            self.bind('wrong decoder application')

    def test_limit(self):
        self.command(*BIND,
                     *(job + '.shape' for job in JOBS if job != 'Limit'), reject='expected Limit')
        self.check_job('Limit', COMMON)
        self.bind('missing installedLimit')
        source = FUNCTIONS['Limit'].replace(' (w : PjLeaf a)', '')
        self.check_job('Limit', COMMON + source)
        self.bind('wrong kernel type installedLimit')

    def test_bare(self):
        self.check_job('Bare', COMMON + FUNCTIONS['Bare'].replace(' (w : VrExtent a)', ''))
        self.bind('wrong kernel type installedPure')
        self.check_job('Bare', COMMON)
        self.bind('missing installedPure')

    def test_atlas(self):
        self.check_job('Atlas', COMMON)
        self.bind('missing windows')
        for old, new in [
            (' (r : FlRaw u402)', ''),
            ('FlRaw u402', 'FlRaw u862'),
            (' (f : FlFill u6154)', ''),
            ('FlFill u6154', 'FlWalk u6154'),
            ('FlWalk u5688', 'FlWalk u7542'),
            ('TpPages u7542', 'TpPages u8016'),
            ('EwBoot u862', 'EwBoot u1'),
            (' (o : BnOk u8016)', ''),
            ('SlabHas u1 ', 'SlabHas u0 '),
            ('  (m1 : SlabHas u1 sites1 octets1)', ''),
            ('slabPair u0 u1', 'slabPair u1 u0'),
            ('FlBook', 'VrExtent'),
        ]:
            with self.subTest(old=old):
                self.check_job('Atlas', COMMON + ATLAS.replace(old, new))
                self.bind('wrong window application')

    def test_bytes(self):
        self.check_job('Bytes', COMMON)
        self.bind('missing installedBytes')
        for arg in ('w : BnLeaf a', 'x : PjInstalled a', 'y : WdInstalled a'):
            for replacement in ('', ' (' + arg[:-1] + 'ftId)'):
                source = FUNCTIONS['Bytes'].replace(f' ({arg})', replacement)
                self.check_job('Bytes', COMMON + source)
                self.bind('wrong kernel type installedBytes')

    def test_chart_trail_fleet_flight(self):
        for job, arg, name, extra, result in PIECES[7:]:
            self.command(*BIND,
                         *(j + '.shape' for j in JOBS if j != job), reject='expected ' + job)
            self.check_job(job, COMMON + FUNCTIONS[job].replace(name, 'ftOther'))
            self.bind('missing ' + name)
            for v, ty in zip('wxyzq', extra.split(' -> ')[:-1]):
                for replacement in ('', f' ({v} : {"GePort" if ty == "VrExtent a" else "VrExtent"} a)'):
                    source = FUNCTIONS[job].replace(f' ({v} : {ty})', replacement)
                    self.check_job(job, COMMON + source)
                    self.bind('wrong kernel type ' + name)
            self.check_job(job, COMMON + FUNCTIONS[job])
            # An identically typed global cannot replace the local argument.
            impostor = FUNCTIONS[job].replace(name, 'ftOther')
            spine = 'guard chart trail fleet flight crate dock draw wash spring bend brook bay wave hoist quartz jet links law way keys keep bridge'
            body = self.os.replace(spine, ' '.join('ftOther' if word == arg else word for word in spine.split()))
            self.check_job('Whole', COMMON + PORT + JOIN + impostor + body)
            self.bind('wrong OS application spine')
            binder = next(line for line in DOMAINS.splitlines() if f'({arg} :' in line)
            self.check_job('Whole', COMMON + PORT + JOIN + impostor + body.replace(binder, ''))
            self.bind('wrong OS application type')
            self.check_job('Whole', COMMON + self.whole)

    def test_bay_chain_domains(self):
        for job, left, right, result in [
            ('Bend', 'GePort', 'WzLeaf', 'BeInstalled'),
            ('Brook', 'WzLeaf', 'BeInstalled', 'BgInstalled'),
            ('Bay', 'XqInstalled', 'BgInstalled', 'ByInstalled'),
            ('Wave', 'ByInstalled', 'DrInstalled', 'WvInstalled'),
        ]:
            source = FUNCTIONS[job]
            for pred in (left, right, result):
                with self.subTest(job=job, identity=pred):
                    self.check_job(job, COMMON + source.replace(pred + ' a', pred + ' ftId'))
                    self.bind('wrong kernel type installed' + job)
            swapped = source.replace(left, 'ftTmp').replace(right, left).replace('ftTmp', right)
            self.check_job(job, COMMON + swapped)
            self.bind('wrong kernel type installed' + job)
            if job == 'Wave':
                self.check_job(job, COMMON + source.replace('ByInstalled', 'XqInstalled'))
                self.bind('wrong kernel type installedWave')
            self.check_job(job, COMMON + source)

    def test_hoist_domains(self):
        for old, new in [('VrExtent a) (x : VrInstalled a', 'VrInstalled a) (x : VrExtent a'),
                         ('VrInstalled a) (y : WvInstalled a', 'WvInstalled a) (y : VrInstalled a'),
                         ('WvInstalled a', 'WvInstalled ftId'),
                         ('HqInstalled a', 'HqInstalled ftId')]:
            with self.subTest(old=old):
                self.check_job('Hoist', COMMON + FUNCTIONS['Hoist'].replace(old, new))
                self.bind('wrong kernel type installedHoist')

    def test_quartz_domains(self):
        for old, new in [('HqInstalled a', 'WvInstalled a'),
                         ('HqInstalled a', 'HqInstalled ftId'),
                         ('QjInstalled a', 'QjInstalled ftId')]:
            with self.subTest(old=old, new=new):
                self.check_job('Quartz', COMMON + FUNCTIONS['Quartz'].replace(old, new))
                self.bind('wrong kernel type installedQuartz')

    def test_missing_inputs(self):
        body = self.os.replace(f'  (cuts : WzLeaf {TREE})', '').replace('book cuts grammar', 'book port grammar')
        self.check_job('Whole', COMMON + PORT + JOIN + body)
        self.bind('wrong OS application type')
        for binder, replacement in [(f'  (book : FlBook {TREE})', 'book cuts grammar'),
                                    (next(line for line in DOMAINS.splitlines() if '(guard :' in line), 'range guard')]:
            # Supply a convertible term instead of binding the required argument.
            body = self.os.replace(binder, '')
            if replacement == 'book cuts grammar':
                body = body.replace(replacement, 'port cuts grammar')
            else:
                body = body.replace(replacement, 'range (fun (a : Slab) (p : GePort a) '
                                    '(b : BnLeaf a) (x : PjInstalled a) (y : WdInstalled a) => p)')
            self.check_job('Whole', COMMON + PORT + JOIN + body)
            self.bind('wrong OS application type')

    def test_join(self):
        for old, new, reason in [
            ('way keys keep', 'way law keep', 'wrong OS application spine'),
            ('keys : KcBundle', 'keys : KrBundle', 'wrong OS type'),
            ('keys : KcBundle', 'keys : KrBundle', 'wrong OS application type'),
            ('KcBundle -> KcInstalled a', 'KcBundle -> KcInstalled ftId', 'wrong OS type'),
            ('KcBundle -> KcInstalled a', 'KcBundle -> KcInstalled ftId', 'wrong OS application type'),
            ('links law way', 'law links way', 'wrong OS application spine'),
            ('links law way', 'links links way', 'wrong OS application spine'),
            ('law : KrBundle', 'law : Slab', 'wrong OS type'),
            ('law : KrBundle', 'law : Slab', 'wrong OS application type'),
            ('JvRoute jmAll jmAll -> KrBundle', 'KrBundle -> JvRoute jmAll jmAll', 'wrong OS application type'),
            ('KrBundle -> JwInstalled', 'Slab -> JwInstalled', 'wrong OS type'),
            ('jet links law way', 'jet callers law way', 'wrong OS application spine'),
            ('links : JvRoute jmAll jmAll', 'links : JvRoute jmAll ftId', 'wrong OS type'),
            ('links : JvRoute jmAll jmAll', 'links : JvRoute ftId jmAll', 'wrong OS application type'),
            ('JxInstalled a -> JvRoute jmAll jmAll', 'JxInstalled a -> JvRoute jmAll ftId', 'wrong OS application type'),
            ('JwInstalled a', 'JwInstalled ftId', 'wrong OS type'),
            ('grammar callers', 'callers grammar', 'wrong OS application spine'),
            ('callers : JxViews', 'callers : VrExtent', 'wrong OS application type'),
            ('j : JxViews a', 'j : JxViews ftId', 'wrong OS type'),
            ('JxViews a -> VrInstalled a', 'VrInstalled a -> JxViews a', 'wrong OS application type'),
            ('JxInstalled a', 'JxInstalled ftId', 'wrong OS type'),
            ('JxInstalled a', 'JxInstalled ftId', 'wrong OS application type'),
            ('book cuts', 'cuts book', 'wrong OS application spine'),
            ('cuts grammar', 'grammar cuts', 'wrong OS application spine'),
            ('cuts : WzLeaf', 'cuts : FlBook', 'wrong OS application type'),
            ('c : WzLeaf a', 'c : WzLeaf ftId', 'wrong OS type'),
            ('crate dock', 'crate (fun (a : Slab) (p : GePort a) (x : DjLeaf a) (y : TpLeaf a) (z : DjPrepared a) => dock a p y x z)', 'wrong OS application spine'),
            ('dock draw', 'dock (fun (a : Slab) (p : GePort a) (x : DjInstalled a) (y : FbInstalled a) => draw a p y x)', 'wrong OS application spine'),
            ('fleet flight', 'fleet (fun (a : Slab) (p : GePort a) (x : FlInstalled a) (y : TrInstalled a) => flight a p y x)', 'wrong OS application spine'),
            ('flight crate dock draw wash spring bend brook bay wave hoist quartz jet links law way keys keep bridge', 'flight crate dock draw wash spring bend brook bay wave hoist quartz jet links law way keys keep (fun (a : Slab) (p : GePort a) (x : EfStarted a) (y : WdInstalled a) => bridge a p y x)', 'wrong OS application spine'),
            ('chart trail', 'trail chart', 'wrong OS application spine'),
            ('guard chart', 'guard guard', 'wrong OS application spine'),
            ('book cuts grammar', 'grammar cuts book', 'wrong OS application spine'),
            ('book cuts grammar', 'port cuts grammar', 'wrong OS application spine'),
            ('book cuts grammar', 'book cuts port', 'wrong OS application spine'),
            ('dispatch bare', 'dispatch dispatch', 'wrong OS application spine'),
            ('bare range', 'bare bare', 'wrong OS application spine'),
            ('range guard', 'range (fun (a : Slab) (p : GePort a) (b : BnLeaf a) (x : PjInstalled a) (y : WdInstalled a) => guard a p b y x)', 'wrong OS application spine'),
            ('book : FlBook', 'book : VrExtent', 'wrong OS application type'),
            ('BnLeaf a', 'BnLeaf ftId', 'wrong OS application type'),
            ('kernel reset', 'reset kernel', 'wrong OS application spine'),
            ('wash spring', 'spring wash', 'wrong OS application spine'),
            ('wave hoist quartz jet links law way keys keep bridge', 'bridge hoist quartz jet links law way keys keep wave', 'wrong OS application spine'),
            ('wave hoist', 'wave (fun (a : Slab) (p : GePort a) (x : VrExtent a) (y : VrInstalled a) (z : WvInstalled a) => hoist a p y x z)', 'wrong OS application spine'),
            ('VrExtent a -> VrInstalled a -> WvInstalled a', 'VrInstalled a -> VrExtent a -> WvInstalled a', 'wrong OS application type'),
            ('quartz jet links law way keys keep bridge', 'spring jet links law way keys keep bridge', 'wrong OS application spine'),
            ('HqInstalled a -> QjInstalled a', 'WvInstalled a -> QjInstalled a', 'wrong OS application type'),
            ('HqInstalled a -> QjInstalled a', 'HqInstalled ftId -> QjInstalled a', 'wrong OS type'),
            ('QjInstalled a', 'QjInstalled ftId', 'wrong OS application type'),
            ('QjInstalled a', 'QjInstalled ftId', 'wrong OS type'),
            ('HqInstalled a', 'HqInstalled ftId', 'wrong OS application type'),
            ('HqInstalled a', 'HqInstalled ftId', 'wrong OS type'),
            ('wave hoist quartz jet links law way keys keep bridge', 'wave trail quartz jet links law way keys keep bridge', 'wrong OS application spine'),
            ('draw wash spring bend brook bay wave', 'wave wash spring bend brook bay draw', 'wrong OS application spine'),
            (' port\n    book', ' book\n    port', 'wrong OS application spine'),
            (f'port : GePort {TREE}', 'port : GePort ' + TREE.replace('u0 u1', 'u1 u0'), 'wrong OS application type'),
            (f'publishedOS {TREE}', 'publishedOS ' + TREE.replace('u0 u1', 'u1 u0'), 'wrong OS application spine'),
            ('entry : forall (a : Slab), GePort a', 'entry : forall (a : Slab), GePort ftId',
             'wrong OS application type'),
            ('w : FlBook a', 'w : FlBook ftId', 'wrong OS type'),
        ]:
            with self.subTest(old=old):
                source = (self.whole.replace(old, new) if reason == 'wrong OS type'
                          else PORT + JOIN + self.os.replace(old, new))
                self.check_job('Whole', COMMON + source)
                self.bind(reason)

    def test_function(self):
        self.check_job('Dispatch', COMMON + FUNCTIONS['Dispatch'].replace('EwInstalled a', 'EwInstalled ftId'))
        self.bind('wrong kernel type installedDispatch')
        self.check_job('Dispatch', COMMON)
        self.bind('missing installedDispatch')

    def test_drop_last(self):
        self.check_job('Shore', COMMON + SHORE.replace(' (z : WzTail u102125)', ''))
        self.bind('wrong window application')

    def test_swap_final_port(self):
        ports = '(a : WzRam u102125) (z : WzTail u102125)'
        swapped = '(z : WzTail u102125) (a : WzRam u102125)'
        self.check_job('Shore', COMMON + SHORE.replace(ports, swapped))
        self.bind('wrong window application')

    def test_missing_hoist(self):
        self.command(*BIND,
                     *(job + '.shape' for job in JOBS if job != 'Hoist'), reject='expected Hoist')

    def test_missing_job(self):
        self.command(*BIND,
                     *(job + '.shape' for job in JOBS if job != 'Start'), reject='expected Start')

    def check_job(self, job, source):
        (self.path / f'{job}.form').write_text(source)
        terms = f'{job}.terms'
        log = self.command(ROOT / 'form', '--proof-frame', f'{job}.form', terms)
        (self.path / f'{job}.log').write_text(log)
        frame = (self.path / terms).read_bytes()
        count = int.from_bytes(frame[:8], 'little')
        self.assertEqual(len(frame), 8 + 16 * count)
        dump = self.command('od', '-An', '-v', '-w16', '-j8', '-tu8', terms)
        self.decoder = ('awk', '-v', f'job={job}', '-v', f'count={count}',
                        '-f', ACCESS / 'Frame.awk', f'{job}.log', '-')
        self.dump = dump
        (self.path / f'{job}.shape').write_text(self.command(*self.decoder, data=dump))

    def bind(self, reject=None):
        return self.command(*BIND,
                            *(job + '.shape' for job in JOBS), reject=reject)

    def test_invalid_actions(self):
        for label, action in [('depth', '4 0'), ('local', '1 1'), ('global', '2 1')]:
            with self.subTest(label=label):
                changed = action + '\n' + self.dump.split('\n', 1)[1]
                self.command(*self.decoder, data=changed, reject='invalid frame at -:1')

    def test_provider(self):
        for source, reason in [
            (SECOND.replace('theorem', 'def'), 'wrong proof argument imPort1'),
            (SECOND.replace('Has imBlock1', 'Has ftId'), 'wrong proof argument imPort1'),
            (SECOND.replace('sites1', 'sites0'), 'wrong proof argument imPort1'),
            (SECOND.split('theorem')[0], 'missing provider 1'),
        ]:
            with self.subTest(source=source):
                self.check_job('Provider1', COMMON + source)
                self.bind(reason)

    def test_missing_closure(self):
        self.command(*BIND,
                     *(job + '.shape' for job in JOBS[:-1]), reject='incomplete kernel')

    def test_wrong_domain(self):
        port = PORT.replace('SlabHas u1 ', 'SlabHas u0 ')
        apply = self.apply.replace('SlabHas u1 ', 'SlabHas u0 ')
        self.check_job('InstalledPort', COMMON + port)
        self.check_job('Admission', COMMON + KERNEL + port + apply)
        self.bind('wrong port type')

    def test_stale_context(self):
        changed = COMMON.replace('sites1 : Slab := ftId', 'sites1 : Slab := sites0')
        self.check_job('Provider1', changed + SECOND)
        self.bind('incompatible declaration sites1')

    def test_wrong_binder(self):
        wrong = self.apply.replace('admittedPort u0 u1', 'admittedPort u0 u0')
        self.check_job('Admission', COMMON + KERNEL + PORT + wrong)
        self.bind('wrong application spine')

    def test_substituted_reset(self):
        wrong = self.tables.replace('admittedPort u0 u1', 'admittedPort u1 u1')
        self.check_job('Tables', COMMON + RESET + PORT + wrong)
        self.bind('wrong application spine installedTables')

    def test_reset_port_identity(self):
        self.check_job('Tables', COMMON + RESET + PORT.replace(':= m0', ':= m1') + self.tables)
        self.bind('incompatible declaration admittedPort')

    def test_stale_theorem(self):
        self.check_job('InstalledPort', COMMON + PORT.replace(':= m0', ':= m1'))
        self.bind('incompatible declaration admittedPort')


if __name__ == '__main__':
    unittest.main()
