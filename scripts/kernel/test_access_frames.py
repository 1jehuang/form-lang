"""Exercise the checked six-leaf applications without building a guest."""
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
def slabPair (a b : Slab) : Slab := a
def GePort (a : Slab) : Prop := Slab
def WholeKernel (a : Slab) : Prop := Slab
def GeFirst (a s o : Slab) : Prop := Slab
def SlabHas (a s o : Slab) : Prop := Slab
'''
UNITS = (0, 1, 862, 5643, 7494, 7963)
WINDOWS = {862: 'EwBoot', 5643: 'PjSection', 7494: 'BnPages', 7963: 'BnOk'}
for i in UNITS:
    COMMON += f'def VrSlot{i} (a : Slab) : Prop := Slab\n'
    COMMON += f'def sites{i} : Slab := ftId\ndef octets{i} : Slab := ftId\n'
for pred in (*WINDOWS.values(), 'RxPrepared', 'EfStarted', 'EwInstalled', 'WdInstalled', 'VrExtent', 'VrInstalled', 'BnBook', 'PjLeaf', 'PjInstalled', 'BnLeaf', 'BtInstalled', 'WholeOS'):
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
)
FUNCTIONS = {}
DOMAINS = ''
for job, arg, name, extra, result in PIECES:
    domain = f'forall (a : Slab), GePort a -> {extra}{result} a'
    DOMAINS += f'  ({arg} : {domain})\n'
    more = ''.join(f' ({v} : {ty})' for v, ty in zip('wxy', extra.split(' -> ')[:-1]))
    FUNCTIONS[job] = f'theorem {name} (a : Slab) (p : GePort a){more} : {result} a := p\n'
KERNEL = FUNCTIONS['CheckedKernel']
RESET = FUNCTIONS['Tables']
TREE = '(slabPair (slabPair (slabPair u0 u1) u862) (slabPair (slabPair u5643 u7494) u7963))'
INPUTS = '(u0 u1 u862 u5643 u7494 u7963 : Slab)\n'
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
SECOND = PROVIDERS['Provider1']
PORT = f'theorem admittedPort {INPUTS}  : GePort {TREE} := m0\n'
ATLAS = (f'theorem admittedWindows {INPUTS}'
        '  (b : EwBoot u862) (t : PjSection u5643) (p : BnPages u7494) (o : BnOk u7963)\n'
        f'  : BnBook {TREE} := b\n')
JOIN = ('theorem publishedOS (a : Slab) (p : GePort a) (w : BnBook a) (g : VrExtent a)\n'
        f'{DOMAINS}  : WholeOS a := w\n')
JOBS = ('CheckedKernel', 'InstalledPort', 'Admission', 'Tables',
        *tuple(FUNCTIONS)[2:], 'Syntax', 'Atlas', 'Whole', *PROVIDERS)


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

        def generate(mode):
            text = self.command('awk', '-v', f'apply={mode}', '-f', ACCESS / 'Install.awk', 'units')
            return ''.join(line for line in text.splitlines(True) if not line.startswith('import '))

        self.apply = generate('1')
        self.tables = generate('reset')
        self.os = generate('os')
        self.whole = PORT + JOIN + self.os
        bodies = {**FUNCTIONS, 'InstalledPort': PORT, 'Admission': KERNEL + PORT + self.apply,
                  'Tables': RESET + PORT + self.tables, 'Syntax': SYNTAX, 'Atlas': ATLAS, 'Whole': self.whole, **PROVIDERS}
        for job in JOBS:
            self.check_job(job, COMMON + bodies[job])
        args = (' @imBlock0 * @imBlock1 * @imBlock862 * @imBlock5643 * @imBlock7494 * @imBlock7963 *'
                ' @guFirst * @imPort1 * @imPort862 * @imPort5643 * @imPort7494 * @imPort7963 *')
        extra = ' @admittedWindows' + args + ' @ewPort862 * @ewPort5643 * @ewPort7494 * @ewPort7963 * *'
        extra += ' @admittedSyntax' + ''.join(f' @imBlock{i} *' for i in UNITS)
        extra += ''.join(f' @vrBlock{i} *' for i in UNITS) + ' *'
        extra += ''.join(f' @{piece[2]} *' for piece in PIECES)
        root = (' @slabPair @slabPair @slabPair @imBlock0 * @imBlock1 * * @imBlock862 * *'
                ' @slabPair @slabPair @imBlock5643 * @imBlock7494 * * @imBlock7963 * * *\n')
        self.assertEqual(self.bind(), '@installedImage' + args + ' : @WholeKernel' + root +
                         '@installedTables' + args + ' : @RxPrepared' + root +
                         '@installedOS' + args + extra + ' : @WholeOS' + root)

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
        self.command('awk', '-f', ACCESS / 'Bind.awk', 'units',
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
            ('PjSection u5643', 'PjSection u7494'),
            ('EwBoot u862', 'EwBoot u1'),
            (' (o : BnOk u7963)', ''),
            ('SlabHas u1', 'SlabHas u0'),
            ('  (m1 : SlabHas u1 sites1 octets1)', ''),
            ('slabPair u0 u1', 'slabPair u1 u0'),
            ('BnBook', 'VrExtent'),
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

    def test_missing_inputs(self):
        for binder, replacement in [(f'  (book : BnBook {TREE})', 'book grammar'),
                                    (DOMAINS.splitlines()[-1], 'range guard')]:
            # Supply a convertible term instead of binding the required argument.
            body = self.os.replace(binder, '')
            if replacement == 'book grammar':
                body = body.replace(replacement, 'm0 grammar')
            else:
                body = body.replace(replacement, 'range (fun (a : Slab) (p : GePort a) '
                                    '(b : BnLeaf a) (x : PjInstalled a) (y : WdInstalled a) => p)')
            self.check_job('Whole', COMMON + PORT + JOIN + body)
            self.bind('wrong OS application type')

    def test_join(self):
        for old, new, reason in [
            ('book grammar', 'grammar book', 'wrong OS application spine'),
            ('book grammar', 'm0 grammar', 'wrong OS application spine'),
            ('book grammar', 'book m0', 'wrong OS application spine'),
            ('dispatch bare', 'dispatch dispatch', 'wrong OS application spine'),
            ('bare range', 'bare bare', 'wrong OS application spine'),
            ('range guard', 'range (fun (a : Slab) (p : GePort a) (b : BnLeaf a) (x : PjInstalled a) (y : WdInstalled a) => guard a p b y x)', 'wrong OS application spine'),
            ('book : BnBook', 'book : VrExtent', 'wrong OS application type'),
            ('BnLeaf a', 'BnLeaf ftId', 'wrong OS application type'),
            ('kernel reset', 'reset kernel', 'wrong OS application spine'),
            ('admittedPort u0 u1', 'admittedPort u1 u0', 'wrong OS application spine'),
            ('entry : forall (a : Slab), GePort a', 'entry : forall (a : Slab), GePort ftId',
             'wrong OS application type'),
            ('w : BnBook a', 'w : BnBook ftId', 'wrong OS type'),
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

    def test_missing_job(self):
        self.command('awk', '-f', ACCESS / 'Bind.awk', 'units',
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
        return self.command('awk', '-f', ACCESS / 'Bind.awk', 'units',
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
        self.command('awk', '-f', ACCESS / 'Bind.awk', 'units',
                     *(job + '.shape' for job in JOBS[:-1]), reject='incomplete kernel')

    def test_wrong_domain(self):
        port = PORT.replace('SlabHas u1', 'SlabHas u0')
        apply = self.apply.replace('SlabHas u1', 'SlabHas u0')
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
