"""Offline NativeBoot admission tests. Build and inspect, never execute the image."""
from hashlib import sha256
import os
from pathlib import Path
from struct import unpack_from
import subprocess
import tempfile
import unittest

if __package__:
    from . import handoff, test_workbench
else:
    import handoff
    import test_workbench

efi = handoff.efi
ROOT = handoff.HERE.parents[1]
BAD = {
    'NativeEntry': ('machine cli\nmachine cld', 'machine pause\nmachine cld', None),
    **{name: test_workbench.BAD[name] for name in handoff.MODULES[1:13]},
    'HandoffMap': ('if stride < 40', 'if stride < 32', 'nxMap'),
    'HandoffVideo': ('if size < 36', 'if size < 32', 'nxVideo'),
    'HandoffText': ('if ch == 65 goto g65', 'if ch == 64 goto g65', 'ntgGlyph'),
    'PointerAxis': ('width = high - low', 'width = low - high', 'npaScale'),
    'ConsoleKey': ('m = event & 8448', 'm = event & 256', 'nxKey'),
    'LegacyGate': ('s = s & 255', 's = s & 127', 'nlgSum_scan'),
    'PanelInk': ('if 640 < width', 'if 641 < width', 'nxBox'),
    'PanelNote': ('if 480 < n goto bad', 'if 481 < n goto bad', 'nxEdit'),
    'PciRegion': ('s = s & 255', 's = s & 127', 'xcSum_scan'),
    'PciPolicy': ('if val == 65535', 'if val == 65534', 'ppCommand'),
    'PciWindow': ('minimum = 16384', 'minimum = 8192', 'nwBase'),
    'NvmReset': ('if m < 63', 'if m < 62', 'nrInit'),
    'NvmStop': ('return 4603905', 'return 4587521', 'nzFinish'),
    'NvmAdmin': ('if 63 < slot', 'if 62 < slot', 'naBuild'),
    'NvmDoor': ('if stride < 4', 'if stride < 2', 'ndInit'),
    'NvmIo': ('if 2 < opcode', 'if 1 < opcode', 'nioBuild'),
    'HdaReset': ('if corb == rirb', 'if corb != rirb', 'hrInit'),
    'HdaLine': ('tag = stream << 4\nbase = cad', 'tag = stream << 3\nbase = cad', 'halVerb'),
    'HdaSamples': ('if capacity != 16384', 'if capacity != 8192', 'haFill'),
    'HdaPcm': ('if channels != 2', 'if channels != 1', 'hdFormat'),
    'HdaStream': ('oss = gcap >> 12', 'oss = gcap >> 11', 'hsInit'),
    'HdaRings': ('if depth != 256', 'if depth != 128', 'huSet'),
    'HdaRoute': ('a = entry >> 32', 'a = entry >> 31', 'hcrCad'),
    'BoardTime': ('stall = load64 boot 248', 'stall = load64 boot 240', 'btRate'),
    'BoardIndex': ('if 256 < n', 'if 257 < n', 'biSelect'),
    'BoardBar': ('if limit <= b', 'if limit < b', 'bbApart'),
    'BoardBind': ('xs = load64 p 24', 'xs = load64 p 16', 'bbManifest'),
    'BoardOwn': ('offset = offset + 4', 'offset = offset + 8', 'boSnapshot_copy'),
    'NvmStart': ('ticks = cap >> 24', 'ticks = cap >> 23', 'nbLimit'),
    'NvmTransport': ('if 4108 < offset', 'if 4112 < offset', 'ntRing'),
    'NvmOpen': ('call ntAdmin x 2 1 ns', 'call ntAdmin x 2 2 ns', 'noIdentify'),
    'NvmMedia': ('store64 r 2', 'store64 r 1', 'nmRequest'),
    'NvmClose': ('call ntAdmin x 6 0 0', 'call ntAdmin x 7 0 0', 'ncClose'),
    'AudioPort': ('if 1087 < offset', 'if 1088 < offset', 'apIo'),
    'AudioRing': ('local v rp wp\nv = load8 bar 77', 'local v rp wp\nv = load8 bar 76', 'arSend'),
    'AudioStream': ('if base < 128', 'if base < 96', 'asAccess'),
    'AudioPlay': ('left = 12', 'left = 11', 'ayWatch'),
    'AudioDevice': ('if v != 0x26688086', 'if v != 0x26698086', 'axDevice'),
    'NativeExit': ('if status != 0 goto stop', 'if status == 0 goto stop', 'nxRelinquish'),
    'NativePointer': ('store64 m absolute 144', 'store64 m absolute 136', 'nxPointer'),
    'MousePort': ('n = 65536', 'n = 0', 'mpWait'),
    'MouseSelect': ('slot = slot & 127', 'slot = slot & 255', 'msStep'),
    'MousePacket': ('raw = 256 - raw', 'raw = 128 - raw', 'mmAxis'),
    'NativePanel': ('if n == 53 goto bad', 'if n == 54 goto bad', 'nxLabel_scan'),
    'NativeNote': ('left = left - 48', 'left = left - 47', 'nxLines_row'),
    'NativePaint': ('if selected == i', 'if selected != i', 'nxTab'),
    'NativeLoop': ('v = status & 1', 'v = status & 2', 'nxPoll'),
    'NativePrompt': ('if key == 13 goto yes', 'if key == 81 goto yes', 'nxConfirm_wait'),
    'NativeMain': ('if base < endp', 'if endp < base', 'nxSurface'),
}


# Also change the reflected plan to match an unsafe executable change.
# Updating both sides of a flow check must not defeat the linked laws.
UNSAFE = (
    ('NativeLoop', 'if v != 1 goto static', 'if v != 0 goto static',
     'eq v (lit 0x1) (mpStart m', 'eq v (lit 0x0) (mpStart m', 'nxKeyboardGate'),
    ('NativeLoop', 'event & 0x2000', 'event & 0x1000',
     'eq (band event (lit 0x2000)) z', 'eq (band event (lit 0x1000)) z', 'nxAuxIsolation'),
    ('NativeLoop', 'event = load16 p 384', 'event = load16 p 386',
     'read16 (plus m (shl i (lit 0x1))) (lit 0x180)',
     'read16 (plus m (shl i (lit 0x1))) (lit 0x182)', 'nxReplayQueue'),
    ('MousePort', 'v = status & 194', 'v = status & 192',
     'band status (lit 0xc2)', 'band status (lit 0xc0)', 'mpReadyWindow'),
    ('MousePort', 'n = n - 1', 'n = n - 0',
     'let next := sat n (lit 0x1)', 'let next := sat n (lit 0x0)', 'mpReadyWindow'),
    ('MousePort', 'v = call mpWait m 0', 'v = call mpWait m 3',
     'mpWait m z (fun (standard', 'mpWait m (lit 0x3) (fun (standard', 'mpArmSequence'),
    ('MousePort', 'call nxAuxReport\nv = call mpWait m 250',
     'call nxAuxReport\nv = call mpWait m 254', 'mpWait m (lit 0xfa) (fun (ack3',
     'mpWait m (lit 0xfe) (fun (ack3', 'mpArmSequence'),
    ('MousePacket', 'top:\nreturn edge', 'top:\nreturn pos',
     'lt edge pos (ret edge) (ret pos)', 'lt edge pos (ret pos) (ret pos)', 'mmAxisBounds'),
    ('MousePacket', 'if down == old goto same', 'if down == 0 goto same',
     'eq down old', 'eq down zero', 'mmPressEdge'),
    ('MousePacket', 'v = flags & 192', 'v = flags & 128',
     'band flags (lit 0xc0)', 'band flags (lit 0x80)', 'mmCompletePacket'),
    ('MouseSelect', 'store64 m i 520', 'store64 m i 512',
     'write64 m (lit 0x208) i', 'write64 m (lit 0x200) i', 'msCaretPrefix'),
    ('MouseSelect', 'if v != 8 goto skip', 'if v != 7 goto skip',
     'eq stage (lit 0x8)', 'eq stage (lit 0x7)', 'msCheckedButtons'),
    ('NvmClose', 'if v != 1 goto unsafe', 'if v != 0 goto unsafe',
     'eq v3 (lit 0x1)\n    (eq stage', 'eq v3 (lit 0x0)\n    (eq stage', 'nxPublishGate'),
    ('NvmClose', 'if stage != 8 goto done', 'if stage != 7 goto done',
     'eq stage (lit 0x8)\n    (write64', 'eq stage (lit 0x7)\n    (write64', 'nxPublishGate'),
)


def closure_pin(src, name):
    deps = ('DeskLayout', 'SleepLayout') if name == 'NativeEntry' else (name + 'Plan', 'XpsWords')
    h = sha256()
    for unit in (name, *deps):
        h.update(unit.encode() + b'\0' + (src / (unit + '.form')).read_bytes() + b'\0')
    return h.hexdigest()


class Handoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.image = handoff.application(ROOT, cls.work)
        cls.elf = (cls.work / 'boot.elf').read_bytes()
        cls.text = handoff.checked_text(cls.elf)

    def test_repinned(self):
        self.assertEqual(len(BAD), 62)
        self.assertEqual(tuple(BAD), handoff.MODULES)
        for name, (old, new, target) in BAD.items():
            with self.subTest(module=name):
                message = (f'ArchFlow_{target} failed type checking'.encode() if target else
                           b'invalid, cyclic or excessive architecture flow')
                self.reject(name, self.work / name, [(name, old, new)], message)

    def test_joint_gate_changes(self):
        for i, (name, old, new, plan, changed, law) in enumerate(UNSAFE):
            with self.subTest(module=name, guard=old):
                edits = [(name, old, new), (name + 'Plan', plan, changed)]
                self.reject(name, self.work / f'gate-{i}', edits,
                            f'declaration {law} failed type checking'.encode())

    def reject(self, name, directory, edits, message):
        directory.mkdir()
        src = handoff.stage(ROOT, directory)
        profile = src / 'NativeBoot.form'
        data = profile.read_bytes()
        self.assertEqual(efi.digest(data), handoff.PROFILE)
        line = f'module {name} {closure_pin(src, name)}\n'.encode()
        self.assertEqual(data.count(line), 1)
        for stem, old, new in edits:
            path = src / (stem + '.form')
            before = path.read_text()
            self.assertEqual(before.count(old), 1)
            path.write_text(before.replace(old, new))
        replacement = f'module {name} {closure_pin(src, name)}\n'.encode()
        profile.write_bytes(data.replace(line, replacement))
        pin = efi.digest(profile.read_bytes())
        self.assertNotEqual(pin, handoff.PROFILE)
        key = f'2:{pin}:{efi.NATIVE_APPROVAL} ' + ' '.join(handoff.MODULES)
        out = directory / 'units'
        out.mkdir()
        result = subprocess.run([ROOT / 'form', '--assembly-set', '--architecture', key,
                                 src / 'NativeEntry.form', out], cwd=directory,
                                capture_output=True, env={}, timeout=120)
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 1, log[-360:])
        self.assertIn(message, log, log[-360:])
        self.assertFalse(list(out.iterdir()))

    def test_work(self):
        parts = [(self.work / 'checked' / (n + '.s')).read_bytes() for n in handoff.MODULES]
        report = (self.work / 'boot.work').read_bytes()
        efi._work('NativeBoot', parts, report)
        records = report.decode().split('local instructions per visit:', 1)[0].splitlines()
        exports, calls = [], {}
        owner = None
        for line in records:
            fields = line.split()
            if fields[:1] in (['raw'], ['work']):
                kind, owner = fields[:2]
                exports.append((kind, owner))
                calls[owner] = []
                if kind == 'raw':
                    self.assertEqual(fields[2], 'module=1')
            elif fields[:1] == ['row']:
                calls[owner].extend(x[5:] for x in fields if x.startswith('call='))
        profile = (self.work / 'src/NativeBoot.form').read_text().splitlines()
        raw = [line.split()[1] for line in profile if line.startswith('trust ')]
        ordinary = [line.split()[1] for line in profile if line.startswith('proc ')]
        self.assertEqual((len(raw), len(ordinary)), (15, 186))
        self.assertCountEqual(exports, [('raw', n) for n in raw] + [('work', n) for n in ordinary])
        self.assertIn(('raw', 'dsCall'), exports)
        self.assertIn(('work', 'nxRelinquish'), exports)
        self.assertIn(('work', 'nxReadPointer'), exports)
        self.assertEqual(calls['nxRelinquish'], ['dsCall', 'nxFinalMap', 'dsCall', 'nxLaunch', 'nxHalt'])
        self.check_input(calls)
        self.check_direct(calls)
        for altered, stale in ((parts[::-1], report), (parts[:-1], report), (parts, report[:-1]),
                               (parts, report.replace(b'call=dsCall', b'call=dsStart', 1)),
                               (parts, report.replace(b'raw nxLaunch ', b'work nxLaunch '))):
            with self.assertRaisesRegex(ValueError, 'wrong boot assembly or work'):
                efi._work('NativeBoot', altered, stale)

    def check_input(self, calls):
        # In particular the returning preview, confirmation screen and
        # firmware APs have no call path to either port or the AUX writes.
        input_calls = {
            'mpWait': 'nxStatus nxData nxData', 'mpRoute': 'mpWait nxAuxNext mpWait',
            'mpStart': ('mpWait nxAuxOn mpRoute nxAuxDefaults mpWait mpRoute nxAuxId '
                        'mpWait mpWait mpRoute nxAuxReport mpWait'),
            'nxInput': 'nxDispatch nxPoll', 'nxPoll': 'nxStatus nxData nxDispatch',
            'nxDispatch': 'nxKey nxCommand mmByte', 'mmByte': 'mmMove',
            'mmMove': 'mmAxis mmAxis msClick', 'msClick': 'nxTap msCaret msSlot',
            'msSlot': 'msStep msStep', 'nxCommand': 'msStep msStep nxEdit',
            'nxKey': '', 'nxTap': '', 'msStep': '', 'msCaret': '', 'mmAxis': '',
        }
        for proc, sites in input_calls.items():
            self.assertEqual(calls[proc], sites.split(), proc)
        targets = set(input_calls) | {'nxStatus', 'nxData', 'nxAuxOn', 'nxAuxNext',
                                     'nxAuxDefaults', 'nxAuxId', 'nxAuxReport'}
        for target in targets:
            expected = [p for p, sites in input_calls.items() for q in sites.split() if q == target]
            if target in ('mpStart', 'nxInput'):
                expected.append('nxKernel')
            if target == 'nxTap':
                expected.append('nxPrompt')
            self.assertCountEqual([p for p, sites in calls.items() for q in sites if q == target],
                                  expected, target)

    def check_direct(self, calls):
        # Work rows are static call sites, not dynamic execution counts.
        incoming = {
            'nxLaunch': ['nxRelinquish'], 'nxKernel': [], 'ncVolume': ['nxKernel'],
            'boOwn': ['ncVolume', 'axPlay'], 'boCommit': ['boOwn', 'boRelease'],
            'noOpen': ['ncVolume'], 'nbEnable': ['noOpen'], 'nbOp': ['nbEnable'],
            'noIdentify': ['noOpen'], 'noCreate': ['noOpen'], 'nmFetch': ['ncVolume'],
            'nmRead': ['nmFetch', 'nmFetch'], 'nmRequest': ['nmRead'], 'nioBuild': ['nmRead'],
            'ntAdmin': ['noIdentify'] * 2 + ['noCreate'] * 3 + ['ncClose'] * 2,
            'naBuild': ['ntAdmin'], 'ntRun': ['ntAdmin', 'nmRead'],
            'ntWait': ['ntRun'], 'ntRing': ['ntWait', 'ntRun'],
            'ncClose': ['ncVolume'], 'ncStop': ['ncClose'], 'boRelease': ['ncStop', 'ayRings'],
        }
        # Check both directions, including duplicate sites and unused route helpers.
        audio = dict.fromkeys((
            'hrInit hrStep halVerb halNext haFill hdFormat hdBuild hdRefill hsInit hsStop '
            'hsStep huSet huQueue huNext hcrCad hcrPayload hcrTag hcrClass hcrVerb hcrNext '
            'apIo axDevice'
        ).split(), ())
        audio.update({
            'apReset': 'hrInit apIo nxDrain btWait hrStep huSet'.split(),
            'arSend': 'huQueue nxDrain nxDrain'.split(),
            'arWait': 'btWait nxDrain huNext nxDrain'.split(),
            'arLine': 'halVerb arSend arWait hcrPayload halNext'.split(),
            'asAccess': 'apIo nxDrain'.split(),
            'asPump': 'asAccess btWait hsStep'.split(),
            'asStart': 'hdFormat hdBuild haFill nxDrain hsInit asPump'.split(),
            'ayWatch': 'btWait hdRefill'.split(),
            'ayRings': 'nxDrain btWait nxDrain btWait boRelease'.split(),
            'ayPlay': 'asStart ayWatch hsStop asPump arLine ayRings'.split(),
            'axPlay': 'axDevice boOwn apReset arLine ayPlay'.split(),
        })
        for proc, sites in audio.items():
            self.assertEqual(calls[proc], list(sites), proc)
            incoming[proc] = [p for p, edges in audio.items() for q in edges if q == proc]
        incoming['axPlay'] = ['nxKernel']
        for target, expected in incoming.items():
            self.assertIn(target, calls)
            self.assertCountEqual([p for p, sites in calls.items() for q in sites if q == target],
                                  expected, target)
        self.assertEqual(calls['ncVolume'], ['boOwn', 'noOpen', 'nmFetch', 'ncClose'])
        self.assertEqual(calls['nmRead'], ['nmRequest', 'nioBuild', 'ntRun'])
        self.assertEqual(calls['ncClose'], ['ntAdmin', 'ntAdmin', 'ncStop'])
        self.assertEqual(calls['ncStop'], ['nzFinish', 'nxDrain', 'nxDrain', 'nzStopped',
                                           'btWait', 'boRelease'])
        seen, pending = set(), ['nxKernel']
        while pending:
            proc = pending.pop()
            if proc not in seen:
                seen.add(proc)
                pending.extend(calls[proc])
        self.assertTrue({'ncVolume', 'nioBuild', 'boRelease', 'ayRings', 'haFill', 'hsStop'} <= seen)
        self.assertFalse({'dsCall', 'dsStart', 'nxExit', 'nxLaunch'} & seen)

        # Raw bodies and immediate operands are not in call rows. Inspect the
        # same admitted source, not a second checkout or an observer fixture.
        def source(name):
            return (self.work / 'src' / (name + '.form')).read_text()

        entry = source('NativeEntry')
        self.assertEqual(entry.count('fk_1_nxKernel'), 1)
        self.assertIn('machine fk_2_nxLaunch:\nmachine cli\nmachine cld\n'
                      'machine movq %rsi,%rsp\nmachine call fk_1_nxKernel', entry)
        media = source('NvmMedia')
        self.assertIn('store64 r 2\nstore64 r cid 8\nstore64 r 1 16\n', media)
        self.assertIn('v = call nioBuild sq 64 tail r\nif v != 1 goto bad\n'
                      'p = tail << 6\np = sq + p\nv = load8 p\nif v != 2 goto bad\n'
                      'v = call ntRun x s cq cid', media)
        close = source('NvmClose')
        self.assertIn('v = call ntAdmin x 6 0 0\nif v != 1 goto bad\n'
                      'v = call ntAdmin x 7 0 0\nif v != 1 goto bad\nv = call ncStop x', close)
        self.assertIn('v = call nzFinish cc s\nif v == 0 goto bad\ncall nxDrain\n'
                      'store32 bar v 20\ncall nxDrain', close)
        self.assertIn('if csts != 1 goto bad\nreturn 4603905\n', source('NvmStop'))
        self.assertIn('v = call ncClose x\nif v != 1 goto unsafe\nif stage != 8 goto done\n'
                      'store64 w 1 152', close)

        self.assertIn('audio:\n'
                      'x = w + 0x72000\n'
                      'ready = load64 m 328\n'
                      'v = call axPlay x ready', source('NativeLoop'))
        self.assertIn('v = call axDevice x\n'
                      'if v == 0 goto other\n'
                      'v = call boOwn x 2\n'
                      'if v != 1 goto denied\n'
                      'bar = load64 x 32\n'
                      'rate = load64 x 8\n'
                      'v = call apReset x bar rate\n'
                      'if v != 1 goto reset\n'
                      'v = call arLine x 1 26\n'
                      'if v != 1 goto route\n'
                      'v = call ayPlay x bar rate', source('AudioDevice'))
        self.assertIn('corb = x + 4096\n'
                      'rirb = x + 8192\n'
                      'op = call hrInit s corb rirb 4096', source('AudioPort'))
        self.assertIn('v = call huQueue s rp cmd\n'
                      'if v != 1 goto bad\n'
                      'wp = load64 s 24\n'
                      'call nxDrain\n'
                      'store16 bar wp 72\n'
                      'call nxDrain', source('AudioRing'))
        self.assertIn('table = x + 12288\n'
                      'pcm = x + 16384\n'
                      'v = call hdFormat 2 16\n'
                      'if v != 17 goto bad\n'
                      'v = call hdBuild table table 128 pcm 16384\n'
                      'if v != 4 goto bad\n'
                      'v = call haFill pcm 16384\n'
                      'if v != 1 goto bad\n'
                      'call nxDrain\n'
                      'gcap = load16 bar\n'
                      'phase = call hsInit s gcap table 1 2000\n'
                      'v = call asPump s bar rate phase\n'
                      'if v != 90 goto bad', source('AudioStream'))
        self.assertIn('seen = call ayWatch s bar rate\n'
                      'phase = call hsStop s\n'
                      'v = call asPump s bar rate phase\n'
                      'if v != 91 goto fail\n'
                      'muted = call arLine x 16 19\n'
                      'v = call ayRings x bar rate\n'
                      'if v != 1 goto fail\n'
                      'if muted != 1 goto fail', source('AudioPlay'))
        self.assertIn('store8 bar 0 76\n'
                      'call nxDrain\n'
                      'n = 1000\n'
                      '# cut first x bar rate n\n'
                      'first:\n'
                      'v = load8 bar 76\n'
                      'if v == 0 goto other\n'
                      'v = call btWait rate 50\n'
                      'if v != 1 goto bad\n'
                      'n = n - 1\n'
                      'if n != 0 goto first\n'
                      'bad:\n'
                      'return 0\n'
                      'other:\n'
                      'store8 bar 0 92\n'
                      'call nxDrain\n'
                      'n = 1000\n'
                      '# cut second x bar rate n\n'
                      'second:\n'
                      'v = load8 bar 92\n'
                      'if v == 0 goto release\n'
                      'v = call btWait rate 50\n'
                      'if v != 1 goto bad\n'
                      'n = n - 1\n'
                      'if n != 0 goto second\n'
                      'return 0\n'
                      'release:\n'
                      'v = call boRelease x\n'
                      'return v', source('AudioPlay'))
        self.assertIn('cmd = load16 cfg 4\n'
                      'cmd = cmd & 65531\n'
                      'v = call boCommit cfg cmd', source('BoardOwn'))

    def test_application(self):
        for at in (1024, 1024 + handoff.RAW_SIZE, 1024 + handoff.RX_SIZE - 1,
                   1024 + handoff.RX_SIZE, len(self.image) - 512 + 8):
            changed = bytearray(self.image)
            changed[at] ^= 1
            with self.subTest(pe=at), self.assertRaises(ValueError):
                efi._check_pe(bytes(changed), self.text, handoff.LABELS, handoff.RX_SIZE,
                              handoff.RAW_SIZE, handoff.ADAPTER)
        # Second ELF64 program header: relocated pointer and message bytes.
        ro = unpack_from('<Q', self.elf, 64 + 2 * 56 + 8)[0]
        self.assertEqual(ro, 0x14000)
        for at in dict.fromkeys((4096, 4096 + handoff.RAW_SIZE, 0xa000, 0xa008,
                                 0xe000, 0xe008, ro, ro + 8)):
            changed = bytearray(self.elf)
            changed[at] ^= 1
            with self.subTest(elf=at), self.assertRaises(ValueError):
                handoff.checked_text(changed)

    def test_machine(self):
        body = bytearray(self.elf)
        body[4096 + handoff.RAW_SIZE] ^= 1
        bad = self.work / 'wrong.elf'
        bad.write_bytes(body)
        result = subprocess.run(['bash', self.work / 'q/machine/check.sh', ROOT / 'form',
                                 'linux', bad, ','.join(handoff.MODULES)], cwd=self.work,
                                capture_output=True, timeout=240,
                                env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'TMPDIR': str(self.work)})
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 1, log[-360:])
        self.assertIn(b'Bound1 failed type checking', log, log[-360:])

    def test_publish(self):
        directory = self.work / 'publish'
        directory.mkdir()
        with self.assertRaisesRegex(ValueError, 'unapproved'):
            handoff.publish(directory, self.image[:-1])
        self.assertFalse(list(directory.iterdir()))
        output = handoff.publish(directory, self.image)
        self.assertEqual(output, directory / 'FormNative.efi')
        self.assertEqual(output.read_bytes(), self.image)
        output.write_bytes(b'old')
        with self.assertRaises(FileExistsError):
            handoff.publish(directory, self.image)
        self.assertEqual(list(directory.iterdir()), [output])
        nested = directory / 'nested'
        nested.mkdir()
        (nested / output.name).symlink_to(output)
        with self.assertRaises(FileExistsError):
            handoff.publish(nested, self.image)
        self.assertEqual(output.read_bytes(), b'old')


if __name__ == '__main__':
    unittest.main()
