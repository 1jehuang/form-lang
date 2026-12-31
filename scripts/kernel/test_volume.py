"""Guest volume contracts. Run after the admitted build with direct KVM.

    python3 -B -m unittest test_volume

VolumeProofs only needs the bootstrap form compiler and the kernel sources.
"""
import fcntl
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine


def vault_image(payload):
    # VaultDisk and volSum. Guest stream validation comes after this gate.
    checksum = 1
    for byte in payload:
        checksum = (checksum * 65599 + byte) & 0xffffffff
    return b'FRMDISK1' + len(payload).to_bytes(8, 'little') + checksum.to_bytes(8, 'little') + payload


class VolumeProofs(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _check_flows = test_machine.FormApplications._check_flows

    def _assert_repinned_rejected(self, baseline, declaration):
        try:
            test_machine.FormApplications._assert_repinned_rejected(self, baseline, declaration)
        finally:
            # Reset the private profile and any source or plan before the next case.
            for name in ('Architecture', baseline[0].decode(), 'PvQueuePlan', 'VolumeWriteFlow',
                         'VolumeFlow', 'VolumeIds', 'VolumeReadFlow',
                         'VolumeOrigin', 'VolumeTemp', 'VolumeSlot', 'VolumeLabel',
                         'PvHidePlan', 'PvMapPlan', 'PvLoadPlan', 'PvRoutePlan', 'PvFlushPlan'):
                path = self.cwd / (name + '.form')
                original = Path(__file__).with_name(path.name).read_bytes()
                if path.read_bytes() != original:
                    path.write_bytes(original)
                    self.assertEqual(path.read_bytes(), original)

    @classmethod
    def setUpClass(cls):
        cls.healthy_outputs = {}
        cls.addClassCleanup(cls.healthy_outputs.clear)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def test_numeric_owners(self):
        self._check_flows('Volume', [
            (b'volumeShape', b'if info == 0 goto bad', b'if info == 0 goto types'),
            (b'volumeShape', b'if ids == 0', b'if uid == 0'),
            (b'volumeShape', b'load64 q 96', b'load64 q 56'),
        ])
        self._check_flows('VolumeRead', [
            (b'volumeInstall_insert', b'load32 h 52', b'load32 h 36'),
            (b'volumeInstall_insert', b'store64 meta ids 48', b'store64 meta ids 40'),
        ])
        self._check_flows('VolumeWrite', [
            (b'volumeRow', b'load32 times 28', b'load32 times 12'),
            (b'volumeRow', b'load32 meta 52', b'load32 meta 48'),
        ])
        # Even agreeing changes to each body and plan must fail at the law.
        for root, spec, law, before, after, plan, changed in [
            ('Volume', 'VolumeIds', 'VpFieldsChecked',
             'gid = load32 times 28', 'gid = load32 times 24',
             'get times (lit 0x1c) (fun (g : V)', 'get times (lit 0x18) (fun (g : V)'),
            ('Volume', 'VolumeFlow', 'VpGateChecked',
             'if x != 0x3230564e4d524f46', 'if x != 0x3130564e4d524f46',
             'eq t (lit 0x3230564e4d524f46)', 'eq t (lit 0x3130564e4d524f46)'),
            ('VolumeRead', 'VolumeReadFlow', 'RestoreOwnerChecked',
             'store32 h 0 52', 'store32 h 0 48',
             'write32 h (lit 0x34)', 'write32 h (lit 0x30)'),
            ('VolumeWrite', 'VolumeWriteFlow', 'VpWriteChecked',
             'store32 dst gid 28', 'store32 dst gid 12',
             'write32 dst (lit 0x1c) g next))))', 'write32 dst (lit 0xc) g next))))'),
        ]:
            with self.subTest(law=law):
                baseline = self._valid_frame(root)
                for name, old, new in [(root, before, after), (spec, plan, changed)]:
                    path = self.cwd / (name + '.form')
                    text = path.read_text()
                    self.assertEqual(text.count(old), 1, old)
                    path.write_text(text.replace(old, new))
                self._assert_repinned_rejected(baseline, law.encode())

    def test_owner_updates(self):
        self._check_flows('Volume', [
            (b'volumeChild', b'if ino <= first', b'if ino < first'),
            (b'volumeChild', b'if n > 2056 goto unsupported', b'if n > 2057 goto unsupported'),
            (b'volumeChild', b'load64 meta 56', b'load64 meta 48'),
            (b'volumeOwner', b'call volumeChild node', b'call volumeChild uid'),
            (b'volumeOwner', b'old = load64 meta 48', b'old = load64 meta 40'),
            (b'volumeOwner_choose', b'uid = old & 0xffffffff', b'uid = old & 0xfffffffe'),
            (b'volumeOwner_choose', b'store64 node meta 56', b'store64 node meta 48'),
        ])
        # Only change the executable definition, never the law or its proof.
        for part, before, after, plan, changed in [
            ('Inode', 'ino = ino - 1', 'ino = ino - 2',
             'at (sat i one) child', 'at (sat i (lit 0x2)) child'),
            ('Root', 'if ok != 0 goto denied', 'if ok == 0 goto denied',
             'eq id z ready denied', 'eq id z denied ready'),
            ('Single', 'if n > 2056 goto unsupported', 'if n > 2057 goto unsupported',
             'lt (lit cawAbsolute) n no unique', 'lt (lit 0x809) n no unique'),
            ('Single', 'if ok == 0xfffffffffffffffe goto unsupported',
             'if ok == 0xfffffffffffffffd goto unsupported',
             'eq cap (lit 0xfffffffffffffffe)', 'eq cap (lit 0xfffffffffffffffd)'),
            ('Single', 'ok = load64 meta 56', 'ok = load64 meta 48',
             'read p (lit 0x38)', 'read p (lit 0x30)'),
            ('Dispatch', 'if ok != 0 goto other', 'if ok == 0 goto other',
             'eq rc z (read node (lit 0x38) fields) (ret rc)',
             'eq rc z (ret rc) (read node (lit 0x38) fields)'),
            ('Merge', 'gid = old >> 32', 'gid = old >> 31',
             'shr old shift', 'shr old (lit 0x1f)'),
            ('Publish', 'store64 meta ids 48', 'store64 meta ids 40',
             'put p (lit 0x30) ids', 'put p (lit 0x28) ids'),
        ]:
            with self.subTest(part=part):
                baseline = self._valid_frame('Volume')
                body = self.cwd / 'Volume.form'
                text = body.read_text()
                self.assertEqual(text.count(before), 1)
                body.write_text(text.replace(before, after))
                flow = self.cwd / 'VolumeFlow.form'
                prefix, start, rest = flow.read_text().partition('\ndef vo' + part + ' ')
                definition, end, suffix = rest.partition('\ndef Vo' + part + ' : Prop')
                self.assertTrue(start and end)
                self.assertEqual(definition.count(plan), 1)
                flow.write_text(prefix + start + definition.replace(plan, changed) + end + suffix)
                self._assert_repinned_rejected(baseline, ('Vo' + part + 'Checked').encode())

    def _temporary_laws(self, module, plan, cases):
        # Alter a procedure and its exact trace together, but never the law
        # or proof. A fresh closure must fail the independent obligation.
        baseline = self._valid_frame(module)
        source = self.cwd / (module + '.form')
        flow = self.cwd / (plan + '.form')
        original, text = source.read_text(), flow.read_text()
        for claim, old, new, before, after in cases:
            with self.subTest(plan=plan, claim=claim, change=old):
                decl = 'Vu' + claim
                suffix = '' if plan == 'VolumeTemp' else 'Law'
                definition, mid, rest = text.partition(f'\ndef {decl}{suffix} : Prop')
                self.assertTrue(mid and rest)
                self.assertEqual(original.count(old), 1)
                self.assertEqual(definition.count(before), 1)
                source.write_text(original.replace(old, new))
                flow.write_text(definition.replace(before, after) + mid + rest)
                self._assert_repinned_rejected(baseline, (decl + 'Checked').encode())

    def test_anonymous_volume_directory(self):
        self._check_flows('Volume', [
            (b'vuDir', b'if src == 0 goto unavailable', b'if src == 1 goto unavailable'),
            (b'vuDir', b'field = load64 q 40', b'field = load64 q 32'),
            (b'vuDir', b'if field != 0 goto denied', b'if field != 1 goto denied'),
            (b'vuDir', b'field = call fsName path', b'field = call fsName dir'),
            (b'vuOpen', b'if mode > 0x81ff', b'if mode > 0x8200'),
            (b'vuOpen', b'call vuSlot num flags mode', b'call vuSlot num mode flags'),
            (b'vuBind', b'if probe != info', b'if probe != node'),
            (b'vuBind', b'if probe != 128', b'if probe != 0'),
            (b'vuBind', b'if size > cap', b'if size > id'),
            (b'vuBind', b'call vuDir parent', b'call vuDir node'),
            (b'vuBind', b'call vuLabel dst node', b'call vuLabel parent node'),
        ])
        self._temporary_laws('Volume', 'VolumeTemp', [
            ('Canonical', 'if id >= seal goto exact', 'if id > seal goto exact',
             'lt i first (initial i) (exact i)', 'lt first i (exact i) (initial i)'),
            ('Canonical', 'if id != 1 goto unavailable', 'if id != 2 goto unavailable',
             '=> eq i one', '=> eq i (lit 0x2)'),
            ('Canonical', 'if field != 8 goto unavailable', 'if field != 0 goto unavailable',
             'eq shift (lit 0x8)', 'eq shift (lit 0x0)'),
            ('Canonical', 'field = field & 0xf0c0', 'field = field & 0xf080',
             'band m (lit 0xf0c0)', 'band m (lit 0xf080)'),
            ('Flags', 'check = flags & 0x410000', 'check = flags & 0x400000',
             'band flags (lit 0x410000)', 'band flags (lit 0x400000)'),
            ('Flags', 'if check != 0 goto done', 'if check != 1 goto done',
             'eq rc (lit 0x0) (issue', 'eq rc (lit 0x1) (issue'),
            ('Origin', 'if id > 65536', 'if id > 65535',
             'lt (lit 0x10000) i ram', 'lt (lit 0xffff) i ram'),
            ('Origin', 'if id <= seal', 'if id < seal',
             'lt seal i (exact i) cross', 'lt i seal cross (exact i)'),
            ('Origin', 'probe = load64 info 56', 'probe = load64 info 48',
             'read info offset', 'read info (lit 0x30)'),
            ('Regular', 'if size > 3932160 goto large', 'if size > 3932161 goto large',
             'lt (lit cawLimit) size', 'lt (lit 0x3c0001) size'),
            ('Target', 'if n > 2056 goto long', 'if n > 2057 goto long',
             'lt (lit cawAbsolute) n', 'lt (lit 0x809) n'),
            ('Target', 'probe = call vpPath dst n', 'probe = call vpPath node n',
             'path dst n (fun', 'path node n (fun'),
            ('Target', 'probe = call vuLabel dst node', 'probe = call vuLabel dst dst',
             'publish dst node ret', 'publish dst dst ret'),
        ])

    def test_volume_origins(self):
        self._check_flows('VolumeRead', [
            (b'vmMap', b'enabled = load64 queue 96', b'enabled = load64 queue 88'),
            (b'vmMap', b'table = call kAlloc 65536', b'table = call kAlloc 32768'),
            (b'vmMap', b'store64 origins table', b'store64 origins 0'),
            (b'volumeMount', b'vxRestore first', b'vxRestore total'),
            (b'volumeMount', b'if ok != 1 goto bad\nenable:', b'if ok == 1 goto bad\nenable:'),
            (b'volumeMount', b'store64 live 0', b'store64 live 1'),
            (b'volumeMount', b'store64 origins 0\ntotal =', b'store64 origins 1\ntotal ='),
            (b'volumeMount', b'bad:\nstore64 origins 0', b'bad:\nstore64 origins 1'),
            (b'volumeMount', b'ok = call vmMap\nif ok == 0', b'ok = call vmMap\nif ok != 0'),
            (b'nsOrigin', b'if hit != 1 goto done', b'if hit != 0 goto done'),
            (b'nsVolume', b'if row != node goto no', b'if row != 0 goto no'),
        ])
        baseline = self._valid_frame('VolumeRead')
        for proc, module, definition, law, old, new, plan, changed in [
            ('vmMap', 'VolumeReadFlow', 'PVMMap', 'VmMapChecked',
             'enabled = load64 queue 96', 'enabled = load64 queue 88',
             '(lit 0x60) (fun (flag : V)', '(lit 0x58) (fun (flag : V)'),
            ('vmMap', 'VolumeReadFlow', 'PVMMap', 'VmMapChecked',
             'table = call kAlloc 65536', 'table = call kAlloc 32768',
             'let reserve := alloc (lit 0x10000)', 'let reserve := alloc (lit 0x8000)'),
            ('nsOrigin', 'VolumeOrigin', 'PNsOrigin', 'NsOriginChecked',
             'if hit != 1 goto done', 'if hit != 0 goto done',
             'eq hit one mark stop', 'eq hit z mark stop'),
            ('nsVolume', 'VolumeOrigin', 'PNsVolume', 'NsVolumeChecked',
             'if row != node goto no', 'if row != 0 goto no',
             'eq row node', 'eq row z'),
        ]:
            with self.subTest(law=law, change=old):
                for stem, marker, stop, before, after in [
                    ('VolumeRead', 'proc ' + proc, '\nend\n', old, new),
                    (module, 'def ' + definition + ' ', '\ndef ', plan, changed),
                ]:
                    path = self.cwd / (stem + '.form')
                    text = path.read_text()
                    start = text.index('\n' + marker)
                    end = text.index(stop, start + 1)
                    body = text[start:end]
                    self.assertEqual(body.count(before), 1, before)
                    path.write_text(text[:start] + body.replace(before, after) + text[end:])
                self._assert_repinned_rejected(baseline, law.encode())

    def test_anonymous_volume_slot(self):
        self._check_flows('VolumeWrite', [
            (b'vuSlot', b'call nsOrigin n 0', b'call nsOrigin n 1'),
            (b'vuSlot', b'if n >= 65536', b'if n >= 65537'),
            (b'vuSlot', b'store64 node n 40', b'store64 node n 32'),
            (b'vuSlot', b'call fdInstall num node', b'call fdInstall num data'),
        ])
        self._temporary_laws('VolumeWrite', 'VolumeSlot', [
            ('Slot', 'if n >= 65536 goto full', 'if n >= 65537 goto full',
             'lt n (lit 0x10000)', 'lt n (lit 0x10001)'),
            ('Slot', 'call nsOrigin n 0', 'call nsOrigin n 1',
             '(origin serial z', '(origin serial (lit 0x1)'),
            ('Slot', 'grant = grant ^ 128', 'grant = grant ^ 0',
             'bxor (band flags (lit 0x80)) (lit 0x80)', 'bxor (band flags (lit 0x80)) (lit 0x0)'),
            ('Slot', 'store64 s n 8', 'store64 s n 16',
             'write64 state (lit 0x8)', 'write64 state (lit 0x10)'),
        ])

    def test_anonymous_volume_label(self):
        self._check_flows('VolumeWrite', [
            (b'vuLabel', b'if occupant > 1', b'if occupant > 2'),
            (b'vuLabel', b'call watchEvent node 256', b'call watchEvent node 512'),
        ])
        self._temporary_laws('VolumeWrite', 'VolumeLabel', [
            ('Label', 'if primary != 0 goto exists', 'if primary != 1 goto exists',
             'eq primary z', 'eq primary (lit 0x1)'),
            ('Label', 'if occupant > 1 goto exists', 'if occupant > 2 goto exists',
             'lt (lit 0x1) occupant', 'lt (lit 0x2) occupant'),
            ('Label', 'if saved == 0 goto nomem', 'if saved == 1 goto nomem',
             'eq saved z', 'eq saved (lit 0x1)'),
            ('Label', 'store64 node saved\nstore64 slot node', 'store64 slot node\nstore64 node saved',
             'write64 node z saved (write64 slot z node', 'write64 slot z node (write64 node z saved'),
        ])

    def test_transport_guards(self):
        self._check_flows('Volume', [
            (b'volumeBytes_send', b'if rc != part', b'if rc == part'),
            (b'volumeParts_scan', b'if len > 255', b'if len > 256'),
            (b'volumeShape', b'kind != 0xa000', b'kind != 0x2000'),
            (b'vdEncode', b'flush:\nstore32 p 2 4', b'flush:\nstore32 p 1 4'),
            (b'vdEncode', b'if page == 0', b'if page != 0'),
            (b'vdEncode', b'store32 p 2 4\nstore64 p ptr 24', b'store32 p 1 4\nstore64 p ptr 24'),
            (b'vdEncode', b'store32 p 0x40000007 48', b'store32 p 7 48'),
            (b'vdWait', b'0x20000000', b'0x10000000'),
            (b'vdWait_poll', b'if tag == phase', b'if tag != phase'),
            (b'vdWait_poll', b'left - 1', b'left - 2'),
            (b'vdWait_poll', b'if left == 0 goto bad', b'if left == 0 goto poll'),
            (b'vdWait_poll', b'left & 0x3fff', b'left & 0x1fff'),
            (b'vdWait_poll', b'if tag != 0 goto poll', b'if tag == 0 goto poll'),
            (b'vdWait_poll', b'sample -% start', b'sample - start'),
            (b'vdWait_poll', b'elapsed < 0x100000000', b'elapsed <= 0x100000000'),
            (b'vdWait_poll', b'call kFlush\nv = load32 entry 8', b'v = load32 entry 8\ncall kFlush'),
            (b'vdWait_poll', b'if v != dw', b'if v == dw'),
            (b'vdWait_poll', b'if v != phase', b'if v == phase'),
            (b'vdPost', b'if ok != 0', b'if ok == 0'),
            (b'vdPost_start', b'if slot > 15', b'if slot > 16'),
            (b'vdPost_start', b'if phase > 1', b'if phase > 2'),
            (b'vdPost_start', b'phase = phase ^ 1', b'phase = phase ^ 0'),
            (b'vdPost', b'store64 q 1 40', b'store64 q 0 40'),
            (b'vdStart', b'x = load32 bar 20\nx = x & 1', b'x = load32 bar 20\nx = x & 2'),
        ])

    def test_wait_survives_replanning(self):
        # Change only the executable plan, not the independent PvTransfer law.
        for source, replacement, plan, changed in [
            ('left & 0x3fff', 'left & 0x1fff',
             'band remaining (lit 0x3fff)', 'band remaining (lit 0x1fff)'),
            ('sample -% start', 'sample - start',
             '=> lt (wrap sample start)', '=> lt (sat sample start)'),
        ]:
            with self.subTest(source=source):
                baseline = self._valid_frame('Volume')
                for file, old, new in [('Volume', source, replacement),
                                       ('PvQueuePlan', plan, changed)]:
                    path = self.cwd / (file + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old.encode()), 1)
                    path.write_bytes(raw.replace(old.encode(), new.encode()))
                self._assert_repinned_rejected(baseline, b'PvTransfer')

    def test_backend_guards(self):
        self._check_flows('Volume', [
            (b'vdPost', b'if kind >= 7 goto start', b'if kind > 7 goto start'),
            (b'vdPost', b'if off != 0 goto bad', b'if off == 0 goto bad'),
            (b'vdPost_start', b'if kind > 7 goto cow', b'if kind >= 7 goto cow'),
            (b'vdPost_start', b'call cqEncode p q kind page', b'call cqEncode p q page kind'),
        ])
        self._check_flows('VolumeRead', [
            (b'vdOpen', b'0x3230564e4d524f46 goto tree', b'0x3330564e4d524f46 goto tree'),
            (b'vdOpen', b'0x3130564e4d524f46 goto bad', b'0x3130564e4d524f46 goto tree'),
            (b'vdOpen', b'call cbOpen q', b'call cbOpen info'),
        ])
        self._check_flows('VolumeWrite', [
            (b'vdSource', b'0x3230564e4d524f46 goto volume', b'0x3230564e4d524f46 goto legacy'),
            (b'vdChannel', b'x = load64 q 40', b'x = load64 q 48'),
            (b'vdChannel', b'p = load64 q 96', b'p = load64 q 88'),
            (b'vdChannel', b'if p != 0 goto tree', b'if p == 0 goto tree'),
            (b'vdChannel', b'call cvCommit q data off x', b'call cvCommit q data x off'),
            (b'vdChannel', b'if room != 1 goto bad', b'if room == 1 goto bad'),
        ])

    def test_stream_separation(self):
        self._check_flows('VolumeWrite', [
            (b'vdSource', b'if info <= 1024', b'if info < 1024'),
            (b'vdSource', b'flag = load64 info 200', b'flag = load64 info 208'),
            (b'devBytes', b'if op == 2 goto select', b'if op == 3 goto select'),
            (b'devBytes', b'if op != 4 goto bad', b'if op != 5 goto bad'),
            (b'devBytes', b'if n > 16384 goto bad', b'if n > 16385 goto bad'),
            (b'devBytes', b'if q == 0xfffffffffffffffb', b'if q == 0xfffffffffffffffa'),
            (b'devBytes', b'rc = load64 q 40', b'rc = load64 q 48'),
            (b'devBytes', b'call kCopy buf p n', b'call kCopy p buf n'),
            (b'devBytes', b'store64 q x 88', b'store64 q x 80'),
            (b'devVolume', b'if info == 0xfffffffffffffffb', b'if info == 0xfffffffffffffffa'),
            (b'vdChannel', b'if n != 0 goto bad\nif buf != 0 goto bad\nif op == 5',
             b'if n != 1 goto bad\nif buf != 0 goto bad\nif op == 5'),
        ])

    def test_backend_survives_replanning(self):
        for root, flow, law, source, replacement, plan, changed in [
            ('VolumeRead', 'PvLoadPlan', 'PvLoadChecked',
             '0x3230564e4d524f46 goto tree', '0x3330564e4d524f46 goto tree',
             'eq tag (lit 0x3230564e4d524f46) (tree q ret)', 'eq tag (lit 0x3330564e4d524f46) (tree q ret)'),
            ('VolumeWrite', 'PvRoutePlan', 'PvDataChecked',
             'if op != 4 goto bad', 'if op == 4 goto bad',
             'eq op write go fail', 'eq op write fail go'),
            ('VolumeWrite', 'PvRoutePlan', 'PvRouteChecked',
             '0x3130564e4d524f46 goto bad', '0x3130564e4d524f46 goto legacy',
             'eq tag auth active fail', 'eq tag auth active legacy'),
            ('VolumeWrite', 'PvFlushPlan', 'PvFenceChecked',
             'if ok != 1 goto bad\nb = q + 20480', 'if ok == 1 goto bad\nb = q + 20480',
             'post q (lit 0x7) (lit 0x0) (fun (ack : V) => eq ack (lit 0x1) publish stop)',
             'post q (lit 0x7) (lit 0x0) (fun (ack : V) => eq ack (lit 0x1) stop publish)'),
        ]:
            with self.subTest(law=law):
                baseline = self._valid_frame(root)
                for file, old, new in [(root, source, replacement), (flow, plan, changed)]:
                    path = self.cwd / (file + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old.encode()), 1)
                    path.write_bytes(raw.replace(old.encode(), new.encode()))
                self._assert_repinned_rejected(baseline, law.encode())

    def test_alias_guards(self):
        self._check_flows('VolumeRead', [
            (b'vdHide', b'bar >= 0xc0000000', b'bar >= 0xb0000000'),
            (b'vdHide', b'bar & 0xffe00000', b'bar & 0xfffff000'),
            # Neither the old 192 MiB prefix nor the Multiboot upper
            # adjustment is the end of the loader's full reservation.
            (b'vdFrame', b't + 0x40000000', b't + 0xc000000'),
            (b'vdHide', b'x + 0x40000000', b'x + 0xc000000'),
            (b'vdHide', b'x + 0x40000000', b'x + 0xbf00000'),
            (b'vdHide', b'x + 0x40000000', b'x + 0x3ff00000'),
            (b'vdHide', b'if frame >= x goto check', b'if frame <= x goto check'),
            (b'vdHide', b'frame + 0x200000', b'frame + 0x1000'),
            (b'vdHide', b'cr + 0xffff800000003020', b'cr + 0xffff800000003028'),
            (b'vdHide', b'slot - 16', b'slot - 8'),
            (b'vdHide', b'cr + 0x6003', b'cr + 0x5003'),
            (b'vdHide', b'slot + 0x2fe0', b'slot + 0x2fe8'),
            (b'vdHide', b'bar >> 18', b'bar >> 21'),
            (b'vdHide', b'x & 0xffffffffffffff9f', b'x & 0xffffffffffffff1f'),
            (b'vdHide', b'frame | 0x8000000000000083', b'frame | 0x8000000000000003'),
            (b'vdHide', b'store64 p 0\ncall kFlush', b'store64 p 1\ncall kFlush'),
            (b'vdMap', b'base > 0x80000000', b'base > 0xb4000000'),
            (b'vdMap', b'base + 0x3ff00000', b'base + 0xbf00000'),
            (b'vdMap', b'if t != 1 goto bad', b'if t == 1 goto bad'),
        ])

    def test_alias_order_survives_replanning(self):
        self._check_alias_order('PvHidePlan', 'PvHideChecked',
             'store64 p 0\ncall kFlush', 'call kFlush\nstore64 p 0',
             'write entry (lit 0x0) (lit 0x0) (flush (fun (v : V) => ret (lit 0x1)))',
             'flush (fun (v : V) => write entry (lit 0x0) (lit 0x0) (ret (lit 0x1)))')

    def test_hidden_order_survives_replanning(self):
        self._check_alias_order('PvMapPlan', 'PvHiddenChecked',
             'call vdHide info bar slot\nif t != 1 goto bad',
             'call vdHide info bar slot\nif t == 1 goto bad',
             'hide info bar slot (fun (x : V) => eq x (lit 0x1) install bad)',
             'hide info bar slot (fun (x : V) => eq x (lit 0x1) bad install)')

    def _check_alias_order(self, flow, law, source, replacement, plan, changed):
        with self.subTest(law=law):
            baseline = self._valid_frame('VolumeRead')
            for file, old, new in [('VolumeRead', source, replacement), (flow, plan, changed)]:
                path = self.cwd / (file + '.form')
                raw = path.read_bytes()
                self.assertEqual(raw.count(old.encode()), 1)
                path.write_bytes(raw.replace(old.encode(), new.encode()))
            self._assert_repinned_rejected(baseline, law.encode())
    def test_guards(self):
        self._check_flows('VolumeRead', [
            (b'volumeRestore_again', b'if size > left', b'if size < left'),
            (b'volumeRestore_again', b'if off != total', b'if off == total'),
            (b'volumeInstall_alloc', b'if ok != size', b'if ok == size'),
            (b'volumeTree_again', b'if ok == 0', b'if ok != 0'),
            (b'volumeMount', b'store64 s first 40', b'store64 s first 32'),
            (b'vdCrc_bitLoop', b'0x82f63b78', b'0x82f63b79'),
            (b'vdReserved', b'n = 507', b'n = 506'),
            (b'vdAnchor', b'if x != 16777216', b'if x != 16777215'),
            (b'vdHeader', b'if x != slot', b'if x == slot'),
            (b'vdHeader', b'if x < 64', b'if x < 63'),
            (b'vdHeader', b'call vdCrc p 32', b'call vdCrc p 24'),
            (b'vdNewest', b'if b != x', b'if b == x'),
            (b'vdFrame', b'if t > 0x10000000000', b'if t >= 0x10000000000'),
            (b'vdFrame', b't = bar + 16384\nif f < t', b't = bar + 16384\nif f > t'),
            (b'vdSlot', b'if x != 3', b'if x != 7'),
            (b'vdMap', b'if bar >= 0x10000000000', b'if bar > 0x10000000000'),
            (b'vdMap', b'q = info + 0x40000', b'q = info + 0x41000'),
            (b'vdMap', b'bits = bar | 0x800000000000001b', b'bits = bar | 0x8000000000000013'),
            (b'vdOpen', b'if actual != crc', b'if actual == crc'),
        ])
        self._check_flows('VolumeWrite', [
            (b'volumeRow_send', b'67108752 - off', b'67108864 - off'),
            (b'volumeSync_again', b'if path == 0', b'if path != 0'),
            (b'vdTransfer', b'page = slot * 1024', b'page = slot * 512'),
            (b'vdTransfer_pad', b'if ok != 0', b'if ok == 0'),
            (b'vdCommit', b'if ok != next', b'if ok == next'),
            (b'vdCommit', b'ok = call vdPost q 7 0\nif ok != 1 goto bad\nb = q + 20480', b'ok = call vdPost q 5 0\nif ok != 1 goto bad\nb = q + 20480'),
            (b'vdCommit', b'ok = call vdPost q 7 0\nreturn ok', b'ok = call vdPost q 5 0\nreturn ok'),
            (b'vdSource', b'if flag != 0x3130564e4d524f46 goto bad', b'if flag != 0x3130564e4d524f46 goto legacy'),
            (b'devBytes', b'if x != off goto bad\nroom = 4194304 - off', b'if x == off goto bad\nroom = 4194304 - off'),
            (b'vdChannel', b'store64 q 0 88', b'store64 q 1 88'),
            (b'vdChannel', b'if x != off goto bad\nx = load64 q 64', b'if x == off goto bad\nx = load64 q 64'),
            (b'vdChannel', b'store64 q x 64', b'store64 q x 72'),
            (b'vdChannel', b'store64 q off 72', b'store64 q off 88'),
            (b'vdChannel', b'store64 q 0 80', b'store64 q 1 80'),
        ])

    def test_commit_and_scope_survive_replanning(self):
        for law, source, replacement, plan, changed in [
            ('VolumeCommitChecked', 'call devVolume 5 off', 'call devVolume 4 off',
             'cdevVolume (lit 0x5)', 'cdevVolume (lit 0x4)'),
            ('VolumeScopeChecked', 'call nsKind root path', 'call nsKind path root',
             'cnsInside root path17', 'cnsInside path17 root'),
        ]:
            with self.subTest(law=law):
                baseline = self._valid_frame('VolumeWrite')
                for file, old, new in [('VolumeWrite', source, replacement),
                                       ('VolumeWriteFlow', plan, changed)]:
                    path = self.cwd / (file + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old.encode()), 1)
                    path.write_bytes(raw.replace(old.encode(), new.encode()))
                self._assert_repinned_rejected(baseline, law.encode())


class VolumeKVM(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        self.volume = self.cwd / 'store'
        self.volume.mkdir(mode=0o700)
        self.binary = test_machine.FormKernel.artifacts / 'form-kernel'
        self.args = [self.binary, '--kvm', '--report', '--memory', '512', '--volume', self.volume]

    def python(self, code, status=0):
        exe = '/usr/bin/python3'
        lib = Path(subprocess.check_output([exe, '-IBS', '-c',
                   'import sysconfig; print(sysconfig.get_path("stdlib"))'],
                   stdin=subprocess.DEVNULL, text=True, timeout=5,
                   env={'PATH': '/usr/bin:/bin'}).strip())
        self.assertEqual(lib.parent, Path('/usr/lib'))
        args = [*self.args, '--elf', exe, exe]
        for package in ('.', 'encodings'):
            for source in sorted((lib / package).glob('*.py')):
                args.extend(['--file', source, source])
        result = subprocess.run([*args, '--', exe, '-IBS', '-c', 'import os\n' + code],
                                stdin=subprocess.DEVNULL, capture_output=True, cwd=self.cwd,
                                timeout=45, env={'PATH': '/usr/bin:/bin'})
        self.assertEqual(result.returncode, status, result)
        self.assertTrue(result.stdout.endswith(f'Form Kernel: exit {status:#x} \n'.encode()), result)

    def test_round_trip(self):
        self.python('''
assert not os.listdir('/persist')
open('/tmp/transient', 'wb').close()
os.mkdir('/persistent')
open('/persistent/private', 'wb').close()
with open('/persist/early', 'wb') as f:
    f.write(bytes(range(256)) * 129)
os.mkdir('/persist/late')
os.rename('/persist/early', '/persist/late/data')
os.chmod('/persist/late/data', 0o640)
os.utime('/persist/late/data', ns=(12345678910, 1700000001123456789))
os.symlink('late/data', '/persist/link')
open('/persist/empty', 'wb').close()
os.mkdir('/persist/dir')
try:
    os.rename('/persist', '/tmp/moved')
except OSError:
    pass
else:
    raise AssertionError('immutable root renamed')
''')
        self.python('''
assert not os.path.exists('/tmp/transient')
assert not os.path.exists('/persistent')
assert os.readlink('/persist/link') == 'late/data'
st = os.stat('/persist/late/data')
assert (st.st_atime_ns, st.st_mtime_ns) == (12345678910, 1700000001123456789)
assert open('/persist/link', 'rb').read() == bytes(range(256)) * 129
assert os.stat('/persist/late/data').st_mode & 0o777 == 0o640
assert not os.listdir('/persist/dir')
assert os.stat('/persist/empty').st_size == 0
os.unlink('/persist/link')
os.rename('/persist/late', '/persist/renamed')
os.unlink('/persist/renamed/data')
os.rmdir('/persist/renamed')
os.rmdir('/persist/dir')
os.unlink('/persist/empty')
''')
        self.python("assert not os.listdir('/persist')")

    def test_explicit_sync_survives_failure(self):
        for operation in ('fsync', 'fdatasync'):
            with self.subTest(operation=operation):
                self.python(f'''
with open('/persist/item', 'wb', buffering=0) as f:
    f.write(b'{operation}')
    os.{operation}(f.fileno())
    f.write(b'not committed')
os._exit(7)
''', status=7)
                self.python(f"assert open('/persist/item', 'rb').read() == b'{operation}'")

    def test_archive_collision(self):
        exe = '/usr/bin/true'
        result = subprocess.run([*self.args, '--elf', exe, exe, '--file', '/persist/hidden', exe,
                                 '--', exe], cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertNotEqual(result.returncode, 0, result)

    def test_malformed_committed_image(self):
        self.python("open('/persist/file', 'wb').close()")
        entry = self.volume / 'form.volume'
        raw = entry.read_bytes()
        payload = raw[24:]
        self.assertEqual(vault_image(payload), raw)
        name = b'/persist/file'
        self.assertEqual(payload[:8], (0x31564d524f46).to_bytes(8, 'little'))
        self.assertEqual(payload[64:], name + bytes(56))
        # Preserve byte length so rejection cannot rely on a shorter read.
        exe = '/usr/bin/true'
        args = [*self.args, '--elf', exe, exe, '--', exe]
        self.addCleanup(entry.write_bytes, raw)
        # Negative control: a stale checksum must stop before guest boot.
        entry.write_bytes(raw[:-1] + b'\x01')
        self.assert_host_rejected(args)
        for reason, offset, changed in [
            ('escape', 64, b'/persist/../x'),
            ('embedded NUL', 64, b'/persist/a\0bc'),
            ('missing parent', 64, b'/persist/a/bb'),
            ('prefix', 64, b'/persistX/abc'),
            ('device', 16, (0x21b6).to_bytes(8, 'little')),
            ('size', 24, bytes([255]) * 8),
            ('nanoseconds', 40, (10**9).to_bytes(8, 'little')),
            ('footer', 64 + len(name) + 48, b'\x01'),
        ]:
            with self.subTest(reason=reason):
                broken = vault_image(payload[:offset] + changed + payload[offset + len(changed):])
                self.assertNotEqual(raw, broken)
                entry.write_bytes(broken)
                result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual(result.returncode, 126, result)
                self.assertIn(b'Form Kernel: invalid boot data', result.stdout, result)
                self.assertEqual(entry.read_bytes(), broken)
                self.assertFalse((self.volume / 'form.pending').exists())
        entry.write_bytes(raw)
        result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 0, result)

    def assert_host_rejected(self, args):
        result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertNotEqual(result.returncode, 0, result)
        self.assertIn(b'form-kernel: invalid supervisor or archive', result.stderr, result)
        self.assertNotIn(b'Form Kernel:', result.stdout, result)

    def test_failed_sync_discards_stage(self):
        self.python("open('/persist/old', 'wb').close()")
        image = self.volume / 'form.volume'
        old = image.read_bytes()
        # Exceed the 64 MiB stream budget after staging complete rows.
        self.python("""
os.unlink('/persist/old')
block = b'x' * (1 << 20)
for i in range(65):
    with open('/persist/' + str(i), 'wb', buffering=0) as f:
        assert f.write(block) == len(block)
        if i == 64:
            try:
                os.fsync(f.fileno())
            except OSError as exc:
                assert exc.errno == 5
            else:
                raise AssertionError('oversized volume committed')
os._exit(7)
""", status=7)
        self.assertEqual(image.read_bytes(), old)
        pending = self.volume / 'form.pending'
        self.assertGreater(pending.stat().st_size, 1 << 20)
        self.python("assert os.listdir('/persist') == ['old']")
        self.assertFalse(pending.exists())

    def test_sqlite_reopen(self):
        exe = '/usr/bin/sqlite3'
        args = [arg for arg in self.args if arg != '--report']
        for sql, expected in [
            ('''PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;
                CREATE TABLE ledger(id INTEGER PRIMARY KEY, value TEXT UNIQUE);
                BEGIN IMMEDIATE;
                INSERT INTO ledger VALUES (1,'saved'),(2,'second'); COMMIT;''', b'delete\n'),
            ('''BEGIN IMMEDIATE; DELETE FROM ledger WHERE id=1;
                INSERT INTO ledger VALUES (3,'temporary');
                SELECT value FROM ledger ORDER BY id; ROLLBACK;''', b'second\ntemporary\n'),
            ('''SELECT id,value FROM ledger ORDER BY id;
                PRAGMA integrity_check;''', b'1|saved\n2|second\nok\n'),
        ]:
            result = subprocess.run([*args, '--elf', exe, exe, '--', exe, '-init', '/dev/null',
                                     '-batch', '-bail', '/persist/db', sql], cwd=self.cwd,
                                    stdin=subprocess.DEVNULL, capture_output=True, timeout=45,
                                    env={'PATH': '/usr/bin:/bin'})
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, expected, b''))

    def test_replace_and_reopen(self):
        self.python("with open('/persist/live', 'wb') as f: f.write(b'old')")
        self.python('''
with open('/persist/live', 'rb') as old:
    with open('/persist/new', 'wb') as f:
        f.write(b'new')
    os.replace('/persist/new', '/persist/live')
    assert old.read() == b'old'
    assert open('/persist/live', 'rb').read() == b'new'
''')
        self.python('''
assert os.listdir('/persist') == ['live']
assert open('/persist/live', 'rb').read() == b'new'
''')

    def test_exclusive_and_explicit_grant(self):
        self.python("open('/persist/private', 'wb').close()")
        image = self.volume / 'form.volume'
        original = image.read_bytes()
        other = self.cwd / 'other'
        other.mkdir(mode=0o700)
        exe = '/usr/bin/true'
        granted = self.args
        fd = os.open(self.volume, os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.assert_host_rejected([*granted, '--elf', exe, exe, '--', exe])
            self.args = granted[:-2]
            self.python("assert not os.path.lexists('/persist')")
            self.args = [*granted[:-1], other]
            self.python("assert not os.listdir('/persist'); open('/persist/other', 'wb').close()")
            self.python("assert os.listdir('/persist') == ['other']")
            self.assertEqual(image.read_bytes(), original)
        finally:
            self.args = granted
            os.close(fd)
        self.python("assert os.listdir('/persist') == ['private']")
