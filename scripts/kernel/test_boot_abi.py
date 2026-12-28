"""Refreshing file digests alone must not admit a different boot or mount policy."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

if __package__:
    from .guest_admission import admit
else:
    from guest_admission import admit

K = Path(__file__).resolve().parent
FORM = K.parents[1] / 'form'


class RunQuota(unittest.TestCase):
    """Check the plans themselves, in addition to BootPolicy's source mutations."""

    def check_cut(self, module, cut, theorem, edits):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
            root = Path(scratch)
            for name in ('Words.form', 'SlotFlow.form', 'RunPagesFlow.form'):
                (root / name).write_bytes((K / name).read_bytes())
            fixture = K.parent / 'fixtures' / 'RunBudget.form'
            proof = fixture.read_text()
            (root / fixture.name).write_text(proof)
            line, = (i for i, decl in enumerate(proof.splitlines(), 1)
                     if decl == f'theorem {theorem}')
            failure = f'{fixture.name}:{line}: declaration {theorem} failed type checking\n'

            def check():
                return subprocess.run([FORM, '--check', fixture.name], cwd=root, text=True,
                                      capture_output=True, timeout=30)

            healthy = check()
            self.assertEqual(healthy.returncode, 0, healthy.stderr)
            self.assertIn(f'checked {theorem} by term', healthy.stdout + healthy.stderr)
            target = root / (module + '.form')
            original = target.read_text()
            marker = 'def ' + cut + ' '
            head, rest = original.split(marker)
            body, sep, tail = rest.partition('\ndef ')
            for before, after in edits:
                with self.subTest(cut=cut, change=after):
                    self.assertEqual(body.count(before), 1)
                    try:
                        target.write_text(head + marker + body.replace(before, after) + sep + tail)
                        bad = check()
                        self.assertEqual(bad.returncode, 1, bad.stderr)
                        self.assertEqual(bad.stderr, failure)
                    finally:
                        target.write_text(original)
            restored = check()
            self.assertEqual((restored.returncode, restored.stdout, restored.stderr),
                             (0, healthy.stdout, healthy.stderr))

    def test_resize_boundary(self):
        self.check_cut('SlotFlow', 'JFRa', 'QuotaFirst', [
            ('lt limit used full ordinary', 'lt used limit ordinary full'),  # deny equality
            ('(lit 0x5)', '(lit 0x4)'),
            ('(lit 0xc)', '(lit 0xb)'),
            ('(lit 0x1c)', '(lit 0x1b)'),
            ('eq v node check ordinary', 'eq v node ordinary check'),
            ('pages node size', 'pages node prev'),
            ('lt limit used full ordinary',
             'lt limit used (write64 node (lit 0x10) size full) ordinary'),
        ])

    def test_lifetime_charge(self):
        self.check_cut('RunPagesFlow', 'JRunPages', 'ChargeOnce', [
            ('plus n (lit 0xfff)', 'plus n (lit 0xffe)'),
            ('(charge size)) (charge n)', '(charge n)) (charge size)'),
            ('read64 v (lit 0x28)', 'read64 v (lit 0x0)'),  # pathname, not inode
            ('atSlot i', 'atSlot next'),
            ('lt next (lit 0x10000)', 'lt next (lit 0xffff)'),
            ('eq k next', 'eq k i'),
            ('lt limit size', 'lt size limit'),
        ])


class BootPolicy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Check the intact production profile once. Each negative below must
        # then fail at its own named gate, not a missing or stale peer.
        cls.checked, _ = admit(K, FORM)

    def challenge(self, stem, edits):
        root = stem + '.form'
        text = (K / root).read_bytes()
        profile = (K / 'Architecture.form').read_text()
        self.assertTrue(profile.startswith('architecture 2\nmodule Entry '))
        original, = re.findall(rf'^module {stem} ([0-9a-f]{{64}})$', profile, re.M)
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
            tmp = Path(scratch)
            for peer in K.glob('*.form'):
                (tmp / peer.name).write_bytes(peer.read_bytes())
            stale = 'architecture source closure differs; computed SHA256: '

            def check():
                return subprocess.run([FORM, '--check', root], cwd=tmp, text=True,
                                      capture_output=True, timeout=600)

            for proc, old, new, proof, *plan in edits:
                with self.subTest(proc=proc, change=new):
                    decl = proof if plan else 'ArchFlow_' + proof
                    self.assertIn('checked ' + decl + ' by term', self.checked)
                    head, rest = text.decode().split('\nproc ' + proc, 1)
                    body, tail = rest.split('\nend\n', 1)
                    self.assertEqual(body.count(old), 1)
                    mutated = (head + '\nproc ' + proc + body.replace(old, new) + '\nend\n' + tail).encode()
                    (tmp / root).write_bytes(mutated)
                    if plan:
                        (unit, before, after), = plan
                        name = unit + '.form'
                        original_plan = (K / name).read_text()
                        self.assertEqual(original_plan.count(before), 1)
                        (tmp / name).write_text(original_plan.replace(before, after))
                    pin = tmp / 'Architecture.form'
                    pin.write_text(profile)
                    mismatch = check()
                    self.assertEqual(mismatch.returncode, 1)
                    match = re.fullmatch(stale + r'([0-9a-f]{64})\n', mismatch.stderr)
                    self.assertIsNotNone(match, mismatch.stderr)
                    digest = match[1]
                    self.assertNotEqual(digest, original)
                    pin.write_text(profile.replace(original, digest))
                    bad = check()
                    if plan:
                        (tmp / name).write_text(original_plan)
                    self.assertEqual(bad.returncode, 1, bad.stderr)
                    self.assertEqual(bad.stderr, f'declaration {decl} failed type checking\n')

    def test_lifetime(self):
        # The identical newc process may come from the disk or a metered
        # archive. Neither its executable nor its command text selects policy.
        self.challenge('Supervisor', [
            ('kCheckBudget', 'ticks < max', 'ticks <= max', 'kCheckBudget'),
            ('kCheckBudget', 'max != 3000', 'max == 3000', 'kCheckBudget'),
            ('kCheckBudget', 'load64 p 72', 'load64 p 80', 'kCheckBudget'),
            ('kCheckBudget', 'msg != 1', 'msg == 1', 'kCheckBudget'),
            ('kCheckBudget', 'load64 p 128', 'load64 p 120', 'kCheckBudget'),
            ('kCheckBudget', 'msg == 0', 'msg != 0', 'kCheckBudget'),
            ('kCheckBudget', 'msg - 824', 'msg - 825', 'kCheckBudget'),
            ('kCheckBudget', 'msg == 2', 'msg == 1', 'kCheckBudget'),
            ('kCheckBudget', 'kFinish 124', 'kFinish 0', 'kCheckBudget'),
            ('kCheckBudget', 'msg - 824', 'msg - 825', 'lifetimeChecked',
             ('TrapFlow', 'sat cmd (lit 0x338)', 'sat cmd (lit 0x339)')),
            ('kCheckBudget', 'msg == 2', 'msg == 1', 'lifetimeChecked',
             ('TrapFlow', 'eq source (lit 0x2) done expire', 'eq source (lit 0x1) done expire')),
            ('kCheckBudget', 'kFinish 124', 'kFinish 0', 'lifetimeChecked',
             ('TrapFlow', 'halt (lit 0x7c) (fun (c : V) => done)',
              'halt (lit 0x0) (fun (c : V) => done)')),
        ])

    def test_command(self):
        self.challenge('Supervisor', [
            ('kernelStart', 'call bootCommand info ptr', 'call bootCommand info high', 'kernelStart_memory'),
            ('bootCommand', 'flags == 13 goto region', 'flags != 13 goto region', 'bootCommand'),
            ('bootCommand', 'flags != 4109', 'flags == 4109', 'bootCommand'),
            ('bootCommand', 'flags == 13 goto text', 'flags != 13 goto text', 'bootCommand'),
            ('bootCommand', 'base + 0x111000', 'base + 0x11000', 'bootCommand'),
            ('bootCommand', 'base + 64', 'base + 32', 'bootCommand'),
            ('bootCommand', 'base + 1024', 'base + 2048', 'bootCommand'),
            ('bootCommand', 'i >= 2048', 'i > 2048', 'bootCommand_scan'),
            ('bootCommand', 'byte == 9', 'byte == 10', 'bootCommand_scan'),
            ('bootCommand', 'state start 128', 'state start 120', 'bootCommand_scan'),
            ('bootCommand', 'i >= 2048', 'i >= 2049', 'bootCmdStep',
             ('TrapFlow', 'lt i (lit 0x800) (read8', 'lt i (lit 0x801) (read8')),
        ])
        self.challenge('GroupView', [
            ('cgView', 'x = load64 p 72', 'x = load64 p 80', 'cgView'),
            ('cgView', 'if x != 1 goto line', 'if x == 1 goto line', 'cgView'),
            ('cgView', 'p = load64 p 128', 'p = load64 p 120', 'cgView'),
        ])

    def test_boot(self):
        self.challenge('Archive', [
            ('imageBoot', 'store64 state 1 72', 'store64 state 0 72', 'imageBoot'),
            ('newcClear', 'n < 8', 'n < 7', 'newcClear_scan'),
        ])
        self.challenge('Identity', [
            ('imageUid', 'initrd == 1', 'initrd == 0', 'imageUid'),
            ('imageUid', 'return 10001', 'return 0', 'imageUid'),
        ])

    def test_descriptors(self):
        self.challenge('Open', [
            ('fdOpen', 'flags & 0x2b0000', 'flags & 0x290000', 'fdOpen'),
        ])
        self.challenge('Fd', [
            ('fdEntry', 'num & 0x200000', 'num & 0x100000', 'fdEntry'),
        ])
        self.challenge('Event', [
            ('evCtl', 'fdEntry fd', 'fdEntry p', 'evCtl'),
        ])
        self.challenge('Stat', [
            ('statCall', 'ino = load64 node 40', 'ino = load64 node 32', 'statCall_vnode'),
            ('statWrite', 'ok = load64 kind 56', 'ok = load64 kind 48', 'statWrite_aligned'),
        ])

    def test_mounts(self):
        self.challenge('ApiMount', [
            ('mtMount', 'uid != 0', 'uid == 0', 'mtMount'),
            ('mtInstall', 'dev != 6', 'dev != 0', 'mtInstall'),
            ('mtInstall', 'old == 0 goto busy\nslot = a + 120', 'old != 0 goto busy\nslot = a + 120', 'mtInstall'),
        ])
        # Snapshots now belong to open descriptions, not fd indices.
        self.challenge('ProcFile', [
            ('procFile', 'store64 h desc 16', 'store64 h node 16', 'procFile_render'),
            ('procSlot', 'h = h + 32', 'h = h + 16', 'procSlot_scan'),
        ])
        self.challenge('ProcIdentity', [
            ('piStatus', 'load64 leader 8', 'load64 leader 32', 'piStatus_show'),
            ('piCount', 's == 4', 's == 5', 'piCount_scan'),
        ])

    def test_cgroup_procs(self):
        self.challenge('GroupTask', [
            ('cgLive', 'x == 4', 'x == 5', 'cgLive'),
        ])
        self.challenge('GroupView', [
            ('cgView', 'x = call cgLive t\nif x == 0 goto skip',
             'x = call cgLive t\nif x != 0 goto skip', 'cgView_list'),
        ])

    def test_initial_filesystems(self):
        self.challenge('ApiMount', [
            ('mtTarget', 'live != node', 'live == node', 'mtTarget'),
            ('mtWrite', '0x100000001', '0x100000000', 'mtWrite'),
            ('runBirth', 'k = k - 1', 'k = k - 0', 'runBirth'),
            ('apiCreate', 'v != 1', 'v == 1', 'apiCreate'),
        ])
        self.challenge('Open', [
            ('fdOpen', 'check == 1 goto missing', 'check == 0 goto missing', 'fdOpen_lookup'),
        ])
        self.challenge('ProcBoot', [
            ('procUuid', 'v = v | 64', 'v = v | 32', 'procUuid'),
            ('procUuid', 'if v != 1 goto bad', 'if v == 1 goto bad', 'procUuid'),
        ])
        self.challenge('Fd', [
            ('runPages', 'n = n + 4095', 'n = n + 4094', 'runPages_scan'),
            ('fdResize', 'used > pages', 'used >= pages', 'fdResize_approved'),
        ])
        self.challenge('StorageStats', [
            ('storageStats', 'runPages 0 0', 'runPages 0 1', 'storageStats'),
            ('storageStats', 'mtWrite 5', 'mtWrite 6', 'storageStats'),
        ])

    def test_persistent_mount(self):
        # Minor 25 occupies the last peer slot, never a bind slot.
        self.challenge('StorageStats', [
            ('storageStats', 'value == 24 goto persistent', 'value == 23 goto persistent', 'StorageMountChecked',
             ('StorageStatsFlow', 'eq mount (lit 0x18) (persist', 'eq mount (lit 0x17) (persist')),
        ])
        self.challenge('TreeOpen', [
            ('bvGroup', 'if minor > 25 goto none', 'if minor > 26 goto none', 'BVGroupExactChecked',
             ('MountPeerFlow', 'lt (lit 0x19) minor (ret z)', 'lt (lit 0x1a) minor (ret z)')),
            ('bvSwitch', 'if minor > 25 goto done', 'if minor > 26 goto done', 'BVSwitchExactChecked',
             ('MountPeerFlow', 'lt (lit 0x19) minor done', 'lt (lit 0x1a) minor done')),
            ('bvChange', 'if minor <= 25 goto scan', 'if minor <= 24 goto scan', 'BVDescendantsExactChecked',
             ('MountPeerFlow', 'lt (lit 0x19) child', 'lt (lit 0x18) child')),
            ('persistStats', 'blocks = 960', 'blocks = 959', 'PersistStartChecked',
             ('MountDisk', 'scan buf first limit (lit cawBlocks) (lit 0x20)))\n',
              'scan buf first limit (lit 0x3bf) (lit 0x20)))\n')),
            ('persistStats', 'files = 32', 'files = 31', 'PersistStartChecked',
             ('MountDisk', 'scan buf first limit (lit cawBlocks) (lit 0x20)))\n',
              'scan buf first limit (lit cawBlocks) (lit 0x1f)))\n')),
            ('persistStats', 't = t + 4095', 't = t + 4094', 'PersistStepChecked',
             ('MountDisk', 'sat blocks (shr (plus n (lit 0xfff))',
              'sat blocks (shr (plus n (lit 0xffe))')),
            ('persistStats', 't <= 2048', 't <= 2049', 'PersistStepChecked',
             ('MountDisk', 'lt (lit 0x800) n\n', 'lt (lit 0x801) n\n')),
            ('persistStats', 't > 3932160', 't > 3932161', 'PersistStepChecked',
             ('MountDisk', 'lt (lit cawLimit) n (live z)', 'lt (lit 0x3c0001) n (live z)')),
            ('persistStats', 'store64 buf blocks 32', 'store64 buf blocks 24', 'persistStats_scan'),
            ('mtDisk', 'store32 p 25 20', 'store32 p 24 20', 'MtDiskFields',
             ('MountDisk', 'let sb := write32 p (lit 0x14) (lit 0x19)',
              'let sb := write32 p (lit 0x14) (lit 0x18)')),
            ('mtDisk', 'call mtPeer p 25', 'call mtPeer p 24', 'MtDiskIdentity',
             ('MountDisk', 'mtPeer p (lit 0x19) (fun', 'mtPeer p (lit 0x18) (fun')),
            ('mtDisk', 'store64 p 0x127f 144', 'store64 p 0x107f 144', 'MtDiskNamespace',
             ('MountDisk', '(lit 0x127f) send);', '(lit 0x107f) send);')),
            ('mtDiskText', '0x7366727462 6', '0x7366727462 5', 'MtDiskStrings',
             ('MountDisk', '(lit 0x7366727462) (lit 0x6) (check root)',
              '(lit 0x7366727462) (lit 0x5) (check root)')),
            ('mtDiskText', 'if n > 530', 'if n > 531', 'MtDiskSource',
             ('MountDisk', 'overflow (lt (lit 0x212) n', 'overflow (lt (lit 0x213) n')),
            ('mtDiskText', 'store8 slot 0 12', 'store8 slot 0 11', 'MtDiskSource',
             ('MountDisk', 'write8 slot (lit 0xc) z', 'write8 slot (lit 0xb) z')),
            ('mtDiskText', 'store32 p t 124', 'store32 p t 120', 'mtDiskText_source'),
        ])

    def test_device_filter(self):
        self.challenge('NlSocket', [
            ('nlBind', 'groups > 3', 'groups > 7', 'nlBind'),
            ('nlMembership', 'value > 2 goto invalid', 'value > 3 goto invalid', 'nlMembership'),
            ('ueVerdict', 'x = k + 4', 'x = k + 3', 'ueVerdict_scan'),
            ('ueVerdict', 'if no >= count', 'if no > count', 'ueVerdict_scan'),
            ('ueVerdict', 'acc = acc & k', 'acc = acc | k', 'ueVerdict_scan'),
            ('ueVerdict', 'if op != 6', 'if op == 6', 'ueVerdict_step'),
        ])
        self.challenge('NlData', [
            ('nlSetting', 'if opt == 26', 'if opt == 25', 'nlSetting'),
            ('ueCheck', 'jf >= count', 'jf > count', 'ueCheck_scan'),
            ('ueCheck', 'op == 84', 'op == 85', 'ueCheck_scan'),
            ('uePolicy', 'n != 16', 'n != 15', 'uePolicy'),
            ('uePolicy', 'count > 64', 'count > 65', 'uePolicy'),
            ('uePolicy', 'delta >= 8192', 'delta > 8192', 'uePolicy'),
            ('uePolicy', 'userOk insns bytes 0', 'userOk insns count 0', 'uePolicy'),
            ('uePolicy', 'ueCheck source count', 'ueCheck insns count', 'uePolicy'),
            ('uePolicy', 'call kCopy target source bytes', 'call kCopy target insns bytes', 'uePolicy'),
            ('uePolicy', 'store64 sock count 480', 'store64 sock count 472', 'uePolicy'),
            ('uePolicy', 'store64 sock 0 480', 'store64 sock 0 472', 'uePolicy'),
        ])
        self.challenge('SockOpts', [
            ('optionCall', 'opt == 26 goto membership', 'opt == 25 goto membership', 'optionCall_select'),
            ('optionCall', 'value == 0 goto nlReceive', 'value != 0 goto nlReceive', 'optionCall_select'),
        ])

    def test_change_events(self):
        self.challenge('ProcFile', [
            ('procPush', 'tag == 6 goto event', 'tag == 5 goto event', 'procPush'),
        ])
        self.challenge('NlSocket', [
            ('uePublish', 'x != 15', 'x != 0', 'uePublish_walk'),
            ('uePublish', 'store64 p size 24', 'store64 p size 32', 'uePublish_walk'),
            ('uePublish', 'x = x & 1', 'x = x & 2', 'uePublish_walk'),
            ('uePublish', 'dest = p - x', 'dest = x - p', 'uePublish_walk'),
            ('uePublish', 'size = load64 p 480', 'size = load64 p 472', 'uePublish_walk'),
            ('uePublish', 'if size == 0 goto next', 'if size != 0 goto next', 'uePublish_walk'),
            ('uePublish', 'call kCopy dest buf size', 'call kCopy dest buf n', 'uePublish_walk'),
            ('ueWrite', 'n > 164', 'n > 163', 'ueWrite'),
        ])
        self.challenge('SockOpts', [
            ('optionCall', 'load32 sock 48', 'load32 sock 44', 'optionCall_select'),
        ])
        self.challenge('GroupTask', [
            ('cgPulse', 'watchEvent node 2', 'watchEvent node 4', 'cgPulse_scan'),
        ])

    def test_mount_revision(self):
        self.challenge('ProcFile', [
            ('procEvent', 'return 0x4b', 'return 0x49', 'procEvent'),
            ('procFile', 'store64 h seen 24', 'store64 h seen 16', 'procFile_render'),
        ])
        self.challenge('ApiMount', [
            ('mtInstall', 'old = old + 1', 'old = old + 2', 'mtInstall'),
        ])

    def test_watch_moves_and_close(self):
        self.challenge('Notify', [
            ('watchMove', 'c = c + 1', 'c = c + 0', 'watchMove'),
        ])
        self.challenge('Fd', [
            ('fdDrop', 'watchEvent node 8', 'watchEvent node 16', 'fdDrop'),
        ])
        self.challenge('Exchange', [
            ('nsExchange entry dest', 'watchMove target b', 'watchMove target a', 'nsExchange'),
        ])

    def test_lock_quota(self):
        self.challenge('Platform', [
            ('pinMax', 'return 8388608', 'return 8388609', 'pinMax'),
            ('platformMem', 'hard > cap', 'hard < cap', 'platformMem'),
        ])
        self.challenge('Locks', [
            ('pinSpan', 'if size > 2048', 'if size > 2049', 'pinSpan_scan'),
            ('pinBook', 'if root != x', 'if root == x', 'pinBook'),
            ('pinBook', 'store64 book 0', 'store64 book 1', 'pinBook'),
            ('pinExec', 'if x != 0', 'if x == 0', 'pinExec'),
            ('pinTouch', 'pgFault pos 4', 'pgFault pos 6', 'pinTouch_scan'),
            ('pinLock', 'if lazy != 0', 'if lazy == 0', 'pinLock'),
            ('rangeMemCall', 'nr == 440', 'nr == 441', 'rangeMemCall'),
            # Change the code and the implementation-shaped term together.
            # The separate all-paths law must still reject double the quota.
            ('pinRoom', 'bytes >> 12', 'bytes >> 11', 'PinCapacityGuard',
             ('PinFlow', 'lt (shr bytes (lit 0xc))', 'lt (shr bytes (lit 0xb))')),
        ])

    def test_lock_release(self):
        self.challenge('GuestResidency', [
            ('residencySync', 'flags & 2', 'flags & 1', 'residencySync'),
        ])
        self.challenge('Pages', [
            ('vmDiscard', 'flags != 0 goto locked', 'flags == 0 goto locked', 'vmDiscard_check'),
            ('vmFree', 'if result == 0', 'if result != 0', 'vmFree'),
        ])
        self.challenge('Replace', [
            ('replaceCall', 'call pinExec\ncall robustExit', 'call robustExit\ncall pinExec', 'replaceCall'),
        ])
        self.challenge('Memory', [
            ('memMap', 'call pinDrop a n', 'call pinDrop a a', 'memMap_done'),
        ])
        self.challenge('Move', [
            ('moveCall', 'pinBusy src old', 'pinBusy src size', 'moveCall'),
        ])

    def test_pid1(self):
        self.challenge('Task', [
            ('taskInit', 'store64 t 1 8', 'store64 t 2 8', 'taskInit'),
            ('taskRetire', 'pid != 1', 'pid != 2', 'taskRetire_next'),
            ('taskRetire', 'status >> 8', 'status >> 7', 'taskRetire_next'),
            ('taskRetire', 'result + 128', 'result + 127', 'taskRetire_next'),
        ])


if __name__ == '__main__':
    unittest.main()
