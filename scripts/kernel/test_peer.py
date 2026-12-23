"""Check Peer proof frames only. Never execute controller code."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class Peer(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name).resolve()
        for name in ('HostProfile', 'Words', 'Peer', 'PeerFlow', 'PeerLaw'):
            shutil.copy(HERE / (name + '.form'), self.cwd)
        self.profile = self.cwd / 'HostProfile.form'

    def compile(self):
        pin = hashlib.sha256(self.profile.read_bytes()).hexdigest()
        return subprocess.run([FORM, '--proof-frame', '--architecture', '2:' + pin, 'Peer.form', 'frame'],
                              cwd=self.cwd, capture_output=True, timeout=30)

    def test_repinned_rejection(self):
        valid = self.compile()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.profile.read_bytes()
        source = self.cwd / 'Peer.form'
        flow = self.cwd / 'PeerFlow.form'
        code, plan = source.read_text(), flow.read_text()
        for old, new, decl, both in (
                ('0x0010ee00000805ba', '0x00108e00000805ba', 'PeerGatesChecked',
                 ('0x10ee00000805ba', '0x108e00000805ba')),
                ('0x00108e00000805c8', '0x00108e00000805ce', 'PeerGatesChecked',
                 ('0x108e00000805c8', '0x108e00000805ce')),
                ('store16 s 527', 'store16 s 511', 'ArchFlow_peerTables', None),
                ('store64 cfg gpa 40', 'store64 cfg gpa 48', 'ArchFlow_peerLaunch', None),
                ('peerJoin vm', 'peerJoin cpu', 'ArchFlow_peerCapture', None),
                ('active != 0', 'active == 0', 'ArchFlow_peerPortal', None),
                ('active != 0', 'active == 0', 'PeerExclusiveChecked',
                 ('eq active z (launch buf gpa publish) bad', 'eq active z bad (launch buf gpa publish)')),
                ('peerJoin vm\nif r != 1', 'peerJoin vm\nif r != 0', 'PeerJoinedChecked',
                 ('join vm (gate one', 'join vm (gate z')),
                ('store64 cfg 0 40', 'store64 cfg 0 48', 'PeerJoinedChecked',
                 ('release := store cfg (lit 0x28)', 'release := store cfg (lit 0x30)')),
                ('publish:\nif x != 1', 'publish:\nif x != 0', 'PeerExclusiveChecked',
                 ('eq r one (store buf', 'eq r z (store buf'))):
            with self.subTest(decl=decl):
                self.assertEqual(code.count(old), 1)
                source.write_text(code.replace(old, new))
                if both:
                    self.assertEqual(plan.count(both[0]), 1)
                flow.write_text(plan.replace(*both) if both else plan)
                self.profile.write_bytes(profile)
                stale = self.compile()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Peer [0-9a-f]{64}$',
                                         b'module Peer ' + digest[1], profile)
                self.assertEqual(count, 1)
                self.profile.write_bytes(updated)
                rejected = self.compile()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
