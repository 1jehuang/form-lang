"""Check Peer proof frames only. Never execute controller code."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class Peer(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name).resolve()
        self.profile = stage_host(self.cwd)

    def compile(self):
        pin = architecture(self.profile)
        return subprocess.run([FORM, '--proof-frame', '--architecture', pin, 'Peer.form', 'frame'],
                              cwd=self.cwd, capture_output=True, timeout=120)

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
                ('if id >= count', 'if id > count', 'ArchFlow_peerSelect', None),
                ('off & 8191', 'off & 4095', 'PeerSelectionChecked',
                 ('band off (lit 0x1fff)', 'band off (lit 0xfff)')),
                ('if count > 96', 'if count > 97', 'PeerSelectionChecked',
                 ('lt (lit 0x60) count', 'lt (lit 0x61) count')),
                ('if count > 96', 'if count > 16', 'PeerSelectionChecked',
                 ('lt (lit 0x60) count', 'lt (lit 0x10) count')),
                ('off >= 778240', 'off >= 245760', 'PeerSelectionChecked',
                 ('lt off (lit 0xbe000)', 'lt off (lit 0x3c000)')),
                ('off >> 13', 'off >> 14', 'PeerSelectionChecked',
                 ('shr off (lit 0xd)', 'shr off (lit 0xe)')),
                ('off & 8191', 'off & 16383', 'PeerSelectionChecked',
                 ('band off (lit 0x1fff)', 'band off (lit 0x3fff)')),
                ('p = buf + 1024', 'p = buf + 4096', 'PeerGatesChecked',
                 ('plus buf (lit 0x400)', 'plus buf (lit 0x1000)')),
                ('p = buf + 2048', 'p = buf + 8192', 'PeerGatesChecked',
                 ('plus buf (lit 0x800)', 'plus buf (lit 0x2000)')),
                ('x = gpa + 1024', 'x = gpa + 4096', 'PeerGatesChecked',
                 ('plus gpa (lit 0x400)', 'plus gpa (lit 0x1000)')),
                ('x = gpa + 2048', 'x = gpa + 8192', 'PeerGatesChecked',
                 ('plus gpa (lit 0x800)', 'plus gpa (lit 0x2000)')),
                ('x = gpa + 8192', 'x = gpa + 16384', 'PeerGatesChecked',
                 ('plus gpa (lit 0x2000)', 'plus gpa (lit 0x4000)')),
                ('p = lane + 128', 'p = lane + 112', 'ArchFlow_peerLaunch', None),
                ('store16 s 527', 'store16 s 511', 'ArchFlow_peerTables', None),
                ('store64 lane gpa 104', 'store64 lane gpa 112', 'ArchFlow_peerLaunch', None),
                ('peerJoin vm lane', 'peerJoin cpu lane', 'ArchFlow_peerCapture', None),
                ('active != 0', 'active == 0', 'ArchFlow_peerPortal', None),
                ('active != 0', 'active == 0', 'PeerExclusiveChecked',
                 ('eq active z (launch buf gpa lane publish) bad', 'eq active z bad (launch buf gpa lane publish)')),
                ('peerJoin vm lane\nif r != 1', 'peerJoin vm lane\nif r != 0', 'PeerJoinedChecked',
                 ('join vm lane (gate one', 'join vm lane (gate z')),
                ('store64 lane 0 104', 'store64 lane 0 112', 'PeerJoinedChecked',
                 ('release := store lane (lit 0x68)', 'release := store lane (lit 0x70)')),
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
