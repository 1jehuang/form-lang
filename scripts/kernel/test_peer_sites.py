"""Check PeerSites proof frames only. Never execute controller code."""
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


class PeerSites(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name).resolve()
        for name in ('HostProfile', 'Words', 'PeerSites', 'PeerSitesFlow', 'PeerSitesLaw'):
            shutil.copy(HERE / (name + '.form'), self.cwd)
        self.profile = self.cwd / 'HostProfile.form'

    def compile(self):
        pin = hashlib.sha256(self.profile.read_bytes()).hexdigest()
        return subprocess.run([FORM, '--proof-frame', '--architecture', '2:' + pin, 'PeerSites.form', 'frame'],
                              cwd=self.cwd, capture_output=True, timeout=30)

    def test_repinned_rejection(self):
        valid = self.compile()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.profile.read_bytes()
        source = self.cwd / 'PeerSites.form'
        flow = self.cwd / 'PeerSitesFlow.form'
        code, plan = source.read_text(), flow.read_text()
        for old, new, decl, both in (
                ('load16 text 0x5c3', 'load16 text 0x5c8', 'ArchFlow_peerSites', None),
                ('load16 text 0x5c3', 'load16 text 0x5c8', 'PeerSitesChecked',
                 ('read16 text (lit 0x5c3)', 'read16 text (lit 0x5c8)')),
                ('bytes < 0x66b', 'bytes < 0x66a', 'PeerSitesChecked', ('0x66b', '0x66a')),
                ('0x1005c3', '0x1005c8', 'PeerSyscallSite', ('0x1005c3', '0x1005c8'))):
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
                updated, count = re.subn(rb'(?m)^module PeerSites [0-9a-f]{64}$',
                                         b'module PeerSites ' + digest[1], profile)
                self.assertEqual(count, 1)
                self.profile.write_bytes(updated)
                rejected = self.compile()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
