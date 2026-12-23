"""Strict host frame mutations. Never execute mutated code."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
FORM = os.environ.get('FORM', ROOT.parents[1] / 'form')


class EgressBudgetAdmission(unittest.TestCase):
    def test_repinned(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        for source in ROOT.glob('*.form'):
            (work / source.name).write_bytes(source.read_bytes())
        profile = work / 'HostProfile.form'
        original = profile.read_bytes()
        frame = work / 'frame'

        def check():
            pin = hashlib.sha256(profile.read_bytes()).hexdigest()
            return subprocess.run([FORM, '--proof-frame', 'Egress.form', frame,
                                   '--architecture', pin], cwd=work,
                                  capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        mutations = [
            ('iov-limit', 'store64 vec n 8', 'store64 vec used 8',
             ('(lit 0x8) n\n      (write64 ngMsg', '(lit 0x8) used\n      (write64 ngMsg')),
            ('charge', 'used = used + r', 'used = used + n',
             ('(plus used r)', '(plus used n)')),
            ('oversize', 'r > n goto broken', 'r > used goto broken',
             ('(lt n r', '(lt used r')),
        ]
        declaration = 'EgressBudgetChecked'
        for name, old, new, plan in mutations:
            with self.subTest(name=name):
                profile.write_bytes(original)
                for module, edit in [('Egress', (old, new)), ('EgressFlow', plan)]:
                    path = ROOT / (module + '.form')
                    text = path.read_text()
                    if edit:
                        self.assertIn(edit[0], text)
                        text = text.replace(*edit, 1)
                    (work / path.name).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                self.assertEqual(frame.read_bytes(), good)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module Egress [0-9a-f]{64}$',
                                         b'module Egress ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
