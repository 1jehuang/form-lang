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


class EgressAdmission(unittest.TestCase):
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
        cases = [
            ('lookup-only', 'ngConnect', 'ngPermit ip port 0', 'ngPermit ip port 1'),
            ('deny', 'ngConnect', 'if r == 0 goto denied', 'if r == 1 goto denied'),
            ('row-port', 'ngPermit_loop', 't = t ^ port', 't = t ^ ip'),
            ('row-empty', 'ngPermit_loop', 'if add != 1 goto bad', 'if add != 0 goto bad'),
            ('attempts', 'ngConnect_loop', 'handle >= 64', 'handle >= 65'),
            ('pool', 'ngConnect_loop', 'if i < 16 goto loop', 'if i < 17 goto loop'),
            ('destination', 'ngConnect_loop', 'store32 p ip 4', 'store32 p port 4'),
            ('peer', 'ngConnect_verify', 't != u goto broken', 't == u goto broken'),
            ('opcode', 'netIO', 'op == 16 goto connect', 'op == 17 goto connect'),
            ('handle', 'netIO_loop', 'if t == a goto found', 'if t == b goto found'),
            ('length', 'netIO_loop', 'n > 16384', 'n > 16385'),
            ('quota', 'netIO_loop', '16777216 - used', '16777217 - used'),
            ('clamp', 'netIO_loop', 'n <= t goto bounded', 'n >= t goto bounded'),
            ('peek', 'netIO_bounded', 'flags = 66', 'flags = 64'),
            ('oversize', 'netIO_charge', 'r > n goto broken', 'r > used goto broken'),
            ('charge', 'netIO_charge', 'used = used + r', 'used = used + n'),
        ]
        mutations = [(name, 'ArchFlow_' + cut, old, new, None)
                     for name, cut, old, new in cases]
        # Moving the plan with the implementation must still violate the law.
        mutations.extend([
            ('gate-and-plan', 'EgressGuardChecked', 'if r == 0 goto denied',
             'if r == 1 goto denied', ('eq r1 (lit 0x0)', 'eq r1 (lit 0x1)')),
            ('row-and-plan', 'EgressGuardChecked', 't = t ^ port', 't = t ^ ip',
             ('bxor t9 port', 'bxor t9 ip')),
            ('dispatch-and-plan', 'EgressDispatchChecked', 'op == 16 goto connect',
             'op == 17 goto connect', ('eq op (lit 0x10)', 'eq op (lit 0x11)')),
        ])
        for name, declaration, old, new, plan in mutations:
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
