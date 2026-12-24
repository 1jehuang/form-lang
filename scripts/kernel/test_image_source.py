"""Require the standalone host frame and reject matched source/plan changes."""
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


class ImageSource(unittest.TestCase):
    def test_host_frame(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Words', 'ImageSource', 'ImageSourceFlow', 'ImageSourceLaw', 'HostProfile'):
                shutil.copy(HERE / (name + '.form'), root)
            profile = root / 'HostProfile.form'
            pins = profile.read_text()
            frame = root / 'frame'

            def admit():
                pin = hashlib.sha256(profile.read_bytes()).hexdigest()
                return subprocess.run([FORM, '--proof-frame', '--architecture', '2:' + pin,
                                       'ImageSource.form', 'frame'], cwd=root, capture_output=True,
                                      text=True, timeout=30)

            good = admit()
            self.assertEqual(good.returncode, 0, good.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for proc, code, plan in (
                    ('Select', ('if marker != 0', 'if path != 0'), ('eq marker z', 'eq path z')),
                    ('Resolve', ('if count != 0', 'if marker != 0'), ('eq n z', 'eq marker z')),
                    ('Resolve', ('store64 table path 8', 'store64 table exe 8'),
                     ('(lit 0x8) path', '(lit 0x8) guest')),
                    ('Tag', ('if files != 1', 'if files != 2'),
                     ('eq files (lit 0x1)', 'eq files (lit 0x2)'))):
                with self.subTest(change=code):
                    for name, edit in [('ImageSource', code), ('ImageSourceFlow', plan)]:
                        path = root / (name + '.form')
                        before, after = (HERE / path.name).read_text().split('input' + proc, 1)
                        self.assertIn(edit[0], after)
                        path.write_text(before + 'input' + proc + after.replace(*edit, 1))
                    profile.write_text(pins)
                    stale = admit()
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                                          stale.stderr.strip())
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_text(re.sub(r'(?m)^module ImageSource [0-9a-f]{64}$',
                                              'module ImageSource ' + digest[1], pins))
                    rejected = admit()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertIn(f'declaration image{proc}Checked failed type checking', rejected.stderr)
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
