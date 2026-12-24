"""Check both decoder cuts and repinned procedure+flow mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = Path(os.environ.get('FORM', HERE.parents[1] / 'form')).resolve()


class NewcName(unittest.TestCase):
    def test_suffix(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for path in HERE.glob('*.form'):
                shutil.copyfile(path, root / path.name)
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'NewcName.form', frame],
                                      cwd=root, capture_output=True, text=True, timeout=600)

            result = check()
            self.assertEqual(result.returncode, 0, result.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for kind, dst in [('Name', 'rdNameOut'), ('Link', 'dst')]:
                with self.subTest(kind=kind):
                    for file, old, new in [
                        ('NewcName', f'store8 {dst} 0', f'store8 {dst} 1'),
                        ('NewcNameFlow', 'write8 out z z' if kind == 'Name' else 'write8 dst z z',
                         'write8 out z one' if kind == 'Name' else 'write8 dst z one'),
                    ]:
                        path = root / (file + '.form')
                        source = (HERE / path.name).read_text()
                        self.assertEqual(source.count(old), 1)
                        path.write_text(source.replace(old, new))
                    profile = root / 'Architecture.form'
                    original = (HERE / profile.name).read_text()
                    profile.write_text(original)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module NewcName [0-9a-f]{64}$',
                                             'module NewcName ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration Newc{kind}SuffixChecked failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
