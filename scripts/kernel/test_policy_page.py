"""Exact Policy admission and independent rejection after paired repinning."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class PolicyPage(unittest.TestCase):
    def test_policy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for module in ('Policy', 'PolicyLaw', 'AdapterFlow', 'Words', 'HostProfile'):
                shutil.copy(HERE / (module + '.form'), root)
            profile = root / 'HostProfile.form'
            pins = profile.read_text()
            frame = root / 'frame'

            def admit():
                pin = hashlib.sha256(profile.read_bytes()).hexdigest()
                return subprocess.run([FORM, '--proof-frame', '--architecture', '2:' + pin,
                                       'Policy.form', 'frame'], cwd=root, capture_output=True,
                                      text=True, timeout=30)

            good = admit()
            self.assertEqual(good.returncode, 0, good.stderr)
            original = frame.read_bytes()
            for module, edits in (
                    ('Policy', [('store64 p tasks 16', 'store64 p cpus 16')]),
                    ('PolicyLaw', [('(lit 0x10) tasks', '(lit 0x10) cpus')]),
                    ('AdapterFlow', [('(lit 0x18)', '(lit 0x10)')])):
                path = root / (module + '.form')
                text = path.read_text()
                if module == 'AdapterFlow':
                    prefix, body = text.split('def Plan_cpuCount')
                    text = prefix + 'def Plan_cpuCount' + body.replace(*edits[0], 1)
                else:
                    text = text.replace(*edits[0], 1)
                path.write_text(text)
                if module == 'Policy':
                    continue
                profile.write_text(pins)
                stale = admit()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r"architecture source closure differs; computed SHA256: ([0-9a-f]{64})", stale.stderr.strip())
                self.assertIsNotNone(digest, stale.stderr)
                profile.write_text(re.sub(r'(?m)^module Policy [0-9a-f]{64}$',
                                          'module Policy ' + digest[1], pins))
                rejected = admit()
                self.assertEqual(rejected.returncode, 1)
                self.assertIn('declaration PolicyPageChecked failed type checking', rejected.stderr)
                self.assertEqual(frame.read_bytes(), original)
                for name in ('Policy', 'PolicyLaw'):
                    shutil.copy(HERE / (name + '.form'), root)


if __name__ == '__main__':
    unittest.main()
