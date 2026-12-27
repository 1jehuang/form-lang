"""Exact Policy admission and independent rejection after paired repinning."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class PolicyPage(unittest.TestCase):
    def test_cpu_limit_flows(self):
        for module, proc, guard in (('RunOptions', 'runOption', 'if rc > 96'),
                                    ('PeerBoot', 'peerBoot', 'if count > 96')):
            with self.subTest(module=module), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                profile = stage_host(root)
                source = root / (module + '.form')
                original = source.read_text()
                self.assertEqual(original.count(guard), 1)

                def admit():
                    return subprocess.run([FORM, '--proof-frame', '--architecture', architecture(profile),
                                           source.name, 'frame'], cwd=root, capture_output=True,
                                          text=True, timeout=120)

                good = admit()
                self.assertEqual(good.returncode, 0, good.stderr)
                frame = root / 'frame'
                before = frame.read_bytes()
                source.write_text(original.replace(guard, guard.replace('96', '16')))
                stale = admit()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                                      stale.stderr.strip())
                self.assertIsNotNone(digest, stale.stderr)
                pins, count = re.subn(rf'(?m)^module {module} [0-9a-f]{{64}}$',
                                      'module ' + module + ' ' + digest[1], profile.read_text())
                self.assertEqual(count, 1)
                profile.write_text(pins)
                rejected = admit()
                self.assertEqual(rejected.returncode, 1)
                self.assertIn(f'declaration ArchFlow_{proc} failed type checking', rejected.stderr)
                self.assertEqual(frame.read_bytes(), before)

    def test_policy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            profile = stage_host(root)
            pins = profile.read_text()
            frame = root / 'frame'
            inputs = {n: (root / n).read_text() for n in ('Policy.form', 'PolicyLaw.form', 'AdapterFlow.form')}

            def admit():
                pin = architecture(profile)
                return subprocess.run([FORM, '--proof-frame', '--architecture', pin,
                                       'Policy.form', 'frame'], cwd=root, capture_output=True,
                                      text=True, timeout=120)

            good = admit()
            self.assertEqual(good.returncode, 0, good.stderr)
            original = frame.read_bytes()
            for edits in (
                (('Policy', 'store64 p tasks 16', 'store64 p cpus 16'),
                 ('PolicyLaw', 'write64 p (lit 0x10) tasks\n', 'write64 p (lit 0x10) cpus\n')),
                (('Policy', 'if cpus >= 97', 'if cpus >= 17'),
                 ('PolicyLaw', 'eq cpus z bad (lt cpus (lit 0x61)',
                  'eq cpus z bad (lt cpus (lit 0x11)')),
                (('Policy', 'if tasks >= 257', 'if tasks >= 258'),
                 ('PolicyLaw', 'eq tasks z bad (lt tasks (lit 0x101)',
                  'eq tasks z bad (lt tasks (lit 0x102)')),
                (('AdapterFlow', '(lit 0x18)', '(lit 0x10)'),),
            ):
                for module, old, new in edits:
                    path = root / (module + '.form')
                    text = path.read_text()
                    if module == 'AdapterFlow':
                        start = text.index('def P_cpuCount')
                        self.assertIn(old, text[start:])
                        text = text[:start] + text[start:].replace(old, new, 1)
                    else:
                        self.assertEqual(text.count(old), 1)
                        text = text.replace(old, new)
                    path.write_text(text)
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
                for name, _, _ in edits:
                    path = root / (name + '.form')
                    path.write_text(inputs[path.name])


if __name__ == '__main__':
    unittest.main()
