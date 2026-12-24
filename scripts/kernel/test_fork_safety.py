"""Run after the normal Form Kernel build. Never boot a mutated image."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parents[1]
FORM = ROOT / 'form'
LAUNCHER = ROOT / '.lake/serverless/form-kernel'


class ForkSafety(unittest.TestCase):
    def setUp(self):
        sandbox = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(sandbox.cleanup)
        self.cwd = Path(sandbox.name)

    def execute(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 60
        return subprocess.run(args, cwd=self.cwd, timeout=timeout, check=check,
                              stdin=subprocess.DEVNULL, capture_output=True)

    def test_repinned_mutations(self):
        # Change both Sys and its plan. Re-pin only the source closure.
        cases = (
            ('Separate', 'if copy == child goto fail', 'if copy == src goto fail',
             'eq page child (ret z)', 'eq page src (ret z)'),
            ('Separate', 'if copy == 0 goto fail', 'if copy == 1 goto fail',
             'eq page z (ret z)', 'eq page (lit 0x1) (ret z)'),
            ('View', '0x10000000000402', '0x10000000000000',
             '0x10000000000402', '0x10000000000000'),
            ('Bounds', 'if page < last goto bad', 'if page < archive goto bad',
             'lt page last bad good', 'lt page archive bad good'),
            ('Rollback', 'if ok != 0 goto success', 'if ok != 1 goto success',
             'eq ok z rollback', 'eq ok (lit 0x1) rollback'),
            ('Inactive', 'if active == physRoot goto bad', 'if active == 0 goto bad',
             'eq (band active (lit 0xffffffffff000)) phys bad',
             'eq (band active (lit 0xffffffffff000)) z bad'),
        )
        for path in SOURCE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        frame = self.cwd / 'frame'
        cmd = FORM, '--proof-frame', 'AddressSpace.form', frame
        self.execute(*cmd)
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        for law, old, new, before, after in cases:
            with self.subTest(law=law, mutation=new):
                profile.write_bytes(original)
                for file, a, b in [('AddressSpace.form', old, new), ('AddressSpaceFlow.form', before, after)]:
                    text = (SOURCE / file).read_text()
                    self.assertEqual(text.count(a), 1)
                    (self.cwd / file).write_text(text.replace(a, b))
                stale = self.execute(*cmd, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                update, count = re.subn(rb'(?m)^module AddressSpace [0-9a-f]{64}$',
                                        b'module AddressSpace ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(update)
                rejected = self.execute(*cmd, check=False)
                self.assertEqual(rejected.returncode, 1)
                expected = f'declaration Fork{law}Checked failed type checking\n'
                self.assertEqual(rejected.stderr, expected.encode())
                self.assertEqual(frame.read_bytes(), good)

    def guest(self, probe, *args):
        result = self.execute(LAUNCHER, '--tcg', '--report', '--memory', '128', '--ticks', '30000',
                              '--file', '/probe', probe, '--', '/probe', *args, check=False)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_fork_private_lifetime(self):
        probe = LAUNCHER.with_name('ForkProbe')
        self.execute(probe)
        self.guest(probe)

    def test_partial_clone_reclaimed(self):
        self.guest(LAUNCHER.with_name('ForkProbe'), 'pressure')


if __name__ == '__main__':
    unittest.main()
