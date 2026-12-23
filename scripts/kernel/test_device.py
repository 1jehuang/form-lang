"""Mailbox proof regressions. No guest execution or image build."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class DeviceProof(unittest.TestCase):
    def test_repinned_mailboxes(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Device', 'DeviceFlow', 'DeviceLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Device.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for segment, before, after in (
                ('devIO', 'n > 16384', 'n > 16385'),
                ('devIO', 'buf == 0', 'buf == 1'),
                ('devIO_header', 'store64 p n 32', 'store64 p n 24'),
                ('devIO_header', 'kCopy data buf n', 'kCopy buf data n'),
                ('devIO_send', '0x80000000', '0xc0000000'),
                ('devIO_send', 'rc > n', 'rc > buf'),
                ('devIO_send', 'kCopy buf data rc', 'kCopy buf data n'),
                ('twinDoor', 'store64 p 0 32', 'store64 p 0 24'),
                ('twinDoor', '0xc0000000', '0x80000000'),
                ('twinDoor', 'addr twinPage', 'addr deviceRecord'),
                ('both', 'kCopy buf data rc', 'kCopy buf data n'),
            ):
                with self.subTest(segment=segment, mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Device.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'Device.form').write_text(source.replace(before, after))
                    plan = (HERE / 'DeviceFlow.form').read_text()
                    declaration = 'ArchFlow_' + segment
                    if segment == 'both':
                        plan = plan.replace('copy buf data rc', 'copy buf data n')
                        declaration = 'DeviceVisible'
                    (root / 'DeviceFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Device [0-9a-f]{64}$',
                                             b'module Device ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    if before == 'addr twinPage':
                        expected = b'undeclared or mismatched architecture call or procedure\n'
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
