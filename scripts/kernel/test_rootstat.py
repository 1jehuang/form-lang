"""Repinned fixed image owner faults must fail the independent laws."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class RootStat(unittest.TestCase):
    def test_repinned(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, root / src.name)
        profile = root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Stat.form', frame], cwd=root,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for decl, before, after, flow, old, new in (
            ('StatRecordsChecked', 'store32 dst kind 28', 'store32 dst 1000 28',
             'DentsFlow', 'w (lit 0x1c) owner', 'w (lit 0x1c) (lit 0x3e8)'),
            ('StatRecordsChecked', 'store32 dst kind 32', 'store32 dst 0 32',
             'DentsFlow', 'w (lit 0x20) owner', 'w (lit 0x20) z'),
            ('StatRecordsChecked', 'store32 dst kind 20', 'store32 dst 0 20',
             'DentsFlow', 'w (lit 0x14) owner', 'w (lit 0x14) z'),
            ('StatRecordsChecked', 'store32 dst kind 24', 'store32 dst 1000 24',
             'DentsFlow', 'w (lit 0x18) owner', 'w (lit 0x18) (lit 0x3e8)'),
            ('MetaOwnershipChecked', 'tmp = dst & 0xffffffff', 'tmp = accessMode & 0xffffffff',
             'StatFlow', 'accept dst (accept access', 'accept access (accept access'),
            ('MetaOwnershipChecked', 'forbidden:\nerr = 0 -% 1', 'forbidden:\nerr = 0 -% 0',
             'StatFlow', 'let fail := ret (wrap z (lit StatWordOne));', 'let fail := ret (wrap z z);'),
        ):
            with self.subTest(change=before):
                profile.write_bytes(pinned)
                for module in ('Stat', 'DentsFlow', 'StatFlow'):
                    src = HERE / (module + '.form')
                    text = src.read_text()
                    if module == 'Stat' or module == flow:
                        a, b = (before, after) if module == 'Stat' else (old, new)
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (root / src.name).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
