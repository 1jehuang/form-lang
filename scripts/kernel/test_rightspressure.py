"""Matching source and flow mutations must still fail the rights law after repinning."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class RightsPressure(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_repinned(self):
        root = self.scratch()
        for name in ('Architecture', 'Words', 'Frame', 'MultiMsg', 'MultiMsgFlow',
                     'MultiMsgLaw', 'MessageFlow', 'MessageLaw'):
            shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
        profile = root / 'Architecture.form'
        pinned = profile.read_text()
        frame = root / 'proof'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'MultiMsg.form', frame],
                                  cwd=root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        original = frame.read_bytes()
        self.assertTrue(original)
        for law, old, new, before, after in (
            ('MessageAdmission', 'busy:\nerr = 0 -% 11', 'busy:\nerr = 0 -% 105',
             'def MsgW11 : W64 := 0xb', 'def MsgW11 : W64 := 0x69'),
            ('MessageAdmission', 'if count == 0 goto none', 'if count == 0 goto busy',
             'eq count (lit MsgW0)\n      (ret (lit MsgW0))',
             'eq count (lit MsgW0)\n      (ret (wrap (lit MsgW0) (lit MsgW11)))'),
            ('MessagePressure', 'if count > 253 goto failed', 'if count > 254 goto failed',
             'lt (lit MsgW253) count6', 'lt (lit 0xfe) count6'),
            ('MessagePressure', 'if count != 0xfffffffffffffff5', 'if count != 0xffffffffffffff97',
             'MsgAgain : W64 := 0xfffffffffffffff5', 'MsgAgain : W64 := 0xffffffffffffff97'),
            ('MessagePressure', 'rc = rc & 2', 'rc = rc & 1',
             'band tx (lit MsgW2)', 'band tx (lit MsgW1)'),
            ('MessagePressure', 'last = last & 1', 'last = last & 2',
             'band rx (lit MsgW1)', 'band rx (lit MsgW2)'),
            ('MessagePressure', 'broken:\nrc = 0 -% 32', 'broken:\nrc = 0 -% 11',
             'wrap (lit MsgW0) (lit MsgW32)', 'wrap (lit MsgW0) (lit MsgW11)'),
            ('MessagePressure', 'rc = opts & 64', 'rc = opts & 32',
             'MsgW64 : W64 := 0x40', 'MsgW64 : W64 := 0x20'),
            ('MessagePressure', 'rc = load64 desc 16', 'rc = load64 desc 8',
             'read64 desc (lit MsgW16) (fun (flags', 'read64 desc (lit MsgW8) (fun (flags'),
            ('MessagePressure', 'rc = rc & 0x800', 'rc = rc & 0x400',
             'band flags (lit MsgW2048)', 'band flags (lit 0x400)'),
            ('MessagePressure', 'return 0xfffffffffffff000', 'return 0xfffffffffffffff5',
             'MsgRetry : W64 := 0xfffffffffffff000', 'MsgRetry : W64 := 0xfffffffffffffff5'),
            ('MessagePressure', 'refuse:\nreturn count', 'refuse:\nreturn 0',
             'let refuse := ret count6;', 'let refuse := ret (lit MsgW0);'),
        ):
            with self.subTest(law=law, mutation=new):
                for filename, a, b in [('MultiMsg.form', old, new), ('MessageFlow.form', before, after)]:
                    source = (HERE / filename).read_text()
                    self.assertEqual(source.count(a), 1)
                    (root / filename).write_text(source.replace(a, b))
                profile.write_text(pinned)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr.decode())
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(r'(?m)^module MultiMsg [0-9a-f]{64}$',
                                         'module MultiMsg ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr.decode(), f'declaration {law} failed type checking\n')
                self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
