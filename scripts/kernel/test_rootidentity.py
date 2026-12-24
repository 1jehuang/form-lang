"""Matching code and plan edits must still fail the VM owner laws."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class RootIdentity(unittest.TestCase):
    def paired(self, module, cases):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            cwd = Path(tmp)
            for source in HERE.glob('*.form'):
                shutil.copyfile(source, cwd / source.name)
            profile = cwd / 'Architecture.form'
            pinned = profile.read_text()
            frame = cwd / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                      cwd=cwd, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, code, bad, plan, changed in cases:
                with self.subTest(law=law, mutation=bad):
                    profile.write_text(pinned)
                    for suffix, before, after in (('', code, bad), ('Flow', plan, changed)):
                        path = cwd / (module + suffix + '.form')
                        source = (HERE / path.name).read_text()
                        self.assertEqual(source.count(before), 1, before)
                        path.write_text(source.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rf'(?m)^module {module} [0-9a-f]{{64}}$',
                                             f'module {module} ' + digest[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)

    def test_paired_owner(self):
        # Matching edits must still preserve the independent branch decision.
        self.paired('Identity', (
            ('CredentialChecked', 'return 10001', 'return 0',
             '(ret (lit 0x2711)) (owner ret)', '(ret (lit 0x0)) (owner ret)'),
            ('CredentialChecked', 'if mode == 1 goto worker', 'if mode == 0 goto worker',
             'eq mode (lit 0x1) (ret', 'eq mode (lit 0x0) (ret'),
        ))

    def test_identity(self):
        self.paired('Identity', (
            ('identityNoGrant', 'err = call imageUid\nif real', 'err = call imageUid\nerr = 0\nif real',
             'eq x own next (eq x (lit', 'eq x z next (eq x (lit'),
            ('ResIds', 'ids:\np = call imageUid', 'ids:\np = call imageUid\np = 1000',
             'write32 ptr z credential rest', 'write32 ptr z (lit 0x3e8) rest'),
            ('ResIds', 'store32 c p', 'store32 b p',
             'put c (ret z)', 'put b (ret z)'),
            ('PrevId', 'previous:\nerr = call imageUid\nreturn err',
             'previous:\nerr = call imageUid\nreturn 1000',
             'imageUid ret', 'imageUid (fun (ignored : V) => ret (lit 0x3e8))'),
            ('GetNice', 'if b != p goto missing', 'if b != 1000 goto missing',
             'eq who owner nice missing', 'eq who (lit 0x3e8) nice missing'),
        ))

    def test_platform(self):
        self.paired('Platform', (
            ('SetNice', 'if value != ok goto missing', 'if value != 1000 goto missing',
             'eq value owner\n', 'eq value (lit 0x3e8)\n'),
        ))

    def test_status(self):
        self.paired('ProcIdentity', (
            ('PiSources', 'addr piUid\nok = call piLine out label v 1',
             'addr piUid\nok = call piLine out label 1000 1',
             'field piUid owner', 'field piUid (lit 0x3e8)'),
        ))


if __name__ == '__main__':
    unittest.main()
