"""Refuse stale user-copy inputs and check real v2 obligations independently of pins."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from emit import CONTROL_PIN, HERE, ROOT, USER, USER_PIN


class UserCopy(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(work.cleanup)
        path = Path(work.name).resolve()
        self.leaf = path / (USER + '.form')
        self.abi = path / 'UserCopyAbi.form'
        self.model = path / 'UserCopyModel.form'
        self.out = path / 'leaf.s'
        for f in (self.leaf, self.abi, self.model):
            f.write_bytes((HERE / f.name).read_bytes())
        result = self.compile(USER_PIN)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([row for row in result.stdout.splitlines() if row.startswith('checked ArchLaw_')],
                         [f'checked ArchLaw_{key} by term' for key in
                          ('stride', 'faultField', 'landingField', 'writeField', 'entrySize')])
        self.good = self.out.read_bytes()
        self.assertIn(b'movabs $8, %r8', self.good)

    def compile(self, pin):
        return subprocess.run([ROOT / 'form', '--assembly', '--architecture', pin, self.leaf, self.out],
                              cwd=ROOT, text=True, capture_output=True, timeout=30)

    def refuse(self, pin, message):
        result = self.compile(pin)
        self.assertEqual(result.returncode, 1, result)
        self.assertTrue(result.stderr.startswith(message), result)
        self.assertEqual(self.good, self.out.read_bytes())

    def test_pins(self):
        bad = 'invalid architecture profile or pin'
        self.refuse(CONTROL_PIN, bad)
        closure = 'architecture source closure differs'
        for path, old, new, why in [
            (self.leaf, b'.long userDone', b'.long userReturn', closure),
            (self.abi, b'value : 8', b'value : 4', closure),
            (self.model, b'Quad_size 8', b'Quad_size 4', bad),
        ]:
            with self.subTest(path=path.name):
                original = path.read_bytes()
                self.assertEqual(original.count(old), 1)
                path.write_bytes(original.replace(old, new))
                self.refuse(USER_PIN, why)
                path.write_bytes(original)

    def test_wrong_abi(self):
        # Re-pin the private test copies only. A missing or stale hash is
        # not evidence that the raw entry and typed ABI were checked.
        profile = self.model.read_bytes()
        digest = profile.splitlines()[1].split()[2]
        for path, old, new, why in [
            (self.leaf, b'fk_3_', b'fk_2_', 'undeclared or mismatched architecture call or procedure'),
            (self.abi, b'value : 8', b'value : 4', 'declaration stride failed type checking'),
            (self.abi, b'fixup : 4', b'fixup : 8', 'declaration landingField failed type checking'),
            (self.model, b'Quad_size 8', b'Quad_size 4', 'declaration ArchLaw_stride failed type checking'),
        ]:
            with self.subTest(field=old):
                original = path.read_bytes()
                self.assertEqual(original.count(old), 1)
                path.write_bytes(original.replace(old, new))
                data = b'\0'.join([USER.encode(), self.leaf.read_bytes(), b'UserCopyAbi', self.abi.read_bytes(), b''])
                model = self.model.read_bytes().replace(digest, sha256(data).hexdigest().encode())
                self.model.write_bytes(model)
                self.refuse(f'2:{sha256(model).hexdigest()} {USER}', why)
                self.model.write_bytes(profile)
                path.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
