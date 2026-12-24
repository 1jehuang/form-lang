"""Repin both procedure and CPS. The credential law must still reject."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class RootPeers(unittest.TestCase):
    def test_repinned(self):
        cases = (
            ('SockOpts', 'SocketCredBounds', 'store8 buf value 4', 'store8 buf 232 4',
             'byte four id', 'byte four (lit 0xe8)'),
            ('SockOpts', 'SocketCredBounds', 'store8 buf ok 9', 'store8 buf value 9',
             'byte (lit 0x9) (shr id (lit 0x8))', 'byte (lit 0x9) id'),
            ('PostMsg', 'PostMsgControlChecked', 'store32 buf t 24', 'store32 buf 1000 24',
             'uid (write32 buf (lit 0x18) uid\n          (lt room',
             'uid (write32 buf (lit 0x18) (lit 0x3e8)\n          (lt room'),
            ('PostMsg', 'PairPrefixChecked', 'store32 buf uid 20', 'store32 buf 1000 20',
             'id (write32 buf (lit 0x14) uid', 'id (write32 buf (lit 0x14) (lit 0x3e8)'),
        )
        for module, law, old, new, before, after in cases:
            with self.subTest(module=module, source=old):
                self.reject(module, law, old, new, before, after)

    def reject(self, module, law, old, new, before, after):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            deps = ('SocketCredLaw', 'Frame') if module == 'SockOpts' else ('PostMsgLaw',)
            for name in ('Architecture', 'Words', module, module + 'Flow', *deps):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', module + '.form', frame], cwd=root,
                                      capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for name, source, change in ((module, old, new), (module + 'Flow', before, after)):
                path = root / (name + '.form')
                text = path.read_text()
                self.assertEqual(text.count(source), 1)
                path.write_text(text.replace(source, change))
            stale = check()
            self.assertEqual(stale.returncode, 1)
            digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                  stale.stderr.decode())
            self.assertIsNotNone(digest, stale.stderr)
            updated, count = re.subn(rf'(?m)^module {module} [0-9a-f]{{64}}$',
                                     f'module {module} {digest[1]}', profile.read_text())
            self.assertEqual(count, 1)
            profile.write_text(updated)
            rejected = check()
            self.assertEqual(rejected.returncode, 1)
            self.assertEqual(rejected.stderr.decode(), f'declaration {law} failed type checking\n')
            self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
