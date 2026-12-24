"""Require the standalone host frame and reject matched source/plan changes."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class ImageSource(unittest.TestCase):
    def test_native_envelopes(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            pin = hashlib.sha256((HERE / 'HostProfile.form').read_bytes()).hexdigest()
            subprocess.run([FORM, '--assembly', '--architecture', '2:' + pin,
                            HERE / 'ImageSource.form', 'source.s'], cwd=root, check=True,
                           stdout=subprocess.DEVNULL, timeout=30)
            # Fresh state per sequence. None for resolve means the final option must fail.
            for options, resolved, files, tag in (
                    ('', 0, 1, b'FORMABI1'), ('f', 0, 2, b'FORMABI1'),
                    ('i', 1, 1, b'FORMABI2'), ('ri', 1, 1, b'FORMABIR'),
                    ('ir', 1, 1, b'FORMABIR'), ('ri', 1, 2, None),
                    ('r', 2, 1, None), ('fr', 2, 1, None), ('rf', 2, 1, None),
                    ('rir', None, 1, None), ('rii', None, 1, None),
                    ('rif', None, 1, None), ('fri', None, 1, None)):
                with self.subTest(options=options, files=files):
                    lines = ['.data', 'path: .asciz "/image"', 'table: .zero 16',
                             'header: .quad 42', '.text', '.globl _start', '_start:']
                    for index, option in enumerate(options):
                        if option == 'r':
                            lines.append('call inputRoot')
                        else:
                            lines.append('mov $path,%rdi' if option == 'i' else 'xor %edi,%edi')
                            lines.append('call inputSelect')
                        success = resolved is not None or index + 1 < len(options)
                        lines.extend([f'cmp ${int(success)},%rax', 'jne fail'])
                    if resolved is not None:
                        value = int.from_bytes(tag, 'little') if tag else 42
                        lines.extend(['mov $path,%rdi', 'xor %esi,%esi', 'mov $table,%rdx',
                                      'call inputResolve', f'cmp ${resolved},%rax', 'jne fail',
                                      'mov $header,%rdi', f'mov ${files},%rsi', 'call inputTag',
                                      f'cmp ${int(bool(tag))},%rax', 'jne fail',
                                      f'movabs ${value},%rax', 'cmp header(%rip),%rax', 'jne fail'])
                    lines.extend(['xor %edi,%edi', 'jmp done', 'fail: mov $1,%edi',
                                  'done: mov $60,%eax', 'syscall'])
                    (root / 'probe.s').write_text('\n'.join(lines) + '\n')
                    for cmd in (['as', '--64', '-o', 'probe.o', 'source.s', 'probe.s'],
                                ['ld', '-z', 'noexecstack', '-o', 'probe', 'probe.o'], ['./probe']):
                        subprocess.run(cmd, cwd=root, check=True, timeout=5)

    def test_host_frame(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Words', 'ImageSource', 'ImageSourceFlow', 'ImageSourceLaw', 'HostProfile'):
                shutil.copy(HERE / (name + '.form'), root)
            profile = root / 'HostProfile.form'
            pins = profile.read_text()
            frame = root / 'frame'

            def admit():
                pin = hashlib.sha256(profile.read_bytes()).hexdigest()
                return subprocess.run([FORM, '--proof-frame', '--architecture', '2:' + pin,
                                       'ImageSource.form', 'frame'], cwd=root, capture_output=True,
                                      text=True, timeout=30)

            good = admit()
            self.assertEqual(good.returncode, 0, good.stderr)
            original = frame.read_bytes()
            self.assertTrue(original)
            for proc, code, plan in (
                    ('Root', ('if owner != 0', 'if owner != 1'), ('eq owner z', 'eq owner (lit 0x1)')),
                    ('Root', ('store64 state 1 16', 'store64 state 0 16'),
                     ('write64 state (lit 0x10) (lit 0x1)', 'write64 state (lit 0x10) z')),
                    ('Resolve', ('if owner != 0', 'if owner != 1'), ('eq owner z', 'eq owner (lit 0x1)')),
                    ('Tag', ('if owner == 0', 'if owner == 1'),
                     ('eq owner z (write64 base z (lit 0x324', 'eq owner (lit 0x1) (write64 base z (lit 0x324')),
                    ('Tag', ('if owner != 1', 'if owner != 2'), ('eq owner (lit 0x1)', 'eq owner (lit 0x2)')),
                    ('Tag', ('0x524942414d524f46', '0x324942414d524f46'),
                     ('0x524942414d524f46', '0x324942414d524f46')),
                    ('Tag', ('if owner != 0', 'if owner != 1'), ('eq owner z', 'eq owner (lit 0x1)')),
                    ('Select', ('if marker != 0', 'if path != 0'), ('eq marker z', 'eq path z')),
                    ('Resolve', ('if count != 0', 'if marker != 0'), ('eq n z', 'eq marker z')),
                    ('Resolve', ('store64 table path 8', 'store64 table exe 8'),
                     ('(lit 0x8) path', '(lit 0x8) guest')),
                    ('Tag', ('if files != 1', 'if files != 2'),
                     ('eq files (lit 0x1)', 'eq files (lit 0x2)'))):
                with self.subTest(change=code):
                    for name, edit in [('ImageSource', code), ('ImageSourceFlow', plan)]:
                        path = root / (name + '.form')
                        before, after = (HERE / path.name).read_text().split('input' + proc, 1)
                        self.assertIn(edit[0], after)
                        path.write_text(before + 'input' + proc + after.replace(*edit, 1))
                    profile.write_text(pins)
                    stale = admit()
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                                          stale.stderr.strip())
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_text(re.sub(r'(?m)^module ImageSource [0-9a-f]{64}$',
                                              'module ImageSource ' + digest[1], pins))
                    rejected = admit()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertIn(f'declaration image{proc}Checked failed type checking', rejected.stderr)
                    self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
