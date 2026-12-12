#!/usr/bin/env python3
"""Test the native seed adapter's span/cursor boundary, not QEMU correctness."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FAKE = r'''#!/usr/bin/env python3
import os, shlex, socket, struct, sys
from pathlib import Path
args = sys.argv
uart = args[args.index('-serial')+1].removeprefix('file:')
mon = args[args.index('-monitor')+1].removeprefix('unix:').split(',')[0]
s = socket.socket(socket.AF_UNIX)
s.bind(mon)
s.listen()
Path(uart).write_text('[rv64] instret=1\n')
while True:
    c, _ = s.accept()
    c.sendall(b'(qemu) ')
    data = c.recv(4096).decode()
    if not data:
        c.close()
        continue
    command = shlex.split(data)
    if command[0] == 'quit':
        c.close()
        break
    assert command[0] == 'pmemsave'
    address, size, path = command[1:]
    content = struct.pack('<Q', int(os.environ['CURSOR'])) if int(address, 0) == 0x82fffff8 else bytes(int(size))
    Path(path).write_bytes(content)
    c.sendall(b'(qemu) ')
    c.close()
'''


class NativeAdapterTest(unittest.TestCase):
    def run_case(self, text, end):
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as d:
            d = Path(d)
            fake = d / 'qemu'
            fake.write_text(FAKE)
            fake.chmod(0o755)
            source, out = d / 'input', d / 'out'
            source.write_bytes(text)
            env = {**os.environ, 'QEMU': str(fake), 'CURSOR': str(end)}
            run = subprocess.run(['bash', str(ROOT / 'scripts/compile-image.sh'), str(source), str(out)],
                                 env=env, text=True, capture_output=True, timeout=15)
            return run, out.read_bytes() if out.exists() else None

    def test_valid_empty(self):
        r, b = self.run_case(b'A 0\n', 0x200000)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(b, b'')

    def test_valid_instruction(self):
        r, b = self.run_case(b'F\n', 0x200004)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(len(b), 32)

    def test_cursor_rejections(self):
        for end in (0, 0x1ffffc, 0x200001, 0x200100, 2**64-1):
            with self.subTest(end=end):
                r, b = self.run_case(b'F\n', end)
                self.assertNotEqual(r.returncode, 0)
                self.assertIn('invalid compiler output cursor', r.stderr)
                self.assertIsNone(b)

    def test_invalid_spans(self):
        for text in (b'F\0', b' ' * 0x80000):
            with self.subTest(size=len(text)):
                r, b = self.run_case(text, 0x200004)
                self.assertNotEqual(r.returncode, 0)
                self.assertIn('invalid compiler text span', r.stderr)
                self.assertNotIn('unbound variable', r.stderr)
                self.assertIsNone(b)


if __name__ == '__main__':
    unittest.main()
