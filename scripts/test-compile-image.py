#!/usr/bin/env python3
"""Test the native seed adapter's span/cursor boundary, not QEMU correctness."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FAKE = r'''#!/usr/bin/env python3
import json, os, socket, struct, sys
from pathlib import Path
args = sys.argv
uart = args[args.index('-serial')+1].removeprefix('file:')
mon = args[args.index('-qmp')+1].removeprefix('unix:').split(',')[0]
s = socket.socket(socket.AF_UNIX)
s.bind(mon)
s.listen()
assert '-S' in args, 'guest must not run before QMP negotiation'
started = negotiated = checked = False
c, _ = s.accept()
c.sendall(b'{"QMP":{}}\n')
for line in c.makefile('rb'):
    request = json.loads(line)
    reply = {}
    if request['execute'] == 'query-status':
        reply = {'status': os.environ['STATE'], 'running': False}
    if request['execute'] == 'cont':
        assert negotiated and checked and not started
        started = True
        Path(uart).write_text(os.environ['REPORT'])
    if request['execute'] == 'qmp_capabilities':
        negotiated = True
    if request['execute'] == 'pmemsave':
        args = request['arguments']
        if not started:
            assert negotiated and args['val'] == 0x82400000
            source = Path(os.environ['SOURCE']).read_bytes()
            content = bytearray().join(struct.pack('<Q', c) for c in source + b'\0')
            assert len(content) == args['size']
            flip = int(os.environ['FLIP'])
            if flip >= 0:
                content[flip] ^= 1
            checked = True
        else:
            content = (struct.pack('<Q', int(os.environ['CURSOR']))
                       if args['val'] == 0x82fffff8 else bytes(args['size']))
        Path(args['filename']).write_bytes(content)
    c.sendall(json.dumps({'return': reply, 'id': request['id']}).encode()+b'\n')
'''


class NativeAdapterTest(unittest.TestCase):
    def run_case(self, text, end, state='shutdown', report='\n[rv64] instret=1\n', flip=-1,
                 *, raw=False):
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as d:
            d = Path(d)
            fake = d / 'qemu'
            fake.write_text(FAKE)
            fake.chmod(0o755)
            source, out = d / 'input', d / 'out'
            source.write_bytes(text)
            env = {**os.environ, 'QEMU': str(fake), 'CURSOR': str(end),
                   'STATE': state, 'REPORT': report, 'SOURCE': str(source), 'FLIP': str(flip)}
            options = ['--unverified'] if raw else []
            run = subprocess.run(['bash', str(ROOT / 'scripts/compile-image.sh'), *options,
                                  str(source), str(out), str(ROOT/'bootstrap/native.elf')],
                                 env=env, text=True, capture_output=True, timeout=15)
            return run, out.read_bytes() if out.exists() else None

    def test_input_readback(self):
        for flip in (0, 7, 8, 16, 23):
            with self.subTest(flip=flip):
                r, b = self.run_case(b'F\n', 0x200004, flip=flip)
                self.assertNotEqual(r.returncode, 0)
                self.assertIn('RV64 input readback mismatch', r.stderr)
                self.assertIsNone(b)

    def test_incomplete_shutdown(self):
        valid = '\n[rv64] instret=1\n'
        for state, report in [('paused', valid), ('shutdown', 'FAULT' + valid),
                              ('shutdown', valid[:-1]), ('shutdown', valid + 'junk'),
                              ('shutdown', f'\n[rv64] instret={2**64}\n')]:
            with self.subTest(state=state, report=report):
                r, b = self.run_case(b'F\n', 0x200004, state, report)
                self.assertNotEqual(r.returncode, 0)
                self.assertIsNone(b)

    def test_explicit_seed_still_requires_link(self):
        r, b = self.run_case(b'F\n', 0x200004)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn('executable requires a linked proof', r.stderr)
        self.assertIsNone(b)

    def test_valid_empty(self):
        r, b = self.run_case(b'A 0\n', 0x200000, raw=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(b, b'')

    def test_valid_instruction(self):
        r, b = self.run_case(b'F\n', 0x200004, raw=True)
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
