"""Checked assembly fixture and coordinated source/plan repins."""
import ctypes as ct
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import unittest

SRC = Path(__file__).resolve().parent
FORM = Path(os.environ.get('FORM', SRC.parents[1] / 'form')).resolve()


class NewcExtent(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        for name in ('Architecture', 'Words', 'Logic', 'NewcExtent', 'NewcExtentFlow', 'NewcExtentLaw'):
            shutil.copy(SRC / (name + '.form'), self.cwd)

    def form(self, mode='--proof-frame', target='frame', status=0):
        run = subprocess.run([FORM, mode, 'NewcExtent.form', target], cwd=self.cwd,
                             capture_output=True, timeout=30)
        self.assertEqual(run.returncode, status, run.stderr)
        return run.stderr

    def repin(self, law, source, plan):
        self.form()
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        self.assertTrue(good)
        for name, (old, new) in [('NewcExtent', source), ('NewcExtentFlow', plan)]:
            path = self.cwd / (name + '.form')
            raw = path.read_text()
            self.assertEqual(raw.count(old), 1)
            path.write_text(raw.replace(old, new))
        stale = self.form(status=1)
        digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale)
        self.assertIsNotNone(digest, stale)
        profile = self.cwd / 'Architecture.form'
        updated, n = re.subn(rb'(?m)^module NewcExtent [0-9a-f]{64}$',
                             b'module NewcExtent ' + digest[1], profile.read_bytes())
        self.assertEqual(n, 1)
        profile.write_bytes(updated)
        self.assertEqual(self.form(status=1), f'declaration {law} failed type checking\n'.encode())
        self.assertEqual(frame.read_bytes(), good)

    def test_short(self):
        self.repin('rdReadGuardChecked', ('left < 110', 'left < 109'),
                   ('lt left (lit 0x6e)', 'lt left (lit 0x6d)'))

    def test_size_offset(self):
        self.repin('rdSizeGuardChecked', ('rdOff == 54', 'rdOff == 46'),
                   ('eq off (lit 0x36)', 'eq off (lit 0x2e)'))

    def test_extent(self):
        self.repin('rdExtentGuardChecked', ('left < rdTotal', 'left > rdTotal'),
                   ('lt left total', 'lt total left'))

    @unittest.skipUnless(platform.system() == 'Linux' and platform.machine() == 'x86_64'
                         and shutil.which('cc'), 'requires Linux x86-64 host assembler')
    def test_headers(self):
        self.form('--assembly', 'probe.s')
        subprocess.run(['cc', '-shared', '-nostdlib', '-Wl,-Bsymbolic,-z,noexecstack',
                        'probe.s', '-o', 'probe.so'], cwd=self.cwd, check=True)
        decode = ct.CDLL(str(self.cwd / 'probe.so')).rdHeader
        word = ct.c_uint64
        decode.argtypes = [ct.c_char_p, word, ct.POINTER(word)]
        decode.restype = word
        info = (word * 5)()

        def header(name=2, size=3, check=0):
            fields = [0xffffffff, 0x81ed, 0, 0, 10, 0, size, 0, 0, 0, 0, name, check]
            return b'070701' + ''.join(f'{x:08X}' for x in fields).encode()

        def run(raw, left=116):
            info[:] = range(10001, 10006)
            before = bytes(info)
            result = decode(raw.ljust(left, b'\0'), left, info)
            if not result:
                self.assertEqual(bytes(info), before)
            return result

        for name in (1, 2, 3, 4, 4096):
            for size in range(5):
                data = (110 + name + 3) & ~3
                total = data + ((size + 3) & ~3)
                for raw in (header(name, size), header(name, size).lower()):
                    self.assertEqual(run(raw, total), total)
                    self.assertEqual(list(info), [0x81ed, name, size, data, 10])
                    self.assertEqual(run(raw, total - 1), 0)
        self.assertEqual(decode(None, 0, info), 0)
        self.assertEqual(run(header(), 109), 0)
        for raw in (header(0), header(4097), header(size=0xffffffff), header(check=1),
                    b'070702' + header()[6:]):
            self.assertEqual(run(raw, 8192), 0)
        raw = header()
        for i in range(110):
            for bad in range(256):
                if i >= 6 and bad in b'0123456789ABCDEFabcdef':
                    continue
                if i < 6 and bad == raw[i]:
                    continue
                self.assertEqual(run(raw[:i] + bytes([bad]) + raw[i+1:]), 0, (i, bad))


if __name__ == '__main__':
    unittest.main()
