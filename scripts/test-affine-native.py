"""Exercise the affine source and equality guests directly under RV64 QEMU."""
from contextlib import contextmanager
import importlib.util
import os
from pathlib import Path
import struct
import tempfile
import unittest

import form_registers
from rv64_guest import halted

ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT/'bootstrap/native.elf'
spec = importlib.util.spec_from_file_location('native_build', ROOT/'scripts/native-build.py')
native = importlib.util.module_from_spec(spec)
spec.loader.exec_module(native)


def words(*values):
    return struct.pack(f'<{len(values)}Q', *values)


ADD = words(1, 2, 0, 1)
SUM = b'theorem sum : out2 = in0 + in1 by affine'
MAX = 2**64 - 1


def address(word):
    return 0x82000000 + 8*word


def compile_guest(root, name):
    # Strip comments only. Do not route the guest through the proof adapter.
    source = (ROOT/f'bootstrap/{name}.form').read_bytes()
    lines = (line.partition(b'#')[0].strip() for line in source.splitlines())
    lines = [line for line in lines if line]
    source = form_registers.lower(lines) if name == 'affine_source' else b'\n'.join(lines)
    binary, _ = native.compile_bytes(source, COMPILER, 'elf')
    path = root/f'{name}.elf'
    path.write_bytes(binary)
    return path


@contextmanager
def guest(executable, start, data):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        tmp = Path(work).resolve()
        snapshot = tmp/'input'
        snapshot.write_bytes(data)
        base = address(start)
        loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
        with halted(executable, tmp, loaders, expected_input=(base, data)) as dump:
            yield dump


class AffineNative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        cls.parser = compile_guest(root, 'affine_source')
        cls.checker = compile_guest(root, 'affine')

    def frame(self, image, line, expected=b'', *, error=0):
        # Poison both status words to catch missing stores, including on failure.
        data = words(MAX, MAX, len(image)//8) + image + words(*line, 0)
        with guest(self.parser, 524286, data) as dump:
            status = dump(address(524286), 16, 'status')
            self.assertEqual(struct.unpack('<2Q', status), (error, len(expected)//8))
            if not error:
                frame = dump(address(2097152), len(expected), 'frame')
                self.assertEqual(frame, expected)
                return frame

    def verdict(self, frame, expected):
        with guest(self.checker, 524287, words(MAX) + frame) as dump:
            self.assertEqual(dump(address(524287), 8, 'verdict'), words(expected))

    def test_compiled_image_and_equality(self):
        image, _ = native.compile_bytes(b'P 2 0 1', COMPILER, 'form')
        self.assertEqual(image, ADD)
        frame = self.frame(image, SUM, words(1, 2, 2) + ADD + words(1, 0, 1, 1))
        self.verdict(frame, 1)
        # A well-formed false claim is framed, then rejected by affine.form.
        frame = self.frame(image, SUM.replace(b'in1', b'in2'),
                           words(1, 2, 2) + ADD + words(1, 0, 1, 2))
        self.verdict(frame, 0)

    def test_words_and_registers(self):
        image = words(0, 0, MAX, 0, 1, 26, 0, 26)
        line = b'theorem\t9_X:out26=in26+18446744073709551615 + 00000000000000000000\tby\taffine'
        frame = self.frame(image, line, words(2, 3, 26) + image + words(1, 26, 0, MAX, 0, 0))
        self.verdict(frame, 1)
        self.frame(ADD, b'theorem _ : out02 = in00+in01 by affine',
                   words(1, 2, 2) + ADD + words(1, 0, 1, 1))

    def test_maximum_input(self):
        prefix, suffix = b'theorem t:out0=', b' by affine'
        terms = (131072 - len(prefix) - len(suffix) + 1)//2
        line = prefix + b'1+'*(terms-1) + b'1' + suffix
        self.assertEqual(len(line), 131072)
        image = words(0, 0, terms, 0)*131072
        self.frame(image, line, words(131072, terms, 0) + image + words(0, 1)*terms)

    def test_syntax(self):
        for line in (
            b'', b' ' + SUM, SUM + b' ', SUM + b' extra', SUM[:-1],
            SUM.replace(b'theorem ', b'theorem'), SUM.replace(b'theorem', b'the0rem'),
            SUM.replace(b'sum', b''), SUM.replace(b'sum', b'a-b'), SUM.replace(b'sum', b'\xff'),
            SUM.replace(b':', b''), SUM.replace(b'=', b'!'), SUM.replace(b'out2', b'out'),
            SUM.replace(b'out2', b'out 2'), SUM.replace(b'out2', b'out000x'),
            SUM.replace(b'in0 + in1 ', b''),
            SUM.replace(b' by', b'by'), SUM.replace(b'by ', b'by'), SUM.replace(b'by', b'of'),
            SUM.replace(b'affine', b'affinE'),
        ):
            with self.subTest(line=line):
                self.frame(ADD, line, error=1)

    def test_invalid_registers_and_terms(self):
        for reg in (b'27', b'99', b'000', b'026'):
            for old, new in ((b'out2', b'out' + reg), (b'in1', b'in' + reg)):
                with self.subTest(register=new):
                    self.frame(ADD, SUM.replace(old, new), error=2)
        for term in (b'18446744073709551616', b'99999999999999999999', b'0'*21, b'0x10',
                     b'-1', b'in', b'in 0', b'in0x', b'in000x', b'out2', b'1 2', b'1*2',
                     b'+1', b'1+', b''):
            with self.subTest(term=term):
                self.frame(ADD, SUM.replace(b'in1', term), error=3)

    def test_invalid_image(self):
        for bad in ((2, 2, 0, 1), (MAX, 0, 0, 0), (0, 27, 0, 0), (0, 1, 9, 1),
                    (1, 27, 1, 1), (1, 1, 27, 1), (1, 1, 1, 27), (1, 1, MAX, 1)):
            with self.subTest(instruction=bad):
                self.frame(ADD + words(*bad), SUM, error=4)
        for count in (0, 1, 2, 3, 5, 6, 7):
            with self.subTest(words=count):
                self.frame(bytes(8*count), SUM, error=5)


if __name__ == '__main__':
    unittest.main()
