#!/usr/bin/env python3
"""Compare the RV64 replay guest with the test-only Python ISA interpreter."""
from hashlib import sha256
import importlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import textwrap
import unittest

native = importlib.import_module('native-build')
replay = importlib.import_module('native-replay')
oracle = importlib.import_module('bootstrap-rebuild')
BOOT = Path(__file__).resolve().parents[1]/'bootstrap'
COMPILER = BOOT/'native.elf'
MAX = 2**64 - 1
OUT = oracle.OUT


def words(*values):
    return struct.pack(f'<{len(values)}Q', *values)


class NativeReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        cls.pipeline = (BOOT/'pipeline.form').read_bytes()
        cls.stage1 = (BOOT/'stage1.form').read_bytes()
        cls.compiler2, _ = native.compile_bytes(cls.pipeline, COMPILER, 'form')
        cls.serialized, _ = native.compile_bytes(cls.stage1, COMPILER, 'serialized')
        cls.stage2, cls.stage2_steps = oracle.execute(cls.compiler2, cls.stage1, text=True)

    def guest(self, image, source=bytes(8), *, text=False):
        return replay.replay(image, source, COMPILER, self.root, text=text)

    def cli(self, flag, image, source, *, compiler=False, error=None, prior=None):
        with tempfile.TemporaryDirectory(dir=self.root) as work:
            root = Path(work)
            code, data, out = root/'code', root/'input', root/'result'
            code.write_bytes(image)
            data.write_bytes(source)
            cmd = [sys.executable, Path(replay.__file__), flag, code, data, out]
            if compiler:
                cmd.append(COMPILER)
            if prior is not None:
                out.write_bytes(prior)
            proc = subprocess.run(cmd, capture_output=True, text=True)
            if error:
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn(error, proc.stderr)
                if prior is not None:
                    self.assertEqual(out.read_bytes(), prior)
                else:
                    self.assertFalse(out.exists())
                return
            self.assertEqual(proc.returncode, 0, proc.stderr)
            return out.read_bytes(), proc.stdout

    def test_pinned_fixed_points(self):
        for name, data in (('compiler', self.compiler2), ('stage2', self.stage2)):
            self.assertEqual(sha256(data).hexdigest(), (BOOT/f'{name}.sha256').read_text().strip())
        source = oracle.serialize(self.stage1.decode('ascii'))
        self.assertEqual(self.serialized, oracle.encode(source))
        compiler3, log = self.cli('--replay', self.compiler2, self.pipeline)
        expected, steps = oracle.execute(self.compiler2, self.pipeline, text=True)
        self.assertEqual(compiler3, expected)
        self.assertEqual(compiler3, self.compiler2)
        self.assertIn(f', {steps} steps', log)
        stage2, log = self.cli('--replay', compiler3, self.stage1, compiler=True)
        self.assertEqual(stage2, self.stage2)
        self.assertIn(f', {self.stage2_steps} steps', log)
        stage3, log = self.cli('--serialized', stage2, self.serialized, compiler=True)
        expected, steps = oracle.execute(stage2, source)
        self.assertEqual(stage3, expected)
        self.assertEqual(stage3, stage2)
        self.assertIn(f', {steps} steps', log)

    def test_stage1_proof_subject(self):
        # A different compiler could reproduce itself too. Reify the actual
        # RV64-produced prefix words as a Stmt, then compare the entire tree
        # with the subject of stage1_spec by definitional equality.
        work = self.root/'proof'
        work.mkdir()
        for path in (BOOT.parent/'FormLang').glob('*.form'):
            shutil.copyfile(path, work/path.name)
        client = work/'ReplaySubject.form'

        def check(data):
            stream = iter(data)

            def number(immediate=False):
                n = next(stream)
                if immediate and n in (oracle.IN, oracle.OUT):
                    return 'src' if n == oracle.IN else 'dst'
                self.assertLessEqual(n, 20)
                return f'w{n}' if n else 'zeroN'

            def statement():
                tag = next(stream)
                if tag == 1:
                    return f'(sequence {statement()} {statement()})'
                if tag == 2:
                    return f'(ifz {number()} {statement()} {statement()})'
                if tag == 3:
                    return f'(whilenz {number()} {statement()})'
                self.assertEqual(tag, 0)
                op = next(stream)
                name = ('li', 'addI', 'subI', 'ld', 'st')[op]
                args = [number(), number(immediate=op == 0)]
                if op in (1, 2):
                    args.append(number())
                else:
                    self.assertEqual(next(stream), 0)
                return f'(basic ({name} {" ".join(args)}))'

            body = textwrap.indent(textwrap.fill(statement(), width=100), '  ')
            self.assertIsNone(next(stream, None))
            client.write_text(f'''import StageMain
def replayInput : Count -> Count -> Stmt := fun (src : Count) (dst : Count) =>
{body}
theorem rowAgreement : forall (src : Count) (dst : Count) (P : Stmt -> Prop),
  P (stage1 src dst) -> P (replayInput src dst)
  by term fun (src : Count) (dst : Count) (P : Stmt -> Prop) (h : P (stage1 src dst)) => h
''')
            return subprocess.run([BOOT.parent/'form', '--check', client], cwd=BOOT.parent,
                                  env={'PATH': ''}, capture_output=True, text=True, timeout=30)

        data = [v for v, in struct.iter_unpack('<Q', self.serialized)]
        self.assertEqual(data, oracle.serialize(self.stage1.decode('ascii')))
        result = check(data)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('checked rowAgreement by term', result.stdout.splitlines())
        self.assertEqual(data[8:13], [0, 0, 3, 1, 0])  # L 3 1
        data[11] = 2
        result = check(data)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.strip(), 'declaration rowAgreement failed type checking')

    def test_distinct_and_empty_outputs(self):
        for value in (41, 42, MAX):
            source = oracle.serialize(f'L 7 {value}\n')
            result = self.guest(self.stage2, oracle.encode(source))
            self.assertEqual(result, oracle.execute(self.stage2, source))
            self.assertEqual(result[0], words(0, 7, value, 0))
        self.assertEqual(self.cli('--serialized', self.stage2, words(4, 0))[0], b'')
        self.assertEqual(self.guest(self.stage2, words(1, 4, 0, 4, 0))[0], b'')
        empty = words(0, 0, OUT-1, 0, 0, 1, OUT, 0, 4, 0, 1, 0)
        self.assertEqual(self.guest(empty, self.stage1, text=True), (b'', 3))

    def test_cli_rejection_preserves_destination(self):
        self.cli('--replay', self.compiler2, self.stage1 + b' ', error='unrecognized bootstrap fixture')
        for flag, code, data in (('--replay', self.compiler2, self.stage1),
                                 ('--serialized', self.stage2, self.serialized)):
            self.cli(flag, bytes(32), data, error='invalid output cursor')
            self.cli(flag, words(255) + code[8:], data, prior=b'old',
                     error='unsupported opcode 255 at 0')

    def test_input_spans(self):
        limit = words(0, 9, OUT, 0) * 4096
        self.assertEqual(self.guest(limit, bytes(8 * 16384)), (b'', 4096))
        for code in (b'', limit[:-1], limit + bytes(32)):
            with self.assertRaisesRegex(ValueError, 'instruction span'):
                self.guest(code)
        for source in (b'', bytes(7), bytes(8 * 16385)):
            with self.assertRaisesRegex(ValueError, 'input span'):
                self.guest(limit, source)
        # Check guest header bounds independently of the host's framing caps.
        exe = native.kernel('replay', COMPILER, self.root)
        for mode, count, size in ((0, 1, 1), (1, 0, 1), (2, MAX, 1), (1, 1, MAX), (2, 1, 0)):
            status = native.stage(exe, words(mode, count, size), native.FORM, 0)
            self.assertEqual(status, (0, 1, b''))
        unterminated = words(1, 1, 1, 0, 0, 0, 0, 65, 66)
        self.assertEqual(native.stage(exe, unterminated, native.FORM, 0), (0, 1, b''))

    def test_word_and_branch_edges(self):
        # Saturating subtraction skips a bad instruction. Exercise register
        # aliasing at the last scratch address, then emit exactly 4*n words.
        setup = words(0, 9, OUT, 0, 0, 1, MAX-1, 0, 0, 2, 1, 0,
                      1, 1, 1, 2, 2, 3, 2, 1, 6, 3, 0, 2, 5, 0, 0, 0,
                      0, 26, 3407871, 0, 4, 26, 1, 0, 3, 26, 26, 0)
        emit = words(4, 9, 26, 0, 1, 9, 9, 2, 2, 4, 4, 2, 6, 4, 0, 2, 7, 1, 4, 0)
        image = setup + words(0, 4, 4, 0) + emit
        result = self.guest(image)
        self.assertEqual(result, oracle.execute(image, [0]))
        self.assertEqual(result[0], words(MAX) * 4)
        with self.assertRaisesRegex(ValueError, 'memory access'):
            self.guest(setup + words(0, 4, 5, 0) + emit)
        for image, reason in (
            (words(0, 0, MAX, 0, 0, 1, 1, 0, 1, 0, 1, 0), 'addition overflow'),
            (words(7, 0, 0, 0), 'exhausted fuel'),
            (words(7, 1, 1, 0), 'invalid pc'),
            (words(0, 1, 0, 0, 6, 1, 0, MAX), 'invalid pc'),
            (words(7, 0, 2, 0), 'invalid pc'),
            (words(5, 0, 0, 0), 'unsupported opcode'),
        ):
            with self.assertRaisesRegex(ValueError, reason):
                self.guest(image)
        for record in ((0, 27, 1, 0), (0, 1, 1, 1), (1, 0, MAX, 0), (2, 1, 0, 27),
                       (3, 0, 0, 1), (4, MAX, 0, 0), (6, 27, 0, 1), (6, 1, 2, 1),
                       (7, 1, 0, 0), (7, 0, 1, 1)):
            with self.assertRaisesRegex(ValueError, 'instruction operands'):
                self.guest(words(*record))

    def test_address_and_cursor_guards(self):
        for op in (3, 4):
            for addr in (0x1000, 6000, 524285, 524287, 524291, oracle.IN+1,
                         OUT-1, OUT+1, 3407872, MAX):
                with self.assertRaisesRegex(ValueError, 'memory access'):
                    self.guest(words(0, 1, addr, 0, op, 1, 1, 0))
        with self.assertRaisesRegex(ValueError, 'memory access'):
            self.guest(words(0, 1, oracle.IN, 0, 4, 1, 1, 0))
        with self.assertRaisesRegex(ValueError, 'memory access'):
            self.guest(words(0, 1, oracle.TXT, 0, 4, 1, 1, 0), self.stage1, text=True)
        # No unwritten words, partial instruction or cursor in the wrong mode.
        for image in (words(0, 9, OUT+4, 0), words(0, 9, MAX, 0),
                      words(0, 1, OUT, 0, 4, 1, 1, 0, 0, 9, OUT+1, 0)):
            with self.assertRaisesRegex(ValueError, 'invalid output cursor'):
                self.guest(image)
        with self.assertRaisesRegex(ValueError, 'invalid output cursor'):
            self.guest(words(0, 9, OUT, 0), self.stage1, text=True)


if __name__ == '__main__':
    unittest.main()
