#!/usr/bin/env python3
"""Source-selected Form ISA contracts must use the same gate as explicit builds."""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest
from zipfile import ZipFile

from form_objects import with_image_claim


ROOT = Path(__file__).resolve().parents[1]
ADD = 'form-isa/add-u64/v1'
DOUBLE = 'form-isa/double-u64/v1'
HEADER = f'implements "{ADD}"\n'
SUM = 'registers x y sum\nsum = x + y\n'
PROOF = 'theorem localSum : out2 = in0 + in1 by affine\n'
SELECTORS = ('--spec', ADD, '--certificate', 'ReleaseAdd.addLiteral')


class SourceContract(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='source contract ', dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.src = self.work / 'Sample.form'
        self.out = self.work / 'artifact'

    def invoke(self, *args, root=ROOT, reject=False):
        run = subprocess.run([root / 'form', *args], cwd=root, env={'PATH': ''},
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, 1 if reject else 0, (args, run.stdout[-400:], run.stderr[-400:]))
        return run.stdout

    def deny(self, *args, root=ROOT):
        if not self.out.exists():
            self.out.write_bytes(b'previous artifact')
        prior, data = self.out.stat(), self.out.read_bytes()
        log = self.invoke(*args, root=root, reject=True)
        self.assertTrue(os.path.samestat(prior, self.out.stat()), args)
        self.assertEqual(self.out.read_bytes(), data, args)
        if args[0] in ('--cost', '--model'):
            self.assertNotIn('instructions=', log)

    def reject_source(self, source, root=ROOT):
        self.src.write_text(source)
        for args in [('--check', self.src), ('--cost', self.src), ('--model', self.src),
                     (self.src, self.out), ('--kind', 'form', self.src, self.out),
                     ('--build', self.src, self.out)]:
            with self.subTest(source=source, args=args):
                self.deny(*args, root=root)

    def test_registered_images(self):
        for spec, cert, expr, x, y in [(ADD, 'ReleaseAdd.addLiteral', 'x + y', 0, 1),
                                       (ADD, 'ReleaseAdd.swapLiteral', 'y + x', 1, 0),
                                       (DOUBLE, 'ReleaseAdd.doubleLiteral', 'x + x', 0, 0)]:
            with self.subTest(cert=cert):
                self.src.write_text(f'implements "{spec}"\nregisters x y sum\nsum = {expr}\n')
                bundle = self.work / f'{cert}.zip'
                self.invoke('--build', self.src, bundle)
                with ZipFile(bundle) as archive:
                    self.assertEqual(archive.read('artifact.bin'), struct.pack('<4Q', 1, 2, x, y))
                    manifest = json.loads(archive.read('manifest.json'))
                    self.assertEqual((manifest['spec'], manifest['certificate']), (spec, cert))

        # One full ZIP comparison with the old theorem-backed, explicitly selected build.
        self.src.write_text(SUM + PROOF)
        self.invoke('--build', self.src, self.out, *SELECTORS)
        self.assertEqual(self.out.read_bytes(), (self.work / 'ReleaseAdd.addLiteral.zip').read_bytes())

    def test_theorem_free_commands(self):
        self.src.write_text(HEADER + SUM)
        self.invoke('--check', self.src)
        report = self.invoke(self.src, self.out)
        self.assertIn('verified Form ISA bytes', report)
        self.assertEqual(self.out.read_bytes(), struct.pack('<4Q', 1, 2, 0, 1))
        # Reject edits to a real previously accepted program, not just a sentinel.
        self.src.write_text(HEADER + SUM + 'sum = x + y\n' + PROOF)
        self.deny(self.src, self.out)
        self.src.write_text(SUM + PROOF)
        self.deny(self.src, self.out, '--reference', self.out)
        self.src.write_text(HEADER + 'P 2 1 0\n')
        self.out.unlink()
        self.invoke('--kind', 'form', self.src, self.out)
        row = (1, 2, 1, 0)
        self.assertEqual(self.out.read_bytes(), struct.pack('<4Q', *row))
        for mode in ('--cost', '--model'):
            report = self.invoke(mode, self.src)
            self.assertIn('rows=1 ', report)
            self.assertIn('exact\n  instructions=1 loads=0 stores=0 branches=0 flushes=0 ', report)
            if mode == '--model':
                self.assertIn(' | ' + ' '.join(f'0x{word:016x}' for word in row), report)

    def test_wrong_result_or_price(self):
        self.reject_source(HEADER + 'P 2 0 0\n')
        # Local proofs of the final register remain valid in both edits.
        doubled = SUM.replace('x + y', 'x + x') + PROOF.replace('in1', 'in0')
        redundant = SUM + 'sum = x + y\n' + PROOF
        self.src.write_text(redundant)
        self.assertIn('exact\n  instructions=2 ', self.invoke('--cost', self.src))
        self.reject_source(HEADER + redundant)
        self.src.write_text(doubled)
        self.invoke('--check', '--kind', 'rows', self.src)
        self.deny('--check', self.src)
        self.reject_source(HEADER + doubled)
        # The bytes, local proof and CLI selectors agree with each other, not the header.
        self.deny('--build', self.src, self.out, '--spec', DOUBLE, '--certificate', 'ReleaseAdd.doubleLiteral')

    def test_selectors_and_supplied_proofs(self):
        self.reject_source(SUM)
        self.deny('--build', self.src, self.out, *SELECTORS)
        self.src.write_text(SUM + PROOF)
        self.deny('--build', self.src, self.out)
        self.src.write_text(HEADER + SUM + PROOF)
        self.deny('--build', self.src, self.out, '--spec', ADD, '--certificate', 'ReleaseAdd.swapLiteral')
        self.deny('--build', self.src, self.out, '--spec', DOUBLE, '--certificate', 'ReleaseAdd.addLiteral')
        self.reject_source(HEADER + SUM + PROOF.replace('in1', 'in0'))
        self.reject_source(HEADER + SUM + PROOF + 'theorem bad (P Q : Prop) (p : P) : Q := p\n')

    def test_header_scope(self):
        library = self.work / 'Library.form'
        declaration = 'def identity (P : Prop) (p : P) : P := p\n'
        library.write_text(declaration)
        self.src.write_text('import Library\n' + HEADER + SUM + PROOF)
        self.assertIn('checked localSum by affine', self.invoke('--check', self.src))
        library.write_text(HEADER + declaration)
        self.reject_source('import Library\n' + SUM + PROOF)
        for header in [f'implements {ADD}\n', f'implements "{ADD}\n', 'implements ""\n',
                       'implements "form-isa/unknown/v1"\n', 'implements "rv64/copy-zero/v1"\n',
                       f'implements "{ADD}" extra\n', HEADER + HEADER]:
            self.reject_source(header + SUM + PROOF)
        self.reject_source(SUM + HEADER + PROOF)
        self.reject_source(HEADER)
        self.reject_source(HEADER + declaration)

    def test_unsupported_modes(self):
        self.src.write_text(HEADER + SUM + PROOF)
        for options in [('--kind', 'elf'), ('--kind', 'rows'), ('--kind', 'serialized'),
                        ('--kind', 'form', '--unverified'), ('--unverified',),
                        ('--proof-frame',), ('--assembly',), ('--object', 'sum', '--return', '2')]:
            self.deny(*options, self.src, self.out)
        self.deny('--check', self.src, '--unverified')
        self.deny('--check', '--kind', 'rows', self.src)
        self.deny('--build', self.src, self.out, '--unverified')
        reference = self.work / 'sum.bin'
        reference.write_bytes(struct.pack('<4Q', 1, 2, 0, 1))
        for mode in ('--cost', '--model'):
            self.deny(mode, '--reference', reference, self.src)
            self.deny(mode, '--kind', 'elf', self.src)
        # Bare export requires a new path, so an existing output cannot mask acceptance.
        request = self.work / 'request'
        for kind in ('form', 'check'):
            self.invoke('--bare-request', '--kind', kind, self.src, request, reject=True)
            self.assertFalse(request.exists())

    def test_program_receipt(self):
        # All four authenticated semantics concern this exact ISA, not an ELF.
        for name, count in [('ProgramSum', 1), ('ResultSum', 1), ('ResultLoop', 10), ('BoundLoop', 4)]:
            src = ROOT / 'FormLang' / f'{name}.form'
            with self.subTest(name=name):
                receipt = self.invoke(src, self.out)
                self.assertIn('verified Form ISA bytes', receipt)
                self.assertEqual(self.out.stat().st_size, 32 * count)
                if count == 1:
                    self.assertEqual(self.out.read_bytes(), struct.pack('<4Q', 1, 2, 0, 1))
                self.deny('--unverified', src, self.out)
                self.deny('--check', '--unverified', src)

    def test_component_without_elf_lowering(self):
        # A half-word load has a valid Form encoding but no scalar ELF.
        row = struct.pack('<4Q', 8, 0, 0, 1)
        self.src.write_text(with_image_claim('A 1\n8 0 0 1', row))
        self.assertIn('checked fixture_image by term', self.invoke('--check', '--kind', 'rows', self.src))
        report = self.invoke('--kind', 'rows', self.src, self.out)
        self.assertIn('32 component ISA bytes', report)
        self.assertNotIn('verified Form ISA', report)
        self.assertEqual(self.out.read_bytes(), row)
        self.deny('--check', self.src)
        self.deny(self.src, self.out)
        self.deny('--kind', 'elf', self.src, self.out)

    def test_missing_or_stale_closure(self):
        # Keep the real compiler and pins intact. Only mutate copies, after a good build.
        registry = 'config/runtime-policies.json'
        inputs = json.loads((ROOT / registry).read_bytes())[ADD]['inputs']
        files = ['form', registry, 'bootstrap/form.sha256', 'bootstrap/native.elf', 'bootstrap/native.sha256']
        for name in files + [f'FormLang/{pin.split()[1]}.form' for pin in inputs]:
            target = self.work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, target)
        source = HEADER + SUM
        self.src.write_text(source)
        self.invoke('--check', self.src, root=self.work)
        self.invoke('--build', self.src, self.out, *SELECTORS, root=self.work)
        for name in ('FormLang/ReleaseAdd.form', registry):
            path = self.work / name
            original = path.read_bytes()
            with self.subTest(stale=name):
                path.write_bytes(original + b'\n')
                self.reject_source(source, root=self.work)
            with self.subTest(missing=name):
                path.unlink()
                self.reject_source(source, root=self.work)
            path.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
