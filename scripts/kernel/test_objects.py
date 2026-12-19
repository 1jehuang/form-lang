"""Mutation controls for the shared Form/Lean artifact gate. No production writes."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from objects import LEAVES, ROOT, build_leaf, references
from form_objects import checked_fixture, checked_object
from kernel_artifacts import prove
from serverless.objects import main as build_guest

CONTRACT = 'theorem reset_contract : ResetContract (imageWords @image) := resetVerified'


class LeafTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(scratch.cleanup)
        cls.work = Path(scratch.name)
        for src in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(src, cls.work / src.name)
        cls.source = cls.work / 'KernelReset.form'
        cls.original = cls.source.read_text()
        references(cls.work, ['Reset'])
        cls.ref = cls.work / 'reference/reset.o'
        cls.expected = cls.ref.read_bytes()

    def setUp(self):
        self.source.write_text(self.original)
        self.ref.write_bytes(self.expected)
        self.out = self.work / 'reset.o'
        self.out.unlink(missing_ok=True)

    def build(self):
        build_leaf(self.work, 'Reset', self.source)

    def same_object_without_gate(self, text):
        # Run the real checker and reference comparison without build_leaf's policy.
        self.source.write_text(text)
        log = checked_object(self.work, 'form_reset', self.source, name='reset')
        self.assertEqual(self.out.read_bytes(), self.expected)
        self.out.unlink()
        return log.splitlines()

    def test_positive_and_stale_output(self):
        self.build()
        self.assertEqual(self.out.read_bytes(), self.expected)
        with self.assertRaises(FileExistsError):
            self.build()

    def test_guest_requires_fresh_directory(self):
        with tempfile.TemporaryDirectory(dir=self.work) as tmp:
            work = Path(tmp)
            extra = work / 'kadmission_9_0_extra.o'
            extra.write_bytes(b'not a linker input')
            with self.assertRaisesRegex(FileExistsError, 'empty private SERVICE'):
                build_guest(work)
            self.assertEqual(list(work.iterdir()), [extra])

    def test_missing_source(self):
        self.source.unlink()
        with self.assertRaises(FileNotFoundError):
            self.build()
        self.assertFalse(self.out.exists())

    def test_erased_or_weakened_claim(self):
        for stem, (_, rows, _, _) in LEAVES.items():
            source = self.work / f'Kernel{stem}.form'
            original = source.read_text()
            self.addCleanup(source.write_text, original)
            raw = stem.lower() + 'Raw'
            for text in (original.split('theorem ')[0],
                         original.replace('P @image', f'P {raw}'),
                         original.replace('P (imageWords @image)', f'P {rows}'),
                         original + 'def extra : ImageFold := @image\n'):
                with self.subTest(stem=stem):
                    source.write_text(text)
                    with self.assertRaisesRegex(ValueError, 'row claim'):
                        build_leaf(self.work, stem, source)
                    self.assertFalse((self.work / f'{stem.lower()}.o').exists())

        direct = self.original.split("def resetRows")[0] + "def resetRows : Words := imageWords @image\n"
        self.source.write_text(direct + self.original[self.original.index("def resetRawRows"):])
        with self.assertRaisesRegex(ValueError, "row claim"):
            self.build()
        self.assertFalse(self.out.exists())

    def test_missing_or_weakened_reset_contract(self):
        # Even another checked row claim with the right name and @ count is not behavior.
        weaker = ('theorem reset_contract (P : Words -> Prop) (h : P resetRows) '
                  ': P (imageWords @image) := h')
        for replacement, count in (('', 0), (weaker, 1)):
            with self.subTest(replacement=replacement):
                log = self.same_object_without_gate(self.original.replace(CONTRACT, replacement))
                self.assertEqual(log.count('checked reset_contract by term'), count)
                with self.assertRaisesRegex(ValueError, 'reset_contract'):
                    self.build()
                self.assertFalse(self.out.exists())

    def test_reset_contract_source_and_order(self):
        prefix = self.original.replace(CONTRACT, '')
        early = prefix.replace('theorem reset_image', CONTRACT + '\ntheorem reset_image')
        for text in (early, self.original + CONTRACT + '\n', self.original.replace('import ResetProof', '')):
            self.source.write_text(text)
            with self.assertRaisesRegex(ValueError, 'reset_contract'):
                self.build()
            self.assertFalse(self.out.exists())

    def test_coordinated_edit_same_object(self):
        # Change the base input and BOTH independent rows. Virtual r6 takes
        # r0's vacated x86 home, so only the behavior proof detects this here.
        changed = (self.original.replace('S P 19 0 17', 'S P 19 6 17')
                   .replace('quad 1 19 0 17', 'quad 1 19 6 17')
                   .replace('row w1 w19 w0 w17', 'row w1 w19 w6 w17'))
        log = self.same_object_without_gate(changed.replace(CONTRACT, ''))
        self.assertIn('checked reset_raw_image by term', log)
        self.assertIn('checked reset_image by term', log)
        self.source.write_text(changed)
        with self.assertRaisesRegex(RuntimeError, 'Form object check failed'):
            self.build()
        self.assertFalse(self.out.exists())

    def test_missing_or_duplicate_checker_entry(self):
        for stem, (claim, _, _, _) in LEAVES.items():
            source = self.work / f'Kernel{stem}.form'
            names = [f'{stem.lower()}_raw_image', claim]
            if stem == 'Reset':
                names.append('reset_contract')
            log = ''.join(f'checked {name} by term\n' for name in names)
            with patch('objects.checked_object', return_value=log) as check, patch('builtins.print'):
                build_leaf(self.work, stem, source)
                for name in names:
                    line = f'checked {name} by term\n'
                    for bad in ('', 'un' + line, line * 2):
                        with self.subTest(name=name, bad=bad):
                            check.return_value = log.replace(line, bad)
                            with self.assertRaisesRegex(ValueError, name):
                                build_leaf(self.work, stem, source)

    def test_wrong_program_and_coordinated_edit(self):
        # The second edit satisfies its own row claim but not the Lean reference.
        wrong = self.original.replace('S L 16 1', 'S L 16 2')
        for text in (wrong, wrong.replace('quad 0 16 1 0', 'quad 0 16 2 0')
                      .replace('row w0 w16 w1 w0', 'row w0 w16 w2 w0')):
            self.source.write_text(text)
            with self.assertRaisesRegex(RuntimeError, 'Form object check failed'):
                self.build()
            self.assertFalse(self.out.exists())

    def test_malformed_and_wrong_isa(self):
        # Test the semantic gate separately from both the Form claim and x86.
        # A wrong address must not acquire a valid theorem, even at the right size.
        with self.assertRaisesRegex(ValueError, 'exactly 9'):
            prove(self.work, {'reset': bytes(9 * 32 - 1)})
        with self.assertRaisesRegex(RuntimeError, 'kernel image contract failed'):
            prove(self.work, {'reset': bytes(9 * 32)})

    def test_same_object_wrong_isa(self):
        # Either unpinned virtual destination takes the first free home.
        # Even full ELF equality therefore need not imply ISA equality.
        with tempfile.TemporaryDirectory(dir=self.work) as tmp:
            work = Path(tmp)
            ref = work / 'reference'
            ref.mkdir()
            path = work / 'sample.form'
            path.write_text('L 6 9\ntheorem six : out6 = 9 by affine\n')
            obj = ref / 'sample.o'
            subprocess.run(['./form', '--object', 'sample', path, obj], cwd=ROOT, check=True)
            subprocess.run(['./form', '--kind', 'form', path, ref / 'sample.bin'], cwd=ROOT, check=True)
            path.write_text('L 7 9\ntheorem seven : out7 = 9 by affine\n')
            subprocess.run(['./form', '--object', 'sample', '--reference', obj, path, work / 'other.o'],
                           cwd=ROOT, check=True)
            self.assertEqual((work / 'other.o').read_bytes(), obj.read_bytes())
            with self.assertRaisesRegex(RuntimeError, 'ISA check failed'):
                checked_fixture(work, 'sample', path)
            self.assertFalse((work / 'sample.o').exists())
            self.assertFalse((work / 'sample.bin').exists())

    def test_not_just_text(self):
        self.ref.write_bytes(self.expected[:-1] + bytes([self.expected[-1] ^ 1]))
        with self.assertRaisesRegex(RuntimeError, 'Form object check failed'):
            self.build()
        self.assertFalse(self.out.exists())


if __name__ == '__main__':
    unittest.main()
