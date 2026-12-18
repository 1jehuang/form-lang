"""Mutation controls for the shared Form/Lean artifact gate. No production writes."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from objects import ROOT, build_leaf, references
from kernel_artifacts import prove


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

    def test_positive_and_stale_output(self):
        self.build()
        self.assertEqual(self.out.read_bytes(), self.expected)
        with self.assertRaises(FileExistsError):
            self.build()

    def test_missing_source(self):
        self.source.unlink()
        with self.assertRaises(FileNotFoundError):
            self.build()
        self.assertFalse(self.out.exists())

    def test_erased_or_weakened_claim(self):
        header, claim = self.original.split('theorem ')
        for text in (header, self.original.replace('P (imageWords @image)', 'P resetRows'),
                     header.split('def resetRows')[0] + 'def resetRows : Words := imageWords @image\n'
                     + 'theorem ' + claim):
            self.source.write_text(text)
            with self.assertRaisesRegex(ValueError, 'row claim'):
                self.build()
            self.assertFalse(self.out.exists())

    def test_wrong_program_and_coordinated_edit(self):
        # The second edit satisfies its own row claim but not the Lean reference.
        wrong = self.original.replace('S L 16 1', 'S L 16 2')
        for text in (wrong, wrong.replace('quad 0 16 1 0', 'quad 0 16 2 0')):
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

    def test_not_just_text(self):
        self.ref.write_bytes(self.expected[:-1] + bytes([self.expected[-1] ^ 1]))
        with self.assertRaisesRegex(RuntimeError, 'Form object check failed'):
            self.build()
        self.assertFalse(self.out.exists())


if __name__ == '__main__':
    unittest.main()
