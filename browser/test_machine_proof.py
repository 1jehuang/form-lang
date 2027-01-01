"""Exercise a real private production link. Never execute mutated binaries."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
try:
    from browser import build, machine_proof as proof, native
finally:
    sys.path.pop(0)


class MachineProofTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.pin = (build.HERE / 'profile.pin').read_text()
        exe = cls.work / build.BINARY.name
        build.link(cls.work, exe)
        cls.image = exe.read_bytes()
        cls.source = cls.work / 'form'
        cls.assembly = cls.work / 'assembly'
        cls.program = native.check(cls.image, cls.source, cls.pin)
        cls.code = cls.read(cls.image, cls.assembly)
        elf = native.Image(cls.image)
        cls.start = elf.code.offset + cls.program.base - elf.code.addr
        cls.proofs = cls.work / 'proofs'
        cls.proofs.mkdir()
        proof.stage(cls.proofs, cls.source)

    @classmethod
    def read(cls, image, assembly):
        return {p.name: p for p in proof.procedures(image, cls.program, assembly, cls.pin)}

    def test_complete_production_link(self):
        checked = proof.check(self.image, self.source, self.pin)
        self.assertEqual(list(self.code), list(checked.starts))
        self.assertEqual(b''.join(p.data for p in self.code.values()), checked.text)
        self.assertEqual(checked.text, self.image[self.start:self.start + len(checked.text)])
        self.assertGreaterEqual(len(checked.starts), 512)
        self.assertFalse(list(self.work.glob('machine-*')))

    def reject_bytes(self, p):
        job = proof.quote(self.proofs, 0, [p])
        with self.assertRaisesRegex(ValueError, f'declaration bytes_{p.name}_0 failed type checking'):
            proof.verify(job)

    def test_form_itself_rejects_loaded_branch_store_and_call(self):
        # Supply the original validated geometry directly to the quotation
        # step so native.check cannot reject the mutation ahead of Form.
        for name, op in [('brPixel', 'N'), ('brFill', 't'), ('brPaint', 'C')]:
            with self.subTest(proc=name):
                old = self.code[name]
                pos = self.start + self.program.starts[name]
                for site in old.code:
                    if site.op == op and (op != 'C' or site.target == 'fk_6_brFill'):
                        break
                    pos += site.size
                else:
                    self.fail(f'missing {op} in {name}')
                data = bytearray(self.image)
                data[pos if op == 't' else pos + site.size - 1] ^= 1
                altered = self.read(bytes(data), self.assembly)[name]
                self.assertEqual(altered.code, old.code)
                self.assertNotEqual(altered.data, old.data)
                self.reject_bytes(altered)

    def test_changed_or_missing_assembly_cannot_be_derived_from_elf(self):
        other = self.work / 'other'
        shutil.copytree(self.assembly, other)
        raster = other / 'Raster.s'
        prefix, marker, rest = raster.read_text().partition('fk_6_brFill:\n')
        self.assertTrue(marker)
        raster.write_text(prefix + marker + rest.replace('movl %ecx,0(%rax)', 'movb %cl,0(%rax)', 1))
        stale = self.read(self.image, other)['brFill']
        self.assertNotEqual(stale.code, self.code['brFill'].code)
        self.assertEqual(stale.data, self.code['brFill'].data)
        self.reject_bytes(stale)
        raster.unlink()
        with self.assertRaises(FileNotFoundError):
            self.read(self.image, other)

    def test_join_order_and_required_conclusion(self):
        job = proof.quote(self.proofs, 1, [self.code['brPixel'], self.code['brFill']])
        root, _ = job
        text = root.read_text()
        before = 'bmJoin piece_brPixel_0 piece_brFill_0'
        self.assertIn(before, text)
        root.write_text(text.replace(before, 'bmJoin piece_brFill_0 piece_brPixel_0'))
        with self.assertRaisesRegex(ValueError, 'declaration verified1'):
            proof.verify(job)
        # A successful check of the individual pieces is not a join proof.
        root.write_text(text.split('theorem verified1')[0])
        with self.assertRaisesRegex(ValueError, 'missing or repeated machine claim: verified1'):
            proof.verify(job)

    def test_missing_job_is_not_partial_success(self):
        groups = list(proof.batches(self.code.values()))
        with patch.object(proof, 'batches', return_value=groups[:-1]), \
                self.assertRaisesRegex(ValueError, 'incomplete job partition'):
            proof.check(self.image, self.source, self.pin)

    def test_substituted_proof_cannot_publish(self):
        def stale_link(work, exe):
            exe.write_bytes(self.image)
            shutil.copytree(self.assembly, work / 'assembly')
            source = work / 'form'
            shutil.copytree(self.source, source)
            spec = source / 'Machine.form'
            spec.write_text(spec.read_text().split('theorem bmVerify')[0])

        out = self.work / 'previous'
        pages = out / 'pages'
        pages.mkdir(parents=True)
        binary = out / build.BINARY.name
        binary.write_bytes(b'previous')
        page = pages / 'index.html'
        page.write_bytes(b'old page')
        with patch.object(build, 'link', stale_link), self.assertRaisesRegex(ValueError, 'proof closure differs'):
            build.build(out)
        self.assertEqual(binary.read_bytes(), b'previous')
        self.assertEqual(page.read_bytes(), b'old page')
        self.assertEqual(set(out.iterdir()), {binary, pages})
        self.assertEqual(list(pages.iterdir()), [page])


if __name__ == '__main__':
    unittest.main()
