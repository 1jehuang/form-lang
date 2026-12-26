"""Exercise access admission on the normal linked supervisor, never a toy map."""
import hashlib
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
BIN = ROOT / '.lake/serverless'


class AccessImage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.elf = BIN / 'form-kernel.elf'
        cls.ledger = BIN / 'form-kernel.work'
        cls.model = cls.work / 'admitted.model'
        cls.quote = cls.work / 'quote'
        # Replay the real evidence once. Never authorize a unit by name alone.
        subprocess.run(['bash', KERNEL / 'check-model.sh', cls.elf, cls.ledger,
                        cls.model, cls.quote], cwd=cls.work, check=True, timeout=1800)
        if cls.model.read_bytes() != (BIN / 'form-kernel.model').read_bytes():
            raise AssertionError('installed supervisor model differs from replay')

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=self.work)
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / 'scripts/kernel'
        self.access = self.src / 'access'
        shutil.copytree(KERNEL / 'access', self.access)
        for name in ('form', 'FormLang', 'bootstrap'):
            (self.root / name).symlink_to(ROOT / name)
        for name in ('Recipes.awk', 'QuoteModel.awk', 'Coverage.awk'):
            shutil.copyfile(KERNEL / name, self.src / name)
        for path in self.inputs():
            if path.parent == self.src:
                shutil.copyfile(KERNEL / path.name, path)

    def inputs(self):
        for row in (self.access / 'inputs.sha256').read_text().splitlines():
            yield self.root / row.split()[1]

    def gate(self, error=None, *, ledger=None, model=None, quote=None):
        result = subprocess.run(['bash', self.access / 'check.sh', self.elf, ledger or self.ledger,
                                 model or self.model, quote or self.quote], cwd=self.root,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        self.assertEqual(result.returncode, 1 if error else 0, result.stdout)
        self.assertIn(error or 'units at 0x10000c', result.stdout)

    def test_current(self):
        self.gate()

    def test_header(self):
        stale = self.root / 'stale'
        stale.write_bytes(self.ledger.read_bytes() + b'\n')
        self.gate('wrong supervisor or origin', ledger=stale)
        stale.write_bytes(self.model.read_bytes().replace(b'text 10000c ', b'text 100000 ', 1))
        self.gate('wrong supervisor or origin', model=stale)

    def test_stale_quote(self):
        quote = self.root / 'other'
        shutil.copytree(self.quote, quote)
        for name in ('BoundPage0.form', 'BoundUnit0.form', 'BoundSize1.form', 'units', 'BoundWhole.form'):
            with self.subTest(file=name):
                target = quote / name
                target.write_bytes(target.read_bytes() + b'\n')
                self.gate('access evidence differs from checked supervisor', quote=quote)
                shutil.copyfile(self.quote / name, target)

    def test_repinned_floor(self):
        # Change the procedure AND its flow, refreshing the access input list.
        # Even an approved change must meet the independent limit contract.
        for name in ('Pages.form', 'FaultFlow.form'):
            path = self.src / name
            path.write_text(path.read_text().replace('0x400000', '0x200000', 1))
            self.assertNotEqual(path.read_bytes(), (KERNEL / name).read_bytes())
        self.repin()
        self.gate('declaration ahShape failed type checking')

    def test_repinned_caller(self):
        # Keep the procedure, its continuation and the local hashes coherent.
        # The companion client root must still reject clearing the extra byte.
        for name, old, new in (
                ('Platform.form', 'call kZero out 390', 'call kZero out 391'),
                ('PlatformFlow.form', 'clear dst size (fun (ignored : V) =>',
                 'clear dst (lit 0x187) (fun (ignored : V) =>')):
            path = self.src / name
            text = path.read_text()
            self.assertIn(old, text)
            path.write_text(text.replace(old, new))
        self.repin()
        self.gate('declaration xuSafe failed type checking')

    def repin(self):
        manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' +
                           str(p.relative_to(self.root)) + '\n' for p in self.inputs())
        (self.access / 'inputs.sha256').write_text(manifest)

    def test_composition(self):
        script = self.access / 'Install.awk'
        original = script.read_text()
        for old, new, failure in (
                ('theorem admittedAccess', 'theorem unrelated', 'missing access proof admittedAccess'),
                ('printf " m%s",start[i]', 'printf " m%s",start[i<=2 ? 3-i : i]',
                 'declaration admittedAccess failed type checking')):
            with self.subTest(failure=failure):
                self.assertEqual(original.count(old), 1)
                script.write_text(original.replace(old, new))
                self.gate(failure)

    def test_cuts(self):
        names = (self.quote / 'units').read_text().splitlines()
        first, second, *rest = names
        for bad in (names[1:], names[:-1], [first, first, *rest], [first, 'BoundUnit01.form', *rest],
                    [first, second, first, *rest], names + [second], [first, names[-1]]):
            result = subprocess.run(['awk', '-f', self.access / 'Install.awk'],
                                    input='\n'.join(bad) + '\n', cwd=self.root, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn('invalid unit inventory', result.stderr)
            self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
