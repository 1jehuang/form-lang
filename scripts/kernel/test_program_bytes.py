"""Exercise program replay on fresh inputs, then falsify evidence, not code."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
MACHINE = ROOT / 'scripts/kernel/machine'
SUM = ROOT / 'FormLang/ProgramSum.form'
WINDOW = MACHINE / 'ProgramWindow.form'

# Round-trip a halfword in isolated RAM. Neither this program nor the wide
# broadcast below occurs in the kernel publisher's fixed example inventory.
HALFWORD = '''import Program

A 3
0 0 0 0
9 0 1 1
8 1 0 1

def fiRead (s : ProgState) : ProgState :=
  let bits := mul (succ seven) two;
  let u := prStore s nz (prScSlice zero bits (prLoad s nz) (prRead s one));
  prSet u one (lowK bits (prLoad u nz))
def fiSpec : ProgSpec := fun (s : ProgState) =>
  prOutcome (fiRead (prSet s zero nz)) (mk three one one zero zero)

theorem fiCorrect : Satisfies fiSpec @image := prStraight fiSpec
'''

MAXIMUM = '''import Program

registers x
vectors copies
x = 18446744073709551615
copies = x

def batchSpec : ProgSpec := fun (s : ProgState) =>
  let t := prSet (prInit s one) zero {word};
  prOutcome (prGroup t zero (fun (i : Nat) => prRead t zero)) (mk three zero zero zero zero)

theorem batchCorrect : Satisfies batchSpec @image := prStraight batchSpec
'''.format(word='(n1 ' * 64 + 'nz' + ')' * 64)


class ProgramBytes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        cls.machine = cls.root / 'scripts/kernel/machine'
        shutil.copytree(MACHINE, cls.machine)
        for name in ('FormLang', 'bootstrap'):
            (cls.root / name).symlink_to(ROOT / name, target_is_directory=True)
        cls.maximum = cls.root / 'Maximum.form'
        cls.maximum.write_text(MAXIMUM)

    def replay(self, target, source, *options, error=None):
        before = source.read_bytes()
        run = subprocess.run(
            ['bash', self.machine / 'check.sh', ROOT / 'form', 'program', target, source, *options],
            cwd=self.root, env=dict(os.environ, TMPDIR=str(self.root)),
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        self.assertEqual(before, source.read_bytes())
        marker = f'Form: checked costed @image transfer to {target}'
        if error is None:
            self.assertEqual(run.returncode, 0, run.stdout)
            self.assertIn(marker, run.stdout)
        else:
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertNotIn(marker, run.stdout)
            self.assertIn(error, run.stdout)

    def forge(self, name, original, replacement, *args, error):
        # Reach the Form checker behind the production package pin. The
        # compiler, implementation and quoted object are all unmodified.
        file = self.machine / name
        code = file.read_text()
        self.assertEqual(code.count(original), 1)
        try:
            file.write_text(code.replace(original, replacement))
            self.replay(*args, error=error)
        finally:
            file.write_text(code)

    def test_new_contract(self):
        subject = self.root / 'Halfword.form'
        subject.write_text(HALFWORD)
        self.replay('object', subject, 'halfword', '0', '1', 'stack')

    def test_rv_operand(self):
        self.forge('RvBridge.awk', 'srNat(b[i]) " " srNat(c[i])',
                   'srNat(b[i]) " " srNat(b[i])', 'rv64', SUM,
                   error='declaration rlTable failed type checking')

    def test_sysv_operand(self):
        self.forge('ObjectRows.awk', 'z = srNat(c[i])', 'z = srNat(b[i])',
                   'object', SUM, 'leaf', '0', '2',
                   error='declaration leafRows failed type checking')

    def test_missing_sysv_bill(self):
        self.forge('ObjectBridge.awk', 'theorem leafPhysical :', 'theorem leafOmitted :',
                   'object', SUM, 'leaf', '0', '2',
                   error='incomplete program proof: leafPhysical')

    def test_vector_tariff(self):
        self.forge('MixedBridge.awk', 'if (k==20) return "(mk one four zero zero zero)"',
                   'if (k==20) return "(mk one one zero zero zero)"', 'rvv', WINDOW,
                   error='declaration leafPriced failed type checking')

    def test_high_octet(self):
        self.replay('rvv', self.maximum)
        self.forge('MixedBridge.awk', 'oct(S[32*i+j])', 'oct(j==23 ? 0 : S[32*i+j])',
                   'rvv', self.maximum, error='declaration leafPriced failed type checking')

    def test_selector(self):
        subject = self.root / 'Ambiguous.form'
        subject.write_text(SUM.read_text() + '\ntheorem extra : Satisfies sumSpec @image := sumCorrect\n')
        self.replay('rv64', subject, error='expected import Program and one literal Satisfies theorem')


if __name__ == '__main__':
    unittest.main()
