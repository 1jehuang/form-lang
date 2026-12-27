"""Exercise the actual affinity plans without booting a guest or rebuilding the kernel."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


class AffinityContract(unittest.TestCase):
    def test_affinity_laws(self):
        src = Path(__file__).resolve().parent
        compiler = src.parents[1] / 'form'
        flow = (src / 'PlatformFlow.form').read_text()
        # Keep the general report theorem independent of earlier 1/2-CPU
        # observations. A failure in CapacityChecked cannot stand in for it.
        cases = {
            'OnlineMaskChecked': (
                ('eq width one (read8 ptr z request)', 'eq width one (read16 ptr z request)'),
                ('(read16 ptr z request)', '(read8 ptr z request)'),
                ('probe ptr width z', 'probe ptr one z'),
                ('lt (lit PlatformHex10) count unsupported', 'lt (lit 0x11) count unsupported'),
                ('let mask := sat (shl one count) one;', 'let mask := sat (shl one one) one;'),
                ('eq online z invalid', 'eq online z unsupported'),
                ('eq online mask done unsupported', 'eq online mask done done'),
            ),
            'AffinityReportChecked': (
                ('eq count z refuse', 'eq count one refuse'),
                ('lt (lit PlatformHex10) count refuse', 'lt (lit 0x11) count refuse'),
                ('write64 dst z (sat (shl one count) one)', 'write64 dst z (sat (shl one one) one)'),
            ),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copyfile(src / 'Words.form', root / 'Words.form')
            plan = root / 'PlatformFlow.form'
            proof = root / 'AffinityCheck.form'

            def check():
                return subprocess.run([compiler, '--check', proof.name], cwd=root,
                                      capture_output=True, text=True, timeout=120)

            for law, mutations in cases.items():
                # Locate by declaration rather than by the importing system module.
                name = 'LOM' if law == 'OnlineMaskChecked' else 'AffinityReportLaw'
                pattern = rf'(?ms)^def {name} : Prop :=.*?^theorem {law} : {name} :=.*?(?=^(?:def|theorem) |\Z)'
                matches = [block for file in src.glob('*.form')
                           for block in re.findall(pattern, file.read_text())]
                self.assertEqual(len(matches), 1, law)
                proof.write_text('import PlatformFlow\n' + matches[0])
                plan.write_text(flow)
                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                self.assertIn(f'checked {law} by term', valid.stdout)
                for old, new in mutations:
                    with self.subTest(law=law, change=new):
                        self.assertEqual(flow.count(old), 1, old)
                        plan.write_text(flow.replace(old, new))
                        rejected = check()
                        self.assertEqual(rejected.returncode, 1, rejected.stderr)
                        self.assertRegex(rejected.stderr, rf'(?m)declaration {law} failed type checking$')
