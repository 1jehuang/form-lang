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
                # PPP: bound the read, probe the exact extent, then start at bit zero.
                ('lt pair n (inspect pair) (inspect n)', 'lt pair n (inspect n) (inspect pair)'),
                ('probe ptr width z', 'probe ptr pair z'),
                ('probe ptr width z', 'probe ptr width (lit PlatformHex1)'),
                ('eq count z bad', 'eq count z (ret z)'),
                ('lt (lit 0x60) count bad', 'lt (lit 0x61) count bad'),
                ('shl width (lit PlatformHex3)', 'shl width (lit PlatformHex2)'),
                ('count z z z)', 'count (lit PlatformHex1) z z)'),
                ('count z z z)', 'count (lit PlatformHex8) z z)'),
                # PPPWalk: exhaustion must reject before reading another byte.
                ('eq i n short', 'eq i (plus n one) short'),
                ('eq any z invalid unsupported', 'eq any z invalid (ret z)'),
                ('eq any z invalid unsupported', 'eq any z unsupported unsupported'),
                ('read8 (plus ptr', 'read16 (plus ptr'),
                ('shr i (lit PlatformHex3)', 'shr z (lit PlatformHex3)'),
                ('shr i (lit PlatformHex3)', 'shr n (lit PlatformHex3)'),
                ('band i (lit PlatformHex7)', 'band i (lit PlatformHex3)'),
                ('bor any online', 'bor z online'),
                ('bor lost (bxor online mask)', 'bor z (bxor online mask)'),
                ('let next := plus i one;', 'let next := plus i (lit PlatformHex2);'),
                ('eq found z invalid', 'eq found z (ret z)'),
                ('eq absent z (ret z) unsupported', 'eq absent z (ret z) (ret z)'),
                ('eq next count done', 'eq i count done'),
                ('eq next count done', 'eq next (sat count (lit PlatformHex8)) done'),
                ('walk ptr n count next found absent', 'walk ptr n count i found absent'),
            ),
            'AffinityReportChecked': (
                ('eq count z refuse', 'eq count one refuse'),
                ('lt (lit 0x60) count refuse', 'lt (lit 0x61) count refuse'),
                ('put (bits count)', 'put (bits one)'),
                ('lt (lit 0x3f) count upper', 'lt (lit 0x40) count upper'),
                ('(put full) more', '(put (bits count)) more'),
                ('lt size pair', 'lt size word'),
                ('probe dst pair one (fun (ok : V) => eq ok z',
                 'probe dst word one (fun (ok : V) => eq ok z'),
                ('write64 dst z full', 'write64 dst z z'),
                ('write64 dst word (bits', 'write64 dst z (bits'),
                ('bits (sat count (lit 0x40))', 'bits (sat count (lit 0x3f))'),
                ('(ret pair))))', '(ret word))))'),
                ('write64 dst z bits (ret word)', 'write64 dst z bits (ret pair)'),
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
                module = 'SchedulerLaw.form' if law == 'OnlineMaskChecked' else 'Capacity.form'
                matches = re.findall(pattern, (src / module).read_text())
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
