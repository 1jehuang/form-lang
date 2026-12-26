"""Native proof controls for voyage, string services and policy flows."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

K = Path(__file__).resolve().parent
FORM = K.parents[1] / 'form'


class Refinement(unittest.TestCase):
    def controls(self, source, cases, roots=None):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for path in source.glob('*.form'):
                (root / path.name).write_bytes(path.read_bytes())

            def check(module):
                return subprocess.run([FORM, '--check', root / (module + '.form')],
                                      cwd=root, capture_output=True, text=True, timeout=60)

            def accept():
                reports = []
                for module in roots or [case[0] for case in cases]:
                    result = check(module)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    reports.append(result.stdout + result.stderr)
                report = ''.join(reports)
                for *_, theorem in cases:
                    self.assertIn(f'checked {theorem} by term', report)

            accept()

            for module, target, before, after, theorem in cases:
                with self.subTest(theorem=theorem):
                    path = root / (target + '.form')
                    original = path.read_text()
                    self.assertIn(before, original)
                    try:
                        path.write_text(original.replace(before, after, 1))
                        bad = check(module)
                        self.assertEqual(bad.returncode, 1, bad.stderr)
                        self.assertRegex(bad.stderr, rf'{module}\.form:\d+: declaration {theorem} failed type checking\n?$')
                    finally:
                        path.write_text(original)
            accept()

    def test_context(self):
        root = 'BindContextFlow'
        self.controls(K / 'machine', [
            (root, root, 'lt n (lit 0x2000)', 'lt n (lit 0x2001)', 'bcxRecordChecked'),
            (root, root, 'lt (lit 0x2000) n', 'lt (lit 0x2000) (plus n (lit 0x1))', 'bcxQueueChecked'),
            (root, root, '(ret (lit 0x0)) (back lo limit p)',
             '(ret (lit 0x1)) (back lo limit p)', 'bcxBackChecked'),
            (root, root, '(ret (lit 0x0)) (forward limit (plus p',
             '(ret (lit 0x1)) (forward limit (plus p', 'bcxForwardChecked'),
            (root, root, 'mark lo hi (fun', 'mark hi lo (fun', 'bcxFinishChecked'),
        ], [root])

    def test_builder_bytes(self):
        # Keep the link layout and work ledger. Fail on the actual call or
        # operand bytes, not a stale publisher pin or a malformed ELF.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            d = Path(tmp)
            request, = (line.split("'", 2)[1] for line in (K / 'build.sh').read_text().splitlines()
                        if line.strip().startswith("builder_arch='"))
            subprocess.run([FORM, '--assembly-set', '--architecture', request,
                            K / 'BuildHost.form', d], cwd=d, check=True, stdout=subprocess.DEVNULL)
            subprocess.run(['as', '--64', '-o', 'Build.o', 'BuildHost.s', 'Build.s'], cwd=d, check=True)
            subprocess.run(['ld', '-z', 'noexecstack', '-o', 'Build', 'Build.o'], cwd=d, check=True)
            image = d / 'Build'
            original = image.read_bytes()
            first = original.index(bytes.fromhex('48 89 e7 e8 4a 04 00 00'))

            def check():
                return subprocess.run(['bash', K / 'check-builder.sh', image], cwd=d,
                                      capture_output=True, text=True, timeout=30)

            self.assertEqual(check().returncode, 0)
            for offset, old, wrong in ((4, 0x4a, 0x4b), (12, 60, 61), (34, 0xc2, 0xc3)):
                patched = bytearray(original)
                self.assertEqual(patched[first + offset], old)
                patched[first + offset] = wrong
                image.write_bytes(patched)
                refused = check()
                self.assertEqual(refused.returncode, 1, refused)
                self.assertIn('declaration BEActual failed type checking', refused.stderr)
            image.write_bytes(original)
            self.assertEqual(check().returncode, 0)

    def test_machine(self):
        self.controls(K / 'machine', [
            ('RefineWindow', 'RefineWindow', 'STOpen W M s a', 'STOpen W M a s', 'rfInductive'),
            ('RefineBoot', 'RefineBoot', 'kAppend W first ticks', 'kAppend W ticks first', 'rfBill'),
            ('RefineCostLaw', 'RefineCost', 'rcFold W T rate ticks tail', 'rcFold W T rate h tail', 'rcDerive'),
            ('RefinePathLaw', 'RefinePath', 'drive l s pc b n e o p allow why',
             'drive l s pc b n e o p why allow', 'rpMark'),
            # A refusal must retain the actual terminal state, not the initial one.
            ('RefinePathLaw', 'RefinePath', 'LEnd W M drive last t h k', 'LEnd W M drive last s h k', 'rpDerive'),
            ('RefineHistory', 'RefineHistory', 'XLength W h j', 'XLength W h (xMore j)', 'rfResume'),
            ('RefineAgreement', 'RefineAgreement', 'XSameByte (byte m q) (byte n q)',
             'XSameByte (byte m q) (byte n ip)', 'rfAgreement'),
            ('RefineCopy', 'RefineCopy', 'rcRead W M e a j', 'rcRead W M e a i', 'rcBehavior'),
            ('RefineStore', 'RefineStore', 'RfsEq W pc (xRd W M XTest e b08 r sp)',
             'RfsEq W pc (xRd W M XTest e b08 m sp)', 'rfsFill'),
            ('RefineScanLaw', 'RefineScanLaw', 'b01 i (xLit W M O e xEight)',
             'b02 i (xLit W M O e xEight)', 'scPositive'),
        ], roots=('RequireVoyageLaw', 'RequireShelfStrings'))

    def test_policies(self):
        self.controls(K, [
            ('AdapterPolicy', 'AdapterFlow', 'fill dst z bytes', 'fill dst bytes z', 'adapterPolicyChecked'),
            ('ScriptPolicy', 'ScriptFlow', 'eq c (lit 0x20)', 'eq c (lit 0x21)', 'ScriptPolicyChecked'),
            ('RecordPolicy', 'RecordLocksFlow', 'write64 dst (lit 0x8) pid',
             'write64 dst (lit 0x0) pid', 'RecordPolicyChecked'),
            ('RightsPolicy', 'RightsFlow', '0xffffffffffffff9f', '0xffffffffffffffff', 'RightsTableChecked'),
        ])


if __name__ == '__main__':
    unittest.main()
