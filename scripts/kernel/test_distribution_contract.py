"""ABI changes must fail at their Form flows or laws, not just stale digests."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class DistributionContracts(unittest.TestCase):
    def challenge(self, module, architecture, companion, cases):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            if architecture == 'BanksProfile':
                # Mirror the production launcher's flat import namespace.
                for row in (HERE / 'tenant/launcher.sha256').read_text().splitlines():
                    src = HERE.parents[1] / row.split()[1]
                    self.assertFalse((work / src.name).exists())
                    shutil.copyfile(src, work / src.name)
            else:
                for src in HERE.glob('*.form'):
                    shutil.copyfile(src, work / src.name)
            code, profile, plan = [work / (name + '.form') for name in
                                   (module, architecture, companion)]
            source, pinned, proof = [p.read_text() for p in (code, profile, plan)]
            frame = work / 'evidence'

            def check():
                return subprocess.run([FORM, '--proof-frame', code.name, frame], cwd=work,
                                      capture_output=True, timeout=600)

            accepted = check()
            self.assertEqual(accepted.returncode, 0, accepted.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for old, new, expected, change in cases:
                with self.subTest(old=old, new=new, expected=expected):
                    self.assertEqual(source.count(old), 1)
                    code.write_text(source.replace(old, new))
                    if change:
                        self.assertEqual(proof.count(change[0]), 1)
                    plan.write_text(proof.replace(*change) if change else proof)
                    profile.write_text(pinned)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    match = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                         rb'([a-f0-9]{64})\n', stale.stderr)
                    self.assertIsNotNone(match, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    prefix = f'module {module} '
                    updated, count = re.subn('(?m)^' + prefix + '[a-f0-9]{64}$',
                                             prefix + match[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {expected} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)

    def test_terminal_directory(self):
        guard = 'if kind < 2 goto component'
        split = 'lt kind (lit 0x2) resume'
        self.challenge('Names', 'Architecture', 'ResolveFlow', [
            (guard, 'if kind == 0 goto component', 'ArchFlow_nsResolve_skip', None),
            (guard, 'if kind < 1 goto component', 'ScopeDotChecked',
             (split, 'lt kind (lit 0x1) resume')),
            (guard, 'if kind < 3 goto component', 'ScopeDotChecked',
             (split, 'lt kind (lit 0x3) resume')),
        ])

    def test_cpu_features(self):
        policy = 'lpvCpuMask'
        flow = 'ArchFlow_vrFeatures_dispatch'
        self.challenge('Vcpu', 'BanksProfile', 'LaunchCheckVcpu', [
            ('x = x & 0x40982201', 'x = x & 0x40000000', flow, None),
            ('store32 dst x 148', 'store32 dst x 144', flow, None),
            ('rc = x & 0x40000000', 'rc = x & 0x40982201', policy,
             ('eq (band raw (n 0x40000000))', 'eq (band raw (n 0x40982201))')),
            ('x = x & 0x40982201', 'x = x & 0x50982201', policy,
             ('band raw (n 0x40982201)', 'band raw (n 0x50982201)')),
            ('x = x & 1\n', 'x = x & 3\n', policy,
             ('band raw (n 0x1)', 'band raw (n 0x3)')),
            ('store32 dst x 148', 'store32 dst x 144', policy,
             ('wr dst (n 0x94) (band raw', 'wr dst (n 0x90) (band raw')),
        ])


if __name__ == '__main__':
    unittest.main()
