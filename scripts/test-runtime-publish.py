"""Acceptance tests for the public release path, including atomic refusal."""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEMO = 'FormLang.Experiments.RuntimeReleaseDemo'


class Publish(unittest.TestCase):
    def test_publication(self):
        with tempfile.TemporaryDirectory() as d:
            src, dst = (Path(d) / n for n in ['input.bin', 'output.bin'])
            def run(profile, proof):
                return subprocess.run([ROOT/'scripts/release-runtime.py', src, dst, '--profile', profile,
                                       '--certificate', DEMO + '.' + proof], capture_output=True, text=True)
            profile = 'demo-copy/toy-v3/every-world'
            src.write_bytes(b'\1\0')
            for proof in ('cert', 'singleWorldCert'):
                self.assertNotEqual(run(profile, proof).returncode, 0)
            self.assertFalse(dst.exists())
            passed = run(profile, 'releaseCert')
            self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
            self.assertEqual(dst.read_bytes(), src.read_bytes())
            src.write_bytes(b'\2\0')
            for key, proof in [(profile, 'releaseCert'), (profile, 'alternateCert'), ('form-isa/kernel/real', 'cert')]:
                self.assertNotEqual(run(key, proof).returncode, 0)
                self.assertEqual(dst.read_bytes(), b'\1\0')
            for extra in [[], [profile, DEMO+'.cert'], ['form-isa/kernel/real', DEMO+'.cert']]:
                proc = subprocess.run([ROOT/'scripts/build.sh', src, dst, *extra], capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertEqual(dst.read_bytes(), b'\1\0')

if __name__ == '__main__':
    unittest.main()
