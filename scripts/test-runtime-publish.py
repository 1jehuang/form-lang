"""Acceptance tests for the public release path, including atomic refusal."""
import subprocess
import hashlib
import json
import zipfile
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
            profile = 'demo-copy/toy-v6/exact-scope'
            src.write_bytes(b'\1\0')
            for proof in ('cert', 'singleWorldCert', 'releaseCert'):
                self.assertNotEqual(run(profile, proof).returncode, 0)
            self.assertFalse(dst.exists())
            passed = run(profile, 'fullCert')
            self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
            original = dst.read_bytes()
            with zipfile.ZipFile(dst) as z:
                self.assertEqual(z.read('artifact.bin'),src.read_bytes())
                manifest=json.loads(z.read('manifest.json'))
                self.assertEqual(manifest['sha256'], hashlib.sha256(src.read_bytes()).hexdigest())
                self.assertEqual(manifest['profile'],profile)
                self.assertIn('sources/FormLang/Experiments/RuntimeReleaseDemo.lean',z.namelist())
                witness=Path(d)/'Witness.lean'
                witness.write_bytes(z.read('Witness.lean'))
                subprocess.run(['lake','env','lean',witness],cwd=ROOT,check=True)
            src.write_bytes(b'\2\0')
            for key, proof in [(profile, 'fullCert'), (profile, 'alternateCert'), ('form-isa/kernel/real', 'cert')]:
                self.assertNotEqual(run(key, proof).returncode, 0)
                self.assertEqual(dst.read_bytes(), original)
            for extra in [[], [profile, DEMO+'.cert'], ['form-isa/kernel/real', DEMO+'.cert']]:
                proc = subprocess.run([ROOT/'scripts/build.sh', src, dst, *extra], capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertEqual(dst.read_bytes(), original)

if __name__ == '__main__':
    unittest.main()
