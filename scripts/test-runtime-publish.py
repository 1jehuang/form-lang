"""Acceptance tests for the public release path, including atomic refusal."""
import subprocess
import hashlib
import os
import json
import zipfile
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEMO = 'FormLang.Experiments.RuntimeReleaseDemo'


class Publish(unittest.TestCase):
    def test_proof_is_not_approval(self):
        # A genuine certificate for one spec cannot create a second spec.
        spec = 'form-isa/fixture'
        proof = ['--certificate', 'ReleaseAdd.addLiteral']
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            assembly, image, dst = (Path(d) / name for name in ('add.form', 'sum.bin', 'out.zip'))
            assembly.write_text('A 1 1 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n')
            native = ROOT / 'examples/image.form'
            subprocess.run(['./form', '--kind', 'form', native, image], cwd=ROOT, check=True)
            checked = subprocess.run(['./form', '--check-release', image, '--spec', 'form-isa/add-u64/v1'],
                                     cwd=ROOT, env={}, capture_output=True, text=True, check=True)
            self.assertIn('checked sealedImage by term', checked.stdout.splitlines())
            dst.write_bytes(b'prior publication')
            for mode, src in [('--build', native), ('--build', assembly), ('--publish', image)]:
                with self.subTest(mode=mode, source=src.name):
                    result = subprocess.run(['./form', mode, src, dst, '--spec', spec, *proof],
                                            cwd=ROOT, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn('no approved release spec', result.stderr)
                    self.assertEqual(dst.read_bytes(), b'prior publication')

    def test_publication(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            src, dst = (Path(d) / name for name in ('input.bin', 'output.zip'))
            src.write_bytes(b'\1\0')
            spec = 'demo-copy/toy-v6/exact-scope'
            proof = 'ReleaseWitness.demoLiteral'

            def publish(key, cert):
                return subprocess.run([ROOT / 'scripts/release-runtime.py', src, dst,
                                       '--spec', key, '--certificate', cert], capture_output=True)

            for cert in ('ReleaseWitness.demoComparator', 'ReleaseDemo.dFullCert', 'ReleaseDemo.dAdmission'):
                self.assertEqual(publish(spec, cert).returncode, 1)
                self.assertFalse(dst.exists())
            passed = publish(spec, proof)
            self.assertEqual(passed.returncode, 0, passed.stderr)
            original = dst.read_bytes()
            with zipfile.ZipFile(dst) as archive:
                self.assertEqual(archive.read('artifact.bin'), src.read_bytes())
                self.assertEqual(json.loads(archive.read('manifest.json'))['certificate'], proof)
            src.write_bytes(b'\2\0')
            for key in (spec, 'form-isa/kernel/real'):
                self.assertEqual(publish(key, proof).returncode, 1)
                self.assertEqual(dst.read_bytes(), original)
            for args in ([], [spec, proof], ['form-isa/kernel/real', proof]):
                result = subprocess.run([ROOT / 'scripts/build.sh', src, dst, *args], capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(dst.read_bytes(), original)


class LegacyPublish(unittest.TestCase):
    """Frozen reference-checkout diagnostics, not the native release gate."""

    def test_publication(self):
        with tempfile.TemporaryDirectory() as d:
            src, dst = (Path(d) / n for n in ['input.bin', 'output.bin'])
            def run(spec, proof):
                return subprocess.run([ROOT/'scripts/release-runtime.py', src, dst, '--spec', spec,
                                       '--certificate', DEMO + '.' + proof], capture_output=True, text=True)
            spec = 'demo-copy/toy-v6/exact-scope'
            src.write_bytes(b'\1\0')
            for proof in ('cert', 'singleWorldCert', 'releaseCert'):
                self.assertNotEqual(run(spec, proof).returncode, 0)
            self.assertFalse(dst.exists())
            passed = run(spec, 'fullCert')
            self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
            original = dst.read_bytes()
            with zipfile.ZipFile(dst) as z:
                self.assertEqual(z.read('artifact.bin'),src.read_bytes())
                manifest=json.loads(z.read('manifest.json'))
                self.assertEqual(manifest['format'], 'formlang-certified-v2')
                self.assertIn(f'--spec {spec}', manifest['replay'])
                self.assertEqual(manifest['sha256'], hashlib.sha256(src.read_bytes()).hexdigest())
                self.assertEqual(manifest['spec'], spec)
                self.assertIn('sources/FormLang/Experiments/RuntimeReleaseDemo.lean',z.namelist())
                witness=Path(d)/'Witness.lean'
                witness.write_bytes(z.read('Witness.lean'))
                subprocess.run(['lake','env','lean',witness],cwd=ROOT,check=True)
            src.write_bytes(b'\2\0')
            for key, proof in [(spec, 'fullCert'), (spec, 'alternateCert'), ('form-isa/kernel/real', 'cert')]:
                self.assertNotEqual(run(key, proof).returncode, 0)
                self.assertEqual(dst.read_bytes(), original)
            for extra in [[], [spec, DEMO+'.cert'], ['form-isa/kernel/real', DEMO+'.cert']]:
                proc = subprocess.run([ROOT/'scripts/build.sh', src, dst, *extra], capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertEqual(dst.read_bytes(), original)

if __name__ == '__main__':
    unittest.main(defaultTest='Publish')
