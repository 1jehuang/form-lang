"""Native release gate controls. ReleaseGate contains frozen diagnostic tests only."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zipfile

from release_replay import replay_bundle

ROOT = Path(__file__).resolve().parents[1]


class NativeRelease(unittest.TestCase):
    ADD = 'form-isa/add-u64/v1'
    DOUBLE = 'form-isa/double-u64/v1'
    CERT = 'ReleaseAdd.addLiteral'
    SOURCE = 'P 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n'
    IMAGE = struct.pack('<4Q', 1, 2, 0, 1)

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='release controls ', dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.src = self.work / 'sum.form'
        self.raw = self.work / 'sum.bin'
        self.bundle = self.work / 'release.zip'
        self.src.write_text(self.SOURCE)
        self.raw.write_bytes(self.IMAGE)
        self.policy = json.loads((ROOT / 'config/runtime-policies.json').read_bytes())

    def invoke(self, cmd, ok=True, wrapper=False):
        before = self.bundle.read_bytes() if self.bundle.exists() else None
        # Only compatibility launchers need their interpreters on PATH.
        proc = subprocess.run(cmd, cwd=self.work if wrapper else ROOT,
                              env=None if wrapper else dict(os.environ, PATH='/nonexistent'),
                              capture_output=True, text=True, timeout=90)
        if not ok:
            after = self.bundle.read_bytes() if self.bundle.exists() else None
            self.assertEqual(after, before, str(cmd))
        self.assertEqual(proc.returncode, 0 if ok else 1, f'{cmd}: {proc.stdout}{proc.stderr}')
        return proc

    def inspect_archive(self, spec, cert, image, evidence=False):
        contract = self.policy[spec]
        digest = hashlib.sha256(image).hexdigest()
        self.assertIs(contract['runtime'], True)
        self.assertIn(f'{digest}  {cert}', contract['proofs'])
        with zipfile.ZipFile(self.bundle) as archive:
            self.assertIsNone(archive.testzip())
            self.assertEqual(archive.read('artifact.bin'), image)
            manifest = json.loads(archive.read('manifest.json'))
            self.assertEqual(manifest['format'], 'formlang-check-evidence-v2' if evidence
                             else 'formlang-form-certificate-v2')
            self.assertEqual(manifest['spec'], spec)
            self.assertEqual(manifest['certificate'], cert)
            self.assertEqual(manifest['contract'], contract)
            self.assertEqual(manifest['sha256'], digest)
            self.assertEqual(manifest['trusted_axioms'], [])
            self.assertEqual(manifest['checker_sha256'], hashlib.sha256((ROOT / 'form').read_bytes()).hexdigest())
            files = {'bootstrap/form.sha256', 'config/runtime-policies.json'}
            for entry in contract['inputs']:
                pin, module = entry.split()
                path = f'FormLang/{module}.form'
                self.assertEqual(hashlib.sha256(archive.read(path)).hexdigest(), pin)
                files.add(path)
            for path in files:
                self.assertEqual(archive.read(path), (ROOT / path).read_bytes())
            self.assertCountEqual(archive.namelist(), files | {'artifact.bin', 'manifest.json', 'FormLang/Witness.form'})
            witness = archive.read('FormLang/Witness.form').decode()
            arch = 'addArch' if spec == self.ADD else 'doubleArch'
            self.assertEqual(contract['architecture'], arch)
            self.assertIn(f'RReceipt {arch} RTrue sealedBytes', witness)
            self.assertIn(f'RImplements {arch} sealedBytes', witness)
            self.assertIn('sealedBytes by term ' + cert.split('.')[1], witness)

    def test_certified_build(self):
        for spec, cert, x, y in [(self.ADD, self.CERT, 0, 1),
                                 (self.ADD, 'ReleaseAdd.swapLiteral', 1, 0),
                                 (self.DOUBLE, 'ReleaseAdd.doubleLiteral', 0, 0)]:
            with self.subTest(cert=cert):
                image = struct.pack('<4Q', 1, 2, x, y)
                self.raw.write_bytes(image)
                args = ['--spec', spec, '--certificate', cert]
                self.bundle.unlink(missing_ok=True)
                self.invoke(['./form', '--publish', self.raw, self.bundle, *args])
                self.inspect_archive(spec, cert, image)
                replay_bundle(ROOT / 'form', self.bundle, self.work / cert, spec, cert, self.policy[spec])
                original = self.bundle.read_bytes()
                programs = [f'P 2 {x} {y}\ntheorem sum : out2 = in{x} + in{y} by affine\n']
                if cert == self.CERT:
                    programs.extend([(ROOT / 'examples/image.form').read_text(),
                                     self.SOURCE.replace('P 2 0 1', 'A 1 1 2 0 1')])
                for program in programs:
                    self.src.write_text(program)
                    self.bundle.unlink()
                    self.invoke(['./form', '--build', self.src, self.bundle, *args])
                    self.assertEqual(self.bundle.read_bytes(), original)
                # Digest alone selects between two certificates for add.
                self.bundle.unlink()
                self.invoke(['./form', '--check-release', self.raw, '--spec', spec, '--evidence', self.bundle])
                self.inspect_archive(spec, cert, image, evidence=True)

    def test_wrappers(self):
        self.invoke(['./form', '--publish', self.raw, self.bundle, '--spec', self.ADD, '--certificate', self.CERT])
        original = self.bundle.read_bytes()
        for cmd in ([ROOT / 'scripts/build.sh', self.src.name, self.bundle.name, self.ADD,
                     self.CERT, ROOT / 'bootstrap/native.elf'],
                    [ROOT / 'scripts/release-runtime.py', self.raw.name, self.bundle.name,
                     '--spec', self.ADD, '--certificate', self.CERT]):
            self.bundle.unlink()
            self.invoke(cmd, wrapper=True)
            self.assertEqual(self.bundle.read_bytes(), original)
            cmd[cmd.index(self.CERT)] = 'ReleaseAdd.swapLiteral'
            self.invoke(cmd, False, wrapper=True)

    def test_diagnostic_is_not_publication(self):
        # Even a successful legacy tool receipt only reports a diagnostic.
        # Simulate the tool protocol, without requiring an external prover.
        shim = self.work / 'lake'
        shim.write_text('#!/bin/sh\n[ "$1" = build ] && exit 0\n'
                        'echo "FormRuntimeWitness: exact bytes and axioms checked"\n')
        shim.chmod(0o700)
        args = [self.raw, '--policy', 'Fixture.task', '--certificate', 'Fixture.proof']
        for cmd in (['./form', '--check-runtime'], [sys.executable, 'scripts/check-runtime-release.py']):
            result = subprocess.run([*cmd, *args], cwd=ROOT, env={'PATH': str(self.work)},
                                    text=True, capture_output=True, check=True, timeout=60)
            self.assertIn('diagnostic only, not a release: sha256=' + hashlib.sha256(self.IMAGE).hexdigest(),
                          result.stdout)
            self.assertNotIn('certified', result.stdout.lower())
        self.invoke(['./form', '--publish', self.raw, self.bundle, '--spec', self.ADD,
                     '--certificate', 'Fixture.proof'], False)
        self.assertFalse(self.bundle.exists())

    def test_refusals(self):
        args = ['--spec', self.ADD, '--certificate', self.CERT]
        build = ['./form', '--build', self.src, self.bundle, *args]
        publish = ['./form', '--publish', self.raw, self.bundle, *args]
        check = ['./form', '--check-release', self.raw, '--spec', self.ADD, '--evidence', self.bundle]
        for cmd in (build, publish):
            self.invoke([*cmd, '--unverified'], False)
        self.bundle.write_bytes(b'previous release')
        prior = self.bundle.stat()
        # A source profile and another real registry selector are both
        # invalid here. Only --spec chooses the final-byte architecture.
        for cmd in (build, publish, check):
            for extra in (['--unverified'], ['--architecture', self.policy[self.DOUBLE]['architecture']],
                          ['--architecture', '2:' + '0' * 64 + ' A']):
                with self.subTest(mode=cmd[1], extra=extra):
                    result = self.invoke([*cmd, *extra], False)
                    self.assertIn('--spec KEY', result.stderr)
                    self.assertTrue(os.path.samestat(prior, self.bundle.stat()))
        for cmd in (build, publish):
            self.invoke([*cmd[:-1], 'ReleaseAdd.aSum'], False)
            self.invoke([*cmd[:4], '--spec', self.DOUBLE, '--certificate', self.CERT], False)
            self.invoke([*cmd[:4], '--spec', 'other/task', '--certificate', self.CERT], False)
        self.invoke([*build[:4], '--profile', self.ADD, '--certificate', self.CERT], False)
        seed = bytearray((ROOT / 'bootstrap/native.elf').read_bytes())
        seed[1] ^= 1
        wrong = self.work / 'wrong.elf'
        wrong.write_bytes(seed)
        self.invoke([*build, '--rv64-seed', wrong], False)
        self.invoke([*publish, '--rv64-seed', 'bootstrap/native.elf'], False)
        for theorem in ('', 'theorem unrelated : in0 = in0 by affine'):
            self.src.write_text('P 2 0 1\n' + theorem + '\n')
            self.invoke(build, False)
        self.src.write_text(self.SOURCE.replace('in0 + in1', 'in0 + in0'))
        self.assertIn('sum', self.invoke(build, False).stderr)
        self.src.write_text(self.SOURCE.replace('P 2 0 1', 'P 2 1 0'))
        self.raw.write_bytes(struct.pack('<4Q', 1, 2, 1, 0))
        for cmd in (build, publish):
            self.assertIn('unregistered certificate', self.invoke(cmd, False).stderr)
        # Correct sum but strictly dominated by a single record.
        self.src.write_text(self.SOURCE.replace('P 2 0 1', 'A 2 1 2 0 1 1 2 0 1'))
        self.invoke(['./form', '--kind', 'form', self.src, self.raw], False)
        self.invoke(['./form', '--kind', 'rows', self.src, self.raw])
        self.assertEqual(self.raw.read_bytes(), self.IMAGE * 2)
        for cmd in (build, publish, check):
            self.invoke(cmd, False)


class ReleaseGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(temp.cleanup)
        cls.repo = Path(temp.name)
        for file in ('lean-toolchain', 'FormLang/Runtime.lean', 'FormLang/RuntimeMemory.lean',
                     'FormLang/Experiments/ReleaseAdd.lean',
                     'scripts/check-runtime-release.py', 'form', 'bootstrap/native.elf',
                     'scripts/build.sh', 'scripts/release-runtime.py'):
            dest = cls.repo / file
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / file, dest)
        (cls.repo / 'lakefile.toml').write_text('name = "fixture"\n[[lean_lib]]\nname = "FormLang"\n')
        (cls.repo / 'FormLang/Fixture.lean').write_text('''import FormLang.Runtime
namespace FormLang.Fixture
open Runtime
-- Toy cost objective for a checker test only, not a target hardware spec.
def base : Spec := ⟨Bool, ⟨true⟩, fun a => a.length = 3, fun i a => if i then a.length else 2*a.length⟩
def otherSpec : Spec := ⟨Bool, ⟨true⟩, fun _ => True, fun _ _ => 0⟩
theorem singleWorld : Pointwise base [0,128,255] := by
  intro i
  change Bool at i
  refine ⟨rfl, ?_⟩
  intro other h
  change other.length = 3 at h
  change (if i then 3 else 2*3) ≤ (if i then other.length else 2*other.length)
  rw [h]; exact Nat.le_refl _
def hw : HardwareContract := ⟨Bool, fun _ => True, ⟨true,trivial⟩, fun _ => base⟩
-- The alternate three-byte program still returns the required result, but
-- attempts a read after its allocation has been freed.
def alternate : Artifact := [0,129,255]
def deadRead : Memory.Attempt :=
  ⟨⟨7, 0, 1, false, true, false, false, fun _ => True⟩, 7, 0, 1, 1, .read⟩
def accesses (_ : Bool) (a : Artifact) (e : Memory.Attempt) : Prop :=
  a = alternate ∧ e = deadRead
def ref : WorldView Unit where
  spec := base
  behaves := fun _ a => a.length = 3
  cost := fun _ a _ => a.length
  body := fun _ a _ => a.length
  glue := fun _ _ _ => 0
  boundaryOK := fun _ a => a.length = 3
  attempted := accesses
  addressLimit := 256
def p : ReleaseContract where
  toHardwareContract := hw
  Metric := Unit
  metricsNonempty := ⟨()⟩
  behaves := fun _ _ a => a.length = 3
  cost := fun _ _ a _ => a.length
  body := fun _ _ a _ => a.length
  glue := fun _ _ _ _ => 0
  boundaryOK := fun _ _ a => a.length = 3
  attempted := fun _ => accesses
  addressLimit := fun _ => 256
  runtimeMinimum := false
  reference := fun v => v = ref
-- Without runtime claims the release still needs every other obligation.
theorem good : Released p [0,128,255] where
  hardwareExact := by
    intro v
    exact ⟨fun h => ⟨true,trivial,h.symm⟩, fun ⟨_,_,h⟩ => h.symm⟩
  correct := by
    intro w _
    exact ⟨rfl, fun _ => rfl, fun _ _ seen =>
      False.elim ((by decide : ([0,128,255] : Artifact) ≠ alternate) seen.1)⟩
  pareto := by
    intro w hw i b hb _ _
    have h : b.length = 3 := hb.1
    change ¬ b.length < 3
    rw [h]; decide
  boundary := by intros; rfl
  accounted := by intros; rfl
  runtime := by intro h; cases h
  safetyFree := by
    intro w _ b hb
    have h : b.length = 3 := hb.1
    refine ⟨[0,128,255], ⟨rfl, fun _ => rfl, fun _ _ seen =>
      False.elim ((by decide : ([0,128,255] : Artifact) ≠ alternate) seen.1)⟩,
      fun _ _ => ?_, fun i => ?_⟩
    · change 3 ≤ b.length; omega
    · change Bool at i
      change (if i then 3 else 2*3) ≤ (if i then b.length else 2*b.length)
      rw [h]; exact Nat.le_refl _
theorem alternateFinal (w : p.World) : (p.spec w).correct alternate ∧
    ∀ i, p.behaves w i alternate := ⟨rfl, fun _ => rfl⟩
theorem noDeadRead : ¬ Released p alternate := by
  intro h
  have valid := (h.correct true trivial).2.2 true deadRead ⟨rfl,rfl⟩
  exact Bool.noConfusion valid.1
-- Deleting the sole attempt would make even the alternate artifact memory
-- safe in the model. The unchanged independent reference excludes that model.
def omitted : ReleaseContract := {p with attempted := fun _ _ _ _ => False}
theorem omittedSafe : omitted.MemorySafe true alternate := fun _ _ h => h.elim
theorem omittedNotExact : ¬ omitted.Exact := by
  intro exactModel
  obtain ⟨w, _, same⟩ := (exactModel ref).1 rfl
  let observes (v : WorldView Unit) : Prop := ∃ i, v.attempted i alternate deadRead
  have yes : observes ref := ⟨true,rfl,rfl⟩
  rw [← same] at yes
  exact yes.elim (fun _ seen => seen)
def q : ReleaseContract := {p with boundaryOK := fun _ _ _ => False}
def undercount : ReleaseContract := {p with glue := fun _ _ _ _ => 1}
theorem noBoundary : ¬ Released q [0,128,255] := fun h => h.boundary true trivial true
theorem noFreeGlue : ¬ Released undercount [0,128,255] := by
  intro h
  exact (by decide : ¬ 3 = 3 + 1) (h.accounted true trivial true ())
def missing : ReleaseContract := { p with reference := fun _ => True }
def invented : ReleaseContract := { p with reference := fun _ => False }
theorem noInvented : ¬ Released invented [0,128,255] := fun h =>
  (h.hardwareExact (invented.view true)).2 ⟨true,trivial,rfl⟩
theorem noMissing : ¬ Released missing [0,128,255] := by
  intro h
  let alien : WorldView Unit := {ref with boundaryOK := fun _ _ => False}
  obtain ⟨w,_,same⟩ := (h.hardwareExact alien).1 trivial
  let test (v : WorldView Unit) : Prop := ∀ i, v.boundaryOK i [0,128,255]
  have yes : test (missing.view w) := fun _ => rfl
  rw [same] at yes
  exact yes true
theorem one : Certificate (base.atCase true) [0,128,255] := singleWorld true
theorem old : Guaranteed hw [0,128,255] := fun _ _ => singleWorld
axiom hole : Released p [0,128,255]
theorem bad : Released p [0,128,255] := hole
theorem unfinished : Released p [0,128,255] := by sorry
end FormLang.Fixture
''')

    def test_diagnostic_receipt(self):
        work = self.repo
        candidate = work / 'receipt.bin'
        candidate.write_bytes(b'\x00\x80\xff')
        receipt = 'FormRuntimeWitness: exact bytes and axioms checked\n'
        # A zero exit is not a checked witness. These simulate interrupted or
        # wrong tools, not protection against a malicious trusted toolchain.
        shim = work / 'lake'
        shim.write_text('#!/bin/sh\n[ "$1" = build ] && exit 0\ncat > "$INPUT"\nprintf %s "$REPLY"\nexit "$STATUS"\n')
        shim.chmod(0o755)
        diagnostic = ['./form', '--check-runtime', candidate, '--policy', 'FormLang.Fixture.p',
                      '--certificate', 'FormLang.Fixture.good']
        stdin = work / 'stdin'
        for reply, status in [('', 0), (receipt.rstrip(), 0), ('other' + receipt, 0),
                              (receipt + 'extra\n', 0), (receipt, 1)]:
            env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}", INPUT=str(stdin),
                       REPLY=reply, STATUS=str(status))
            with self.subTest(receipt=reply, status=status):
                proc = subprocess.run(diagnostic, cwd=work, env=env, capture_output=True, text=True, timeout=60)
                self.assertEqual(proc.returncode, 1)
                self.assertIn('named certificate', proc.stderr)
                self.assertIn('runtimeGateChecked', stdin.read_text())
                stdin.unlink()
        # Capturing a receipt must not clip witnesses at the old 128 KiB limit.
        candidate.write_bytes(b'\xff' * 40000)
        proc = subprocess.run(diagnostic, cwd=work, env=env, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(stdin.read_bytes().count(b'255'), 40000)

    def check(self, ok, data=b'\x00\x80\xff', policy='p', cert='good'):
        file = self.repo / 'artifact.bin'
        file.write_bytes(data)
        proc = subprocess.run([sys.executable, self.repo / 'scripts/check-runtime-release.py', file,
                               '--policy', 'FormLang.Fixture.' + policy,
                               '--certificate', 'FormLang.Fixture.' + cert],
                              capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode == 0, ok, proc.stdout + proc.stderr)
        self.assertEqual(file.read_bytes(), data)

    def test_controls(self):
        self.check(True)
        for kwargs in [dict(data=b'\x00\x81\xff'), dict(data=b'\x00\x80\xff\x00'),
                       dict(policy='omitted'), dict(policy='q'), dict(policy='unknown'), dict(cert='absent'),
                       dict(policy='missing'), dict(policy='invented'), dict(policy='undercount'), dict(cert='old'), dict(cert='one'), dict(cert='singleWorld'), dict(cert='bad'), dict(cert='unfinished'), dict(policy='p\n#exit')]:
            with self.subTest(**kwargs):
                self.check(False, **kwargs)


if __name__ == '__main__':
    unittest.main(defaultTest='NativeRelease')
