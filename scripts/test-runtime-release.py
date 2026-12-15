"""End-to-end release gate controls in a temporary, isolated fixture package."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]


class ReleaseGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(temp.cleanup)
        cls.repo = Path(temp.name)
        for file in ('lean-toolchain', 'FormLang/Runtime.lean', 'FormLang/RuntimeMemory.lean',
                     'scripts/check-runtime-release.py', 'form', 'bootstrap/native.elf',
                     'scripts/build.sh', 'scripts/release-runtime.py'):
            dest = cls.repo / file
            dest.parent.mkdir(exist_ok=True)
            shutil.copy2(ROOT / file, dest)
        (cls.repo / 'lakefile.toml').write_text('name = "fixture"\n[[lean_lib]]\nname = "FormLang"\n')
        (cls.repo / 'FormLang/Fixture.lean').write_text('''import FormLang.Runtime
namespace FormLang.Fixture
open Runtime
-- Toy cost objective for a checker test only, not a target hardware profile.
def base : Profile := ⟨Bool, ⟨true⟩, fun a => a.length = 3, fun i a => if i then a.length else 2*a.length⟩
def otherProfile : Profile := ⟨Bool, ⟨true⟩, fun _ => True, fun _ _ => 0⟩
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
  profile := base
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
theorem alternateFinal (w : p.World) : (p.profile w).correct alternate ∧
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

    def test_certified_build(self):
        # Never register a test policy in the real checkout. Reuse the exact
        # all-world proof above at the byte length of one four-word record.
        image = struct.pack('<4Q', 1, 2, 0, 1)
        source = 'P 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n'
        proof = (self.repo / 'FormLang/Fixture.lean').read_text().split('theorem alternateFinal')[0]
        proof = re.sub(r'\b3\b', str(len(image)), proof).replace('[0,128,255]', str(list(image)))
        module = self.repo / 'FormLang/BuildFixture.lean'
        module.write_text(proof.replace('FormLang.Fixture', 'FormLang.BuildFixture') +
                          'end FormLang.BuildFixture\n')
        profile, cert = 'form-isa/fixture', 'FormLang.BuildFixture.good'
        contract = dict(scope='test "only" { } \u03bb', metrics=['bytes'], assumptions=[],
                        runtime=False, policy='FormLang.BuildFixture.p')
        registry = self.repo / 'config/runtime-policies.json'
        registry.parent.mkdir(exist_ok=True)
        approved = json.dumps({'other/task': contract, profile: contract}, ensure_ascii=False)
        registry.write_text(approved)
        for args in (['init', '-q'], ['add', 'FormLang', 'lean-toolchain', 'config'],
                     ['-c', 'user.name=fixture', '-c', 'user.email=test@example.invalid',
                      'commit', '--no-gpg-sign', '-qm', 'Trusted fixture']):
            subprocess.run(['git', *args], cwd=self.repo, check=True)
        revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=self.repo, text=True).strip()
        work = self.repo / 'outside checkout root'
        work.mkdir()
        src, candidate, bundle = (work / name for name in ('sum.form', 'sum.bin', 'release.zip'))
        src.write_text(source)
        candidate.write_bytes(image)
        args = ['--profile', profile, '--certificate', cert]
        build = ['./form', '--build', src, bundle, *args]
        publish = ['./form', '--publish', candidate, bundle, *args]

        def run(cmd, ok, cwd=self.repo):
            proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=90)
            self.assertEqual(proc.returncode == 0, ok, proc.stdout + proc.stderr)
            if not ok:
                self.assertEqual(bundle.read_bytes(), original)
            return proc

        run(build, True)
        original = bundle.read_bytes()
        with zipfile.ZipFile(bundle) as archive:
            self.assertIsNone(archive.testzip())
            self.assertEqual(archive.read('artifact.bin'), image)
            self.assertEqual(archive.read('sources/FormLang/BuildFixture.lean'), module.read_bytes())
            self.assertEqual(len(archive.namelist()), 6)  # policy + certificate share one module
            manifest = json.loads(archive.read('manifest.json'))
            self.assertEqual(manifest['contract'], contract)
            self.assertEqual(manifest['git_revision'], revision)
            self.assertEqual(manifest['sha256'], hashlib.sha256(image).hexdigest())
            witness = work / 'Witness.lean'
            witness.write_bytes(archive.read('Witness.lean'))
        run(['lake', 'env', 'lean', witness], True)
        run(publish, True)
        self.assertEqual(bundle.read_bytes(), original)
        for cmd in (['../scripts/build.sh', src.name, bundle.name, profile, cert, '../bootstrap/native.elf'],
                    ['../scripts/release-runtime.py', candidate.name, bundle.name, *args]):
            bundle.unlink()
            run(cmd, True, work)
            self.assertEqual(bundle.read_bytes(), original)

        seed = bytearray((self.repo / 'bootstrap/native.elf').read_bytes())
        seed[1] ^= 1  # outside the interpreted payload, inside the required pin
        (work / 'wrong.elf').write_bytes(seed)
        run([*build, '--rv64-seed', work / 'wrong.elf'], False)
        run([*publish, '--rv64-seed', 'bootstrap/native.elf'], False)
        run([*build[:-1], 'FormLang.BuildFixture.singleWorld'], False)
        run(['./form', '--build', src, bundle, '--profile', 'other/task', '--certificate', cert], False)
        src.write_text(source.replace('in0 + in1', 'in0 + in0'))
        self.assertIn('sum', run(build, False).stderr)
        src.write_text(source.replace('P 2 0 1', 'P 2 1 0'))  # valid proof, different bytes
        run(build, False)
        src.write_text(source)

        for bad in (approved + 'x', approved[:-1], approved.replace('false', 'null'),
                    approved.replace('false', 'truee'), approved.replace('"bytes"', '1'),
                    approved.replace('"scope"', '"unknown"'), approved.replace('"scope"', '"metrics"'),
                    approved.replace('"policy"', '"policy":"x", "policy"'),
                    approved.replace('BuildFixture.p', r'BuildFixture.\u0070'),
                    approved.replace('BuildFixture.p', 'BuildFixture.p;'),
                    approved.replace('other/task', profile),
                    '{"other/task":' + json.dumps(contract) + ',' + approved[1:]):
            with self.subTest(registry=bad):
                registry.write_text(bad)
                run(build, False)
        registry.write_bytes(approved.encode().replace('λ'.encode(), b'\xc0\x80'))
        run(build, False)
        registry.write_text(approved)
        module.write_text(module.read_text() + '\n-- changed after commit\n')
        self.assertIn('Git commit', run(build, False).stderr)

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
    unittest.main()
