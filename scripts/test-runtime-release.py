"""End-to-end release gate controls in a temporary, isolated fixture package."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ReleaseGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.repo = Path(temp.name)
        for file in ('lean-toolchain', 'FormLang/Runtime.lean', 'FormLang/RuntimeMemory.lean',
                     'scripts/check-runtime-release.py', 'form'):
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
