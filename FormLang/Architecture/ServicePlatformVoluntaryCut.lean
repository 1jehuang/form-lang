import FormLang.Architecture.ServicePlatformVoluntaryPath
import FormLang.Architecture.ServicePlatformVoluntaryRefuse

namespace FormLang.Architecture.ServicePlatformVoluntaryCut
open Backend.X64
open ServicePlatformFrontSave (flags)
open ServicePlatformVoluntaryStep (Path)
open ServicePlatformVoluntaryRun (run prior)

/-- Any validation prefix preserves memory and all registers except RDX. -/
theorem frame {m s t n} (p : Path m s t n) :
    t.x.m.mem = s.x.m.mem ∧ (∀ j, j ≠ 2 → t.x.r j = s.x.r j) ∧
    t.x.df = s.x.df ∧ t.reads = s.reads ∧ t.log = s.log := by
  induction p with
  | refl => exact ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | @step s t op len n _ _ ih =>
    obtain ⟨mem, regs, df, reads, log⟩ := ih
    cases op <;> refine ⟨mem, fun j ne => (regs j ne).trans ?_, df, reads, log⟩ <;> try rfl
    exact (set_r s.x 2 (s.x.r 3) j).trans (ite_eq_right ne)

/-- Failed validation falls through TEST/JNE to the service call, before executing it. -/
theorem invalid {m} {x : XSt} (lsr : Nat → Nat) (txt : ServicePlatformYieldText.Text m)
    (zero : x.r 2 = 0)
    (bad : BootInterrupt.valid (x.m.mem (x.r RSP + 168) % 2^64)
      (x.m.mem (x.r RSP + 160) % 2^64) (x.m.mem (x.r RSP + 136) % 2^64) = false) :
    ∃ y n, n ≤ 12 ∧ run lsr m n ⟨x,0x1002b7,0,[]⟩ = some ⟨y,0x100302,0,[]⟩ ∧
      y.r 2 = 0 ∧ y.m.mem = x.m.mem := by
  obtain ⟨y, n, bound, p, z⟩ := ServicePlatformVoluntaryRefuse.invalid txt zero bad
  have branch : ServicePlatformResetStep.Path m ⟨y,0x1002fd,0,[]⟩
      ⟨flags y false true,0x100302,0,[]⟩ 2 := by
    obtain ⟨test, jne, _⟩ := ServicePlatformResetDecode.service txt
    refine .step test ?_
    change ServicePlatformResetStep.Path m
      ⟨flags y false (decide (y.r 2 % 2^64 = 0)),0x100300,0,[]⟩ _ 1
    rw [z]
    exact .step jne (.refl _)
  exact ⟨flags y false true, n + 2, Nat.add_le_add_right bound 2,
    ServicePlatformVoluntaryRun.trans (ServicePlatformVoluntaryPath.checks lsr p)
      (prior (ServicePlatformHandlerPart.setup lsr branch)), z, (frame p).1⟩

#print axioms frame
#print axioms invalid
end FormLang.Architecture.ServicePlatformVoluntaryCut
