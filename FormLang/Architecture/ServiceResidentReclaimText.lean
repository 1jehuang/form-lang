import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

theorem attached {m} (c : Code m) : Text m := by
  have ok := ServiceResidentReset.resident_check
  simp only [ServiceResidentReset.check, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨?_, ?_⟩
  · rw [c _ _ (by decide) (by decide), ← ok.1.2]
  · rw [c _ _ (by decide) (by decide), ← ok.2]

/-- The first three bytes of the aligned word precede the wrapper, but
`Prime.image` reads the first instruction from this word too. -/
theorem Text.keep {m m' : Prime.Mem} (t : Text m)
    (same : ∀ a, 0x11e710 ≤ a → a < 0x11e784 → m' a = m a) : Text m' := by
  refine ⟨Eq.trans ?_ t.caller, Eq.trans ?_ t.loop⟩
  all_goals
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [same _ (by omega) (by omega)]

theorem Text.write {m a v} (t : Text m) (lt : a < 0x11e710) : Text (X86.upd m a v) := by
  apply t.keep
  intro p lo _
  exact ite_eq_right (by omega)

#print axioms attached
#print axioms Text.keep
#print axioms Text.write
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
