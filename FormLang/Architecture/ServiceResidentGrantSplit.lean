import FormLang.Architecture.ServiceResidentGrantMatch

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Every issued prefix matches a prefix of the same job stream. -/
theorem Matched.cut {a es more js} (h : Matched a (es ++ more) js) :
    ∃ done rest, js = done ++ rest ∧ Matched a es done := by
  induction es generalizing a js with
  | nil => exact ⟨[], js, rfl, .nil a⟩
  | cons e es ih =>
    cases h with
    | cons before packet balance bill spent tail =>
      obtain ⟨done, rest, rfl, pre⟩ := ih tail
      exact ⟨_ :: done, rest, rfl, .cons before packet balance bill spent pre⟩

theorem Matched.length {a es js} (h : Matched a es js) : es.length = js.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

#print axioms Matched.cut
#print axioms Matched.length
end FormLang.Architecture.ServiceResident.Grant
