import FormLang.Architecture.ServiceResidentGrantHistory

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job)

private theorem Chain.left {a done rest} (c : Chain a (done ++ rest)) : Chain a done := by
  induction done generalizing a with
  | nil => exact .nil _
  | cons j js ih =>
    cases c with
    | cons tail => exact .cons (ih tail)

/-- The resident lane matches a chronological prefix, leaving the suffix unconstrained by the history. -/
theorem covered {n s es m t i js} (p : History n s es m t) (c : Chain (s i) js)
    (wire : ∃ tail, js.map Job.f = (owned i es).map Entry.frame ++ tail) :
    ∃ done rest, js = done ++ rest ∧ Matched (s i) (owned i es) done := by
  obtain ⟨_, eq⟩ := wire
  obtain ⟨done, rest, rfl, frames, _⟩ := List.map_eq_append_iff.mp eq
  exact ⟨done, rest, rfl, match_lane p c.left frames.symm⟩

#print axioms covered
end FormLang.Architecture.ServiceResident.Grant
