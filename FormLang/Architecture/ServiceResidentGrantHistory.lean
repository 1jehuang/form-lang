import FormLang.Architecture.ServiceResidentGrantChain

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Consecutive approvals determine every ledger row on the projected lane. -/
theorem match_lane {n s es m t i js} (p : History n s es m t) (c : Chain (s i) js)
    (wire : (owned i es).map Entry.frame = js.map Job.f) : Matched (s i) (owned i es) js := by
  induction p generalizing js with
  | nil =>
    cases js with
    | nil => exact .nil _
    | cons => contradiction
  | @cons n s f r t es m u step _ ih =>
    by_cases eq : i = f.owner
    · subst i
      simp only [owned, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons] at wire ⊢
      generalize before : s f.owner = a at c
      cases c with
      | nil => contradiction
      | @cons j js rest =>
        obtain ⟨packet, tail⟩ := List.cons.inj wire
        subst f
        cases step with
        | malformed bad => rw [j.decoded] at bad; contradiction
        | @decoded q out ok call =>
          obtain rfl := Option.some.inj (ok.symm.trans j.decoded)
          rw [(Sys.KServiceSession.Frame.bounds j.decoded).1, before] at call
          obtain ⟨balance, bill, spent⟩ := j.ledger call
          have post : Sys.KTrace.update s j.q out.2 j.f.owner = j.after := by
            simp [Sys.KTrace.update, (Sys.KServiceSession.Frame.bounds j.decoded).1, balance]
          rw [post] at ih
          exact .cons rfl rfl post (by simpa [Entry.charge, j.decoded] using bill)
            spent (ih rest tail)
    · simp only [owned, List.filter_cons, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true,
        ↓reduceIte] at wire ⊢
      have same : t i = s i := by
        cases step with
        | malformed => rfl
        | decoded ok _ => simp [Sys.KTrace.update, (Sys.KServiceSession.Frame.bounds ok).1, eq]
      rw [same] at ih
      exact ih c wire

#print axioms match_lane
end FormLang.Architecture.ServiceResident.Grant
