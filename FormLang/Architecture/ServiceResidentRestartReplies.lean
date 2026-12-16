import FormLang.Architecture.ServiceResidentGrantHistory
import FormLang.Architecture.ServiceResidentGrantSplit

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

def answer (j : Job) : Response := (Sys.KService.dispatch Sys.KInvoke.engine j.a j.q).1

theorem call (j : Job) : Sys.KTrace.Call j.a j.q (answer j, j.after) := by
  obtain ⟨out, actual⟩ := Sys.KTrace.Call.total j.a j.q
  unfold answer
  rw [← actual.refines, ← (j.ledger actual).1]
  exact actual

/-- Matching frames and the initial account determine replies on this principal's lane. -/
theorem replies {n s es m t i js} (p : History n s es m t) (c : Chain (s i) js)
    (wire : (owned i es).map Entry.frame = js.map Job.f) :
    (owned i es).map Entry.response = js.map answer := by
  induction p generalizing js with
  | nil =>
    cases js with
    | nil => rfl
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
          have balance := (j.ledger call).1
          have post : Sys.KTrace.update s j.q out.2 j.f.owner = j.after := by
            simp [Sys.KTrace.update, (Sys.KServiceSession.Frame.bounds j.decoded).1, balance]
          rw [post] at ih
          simp only [owned] at ih
          rw [ih rest tail]
          exact congrArg (fun r => r :: js.map answer) (congrArg Prod.fst call.refines)
    · simp only [owned, List.filter_cons, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true,
        ↓reduceIte] at wire ⊢
      have same : t i = s i := by
        cases step with
        | malformed => rfl
        | decoded ok _ => simp [Sys.KTrace.update, (Sys.KServiceSession.Frame.bounds ok).1, eq]
      rw [same] at ih
      exact ih c wire

#print axioms call
#print axioms replies
end FormLang.Architecture.ServiceResident.Grant.Restart
