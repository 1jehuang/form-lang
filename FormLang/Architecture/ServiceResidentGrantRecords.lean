import FormLang.Architecture.ServiceResidentGrantMatch
import FormLang.Sys.KResidentIntakeAccount

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- A linked preflight job pays for its predicted resident entry. -/
theorem record {h s b e j} (v : Batch.Valid h s b) (mem : e ∈ (play s b).entries)
    (p : Reservation.job (bank s.accounts e.frame.owner) e.frame = some j) :
    e.post = j.after ∧ e.charge = price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 ∧
    (e.response = .cancelled ↔ j.q.cancel = true) := by
  obtain ⟨account, frame⟩ := Reservation.job_some p
  have dec := j.decoded
  rw [frame] at dec
  have dispatch := (v.account mem dec).1
  rw [(Sys.KServiceSession.Frame.bounds dec).1, ← account] at dispatch
  obtain ⟨out, actual⟩ := Sys.KTrace.Call.total j.a j.q
  have call : Sys.KTrace.Call j.a j.q (e.response, e.post) := by
    rw [dispatch, ← actual.refines]
    exact actual
  obtain ⟨post, bill, ticket⟩ := j.ledger call
  refine ⟨post, by simpa only [Entry.charge, dec] using bill, ticket, ?_⟩
  constructor
  · intro cancelled
    cases c : j.q.cancel with
    | true => rfl
    | false =>
      obtain ⟨_, _, t, _, _, _, _, _, receipt⟩ := j.executed call c
      change e.response = Sys.KInvoke.receipt t at receipt
      rw [cancelled] at receipt
      unfold Sys.KInvoke.receipt at receipt
      split at receipt <;> contradiction
  · intro c
    exact congrArg Prod.fst (j.cancelled call c)

#print axioms record
end FormLang.Architecture.ServiceResident.Grant
