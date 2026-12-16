import FormLang.Architecture.ServiceResidentGrantCredit
import FormLang.Architecture.ServiceResidentGrantGate

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Project a predicted posting with exact credit to a paid resident step. -/
theorem checked {h s b data t e j} {bucket : Rate.Bucket} {r : Rate.Row}
    (ok : Batch.Valid h s b) (body : data = b.bytes)
    (out : Stream.step? h s data = some (.turn t)) (mem : e ∈ t.entries)
    (p : Reservation.job (bank s.accounts e.frame.owner) e.frame = some j)
    (paid : credited bucket r) :
    Rate.Step e.frame.owner ⟨bank s.accounts e.frame.owner, bucket⟩
      (.paid j r.updated true) ⟨e.post, some r⟩ ∧
    j.f = e.frame ∧ e.charge = price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 ∧
    (e.response = .cancelled ↔ j.q.cancel = true) := by
  obtain ⟨post, effects⟩ := posted ok body out mem p
  obtain ⟨step, frame⟩ := approval (s := ⟨bank s.accounts e.frame.owner, bucket⟩)
    (f := e.frame) (j := j) (a := e.post) (r := r) (review.mpr ⟨p, post, credit.mp paid⟩)
  exact ⟨step, frame, effects⟩

#print axioms checked
end FormLang.Architecture.ServiceResident.Grant
