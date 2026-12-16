import FormLang.Sys.KResidentReviewAccepted
import FormLang.Sys.KResidentReviewPoint
import FormLang.Architecture.ServiceResidentGrantWatch

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review
open Sys.KServiceRecovery (Job price)

/-- A true review pays each predicted entry at its owner's recorded timestamp. -/
theorem checked_entry {h s m a t n e}
    (turn : Stream.step? h s (Exchange.data a) = some (.turn t))
    (ok : confirm? h s m a.data a.retained a.rows = some (n,true))
    (before : ∀ i, (view m i).account = bank s.accounts i) (mem : e ∈ t.entries) :
    ∃ (j : Job) (r : Rate.Row), j.f = e.frame ∧ e.post = j.after ∧
      e.charge = price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 ∧
      (e.response = .cancelled ↔ j.q.cancel = true) ∧
      view n e.frame.owner = ⟨e.post, some r⟩ ∧
      Rate.Step e.frame.owner (view m e.frame.owner) (.paid j r.updated true)
        (view n e.frame.owner) := by
  obtain ⟨b, changes, valid, body, _, rfl, _, applied⟩ := Review.round turn ok
  have submitted := valid.permutation.mem_iff.mp (List.mem_map_of_mem mem)
  have unique : (b.submitted.map Sys.KServiceSession.Frame.owner).Nodup := by
    rw [Batch.submitted, List.map_map]
    change (b.packets.map Prod.fst).Nodup
    rw [valid.ids]
    exact List.filter_sublist.nodup List.nodup_range
  obtain ⟨j, r, next, job, paid⟩ := debit_paid.mp (Review.apply_at applied unique submitted).2
  rw [before] at job
  have post := (posted valid body turn mem job).1
  obtain ⟨step, frame, charge, ticket, cancel⟩ := checked valid body turn mem job (credit.mpr paid)
  rw [← post] at next
  refine ⟨j, r, frame, post, charge, ticket, cancel, next, ?_⟩
  rw [next]
  rw [← before] at step
  exact step

#print axioms checked_entry
end FormLang.Architecture.ServiceResident.Grant
