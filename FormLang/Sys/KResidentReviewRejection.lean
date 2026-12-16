import FormLang.Sys.KResidentReviewDebit

namespace FormLang.Sys.KResident.Review
open KServiceSession (Frame)
open KServiceRecovery (Job)

theorem approved {s f u} (ok : debit? s f u = some true) :
    ∃ (j : Job) (r : Rate.Row), j.f = f ∧ u = ⟨j.after, some r⟩ ∧
      Rate.Step f.owner s (.paid j r.updated true) u := by
  cases s with | mk a b =>
    obtain ⟨j, r, rfl, job, charge⟩ := debit_paid.mp ok
    obtain ⟨rfl, rfl⟩ := Reservation.job_some (a := a) job
    exact ⟨j, r, rfl, rfl, .paid j charge true⟩

theorem ineligible {s f u} (ok : debit? s f u = some false) :
    KServiceRecovery.Refuse s.account f ∧ u = s := by
  obtain ⟨none, same⟩ := debit_denied.mp ok
  exact ⟨Reservation.job_none.mp none, same⟩

theorem no_free {s f u j bit} (ok : debit? s f u = some bit)
    (job : Reservation.job s.account f = some j) : bit = true ∧ u.account = j.after := by
  cases bit with
  | false => exact absurd (debit_denied.mp ok).1 (by simp [job])
  | true =>
    obtain ⟨k, r, rfl, found, _⟩ := debit_paid.mp ok
    obtain rfl := Option.some.inj (found.symm.trans job)
    exact ⟨rfl, rfl⟩

end FormLang.Sys.KResident.Review
