import FormLang.Sys.KResidentRateHistory

namespace FormLang.Sys.KResident.Review
open KServiceSession (Frame)
open KServiceRecovery (Job)

/-- Only an unchanged preflight refusal is free. An eligible frame must
show a debit consistent with the timestamp in the settled row. -/
def debit? (s : Rate.Snapshot) (f : Frame) (u : Rate.Snapshot) : Option Bool :=
  match Reservation.job s.account f with
  | none => if u.account = s.account ∧ u.bucket = s.bucket then some false else none
  | some j =>
    match u.bucket with
    | none => none
    | some r =>
      if u.account = j.after ∧ Rate.charge? s.bucket r.updated = some r then some true
      else none

theorem debit_paid {s f u} : debit? s f u = some true ↔
    ∃ (j : Job) (r : Rate.Row), u = ⟨j.after, some r⟩ ∧
      Reservation.job s.account f = some j ∧ Rate.charge? s.bucket r.updated = some r := by
  rcases u with ⟨a, _ | r⟩ <;> cases h : Reservation.job s.account f <;>
    simp [debit?, h, and_assoc]
  constructor
  · exact fun ⟨ha, hr⟩ => ⟨_, ha, rfl, hr⟩
  · rintro ⟨_, ha, rfl, hr⟩
    exact ⟨ha, hr⟩

theorem debit_denied {s f u} : debit? s f u = some false ↔
    Reservation.job s.account f = none ∧ u = s := by
  cases s with | mk a b =>
    rcases u with ⟨c, _ | r⟩ <;> cases h : Reservation.job a f <;> simp [debit?, h]

end FormLang.Sys.KResident.Review
