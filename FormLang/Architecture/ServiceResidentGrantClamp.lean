import FormLang.Sys.KResidentRateHistory

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KResident.Rate

/-- Rechecking from the original bucket at the recorded time preserves the debit. -/
theorem reclock {b now r} (p : charge? b now = some r) : charge? b r.updated = some r := by
  have stamp := (charged_iff.mp p).1
  have same : refill b r.updated = refill b now := by
    rw [stamp]
    cases b with
    | none => simp [refill]
    | some old =>
      simp only [refill, Option.getD_some, Row.mk.injEq]
      constructor <;> omega
  simpa only [charge?, same] using p

/-- The successful resident projection can be checked without the original sample. -/
theorem settled {s f now j a r} (p : reserve s f now = (some j, ⟨a, some r⟩)) :
    reserve s f r.updated = (some j, ⟨a, some r⟩) := by
  cases job : Reservation.job s.account f <;> cases paid : charge? s.bucket now <;>
    simp [reserve, job, paid] at p
  obtain ⟨rfl, rfl, rfl⟩ := p
  simp [reserve, job, reclock paid]

end FormLang.Architecture.ServiceResident.Grant
