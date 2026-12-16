import FormLang.Architecture.ServiceResidentGrantClamp

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate

/-- Review checks the full job, the exact account balance and the entire charged row. -/
theorem review {s f j a} {r : Row} :
    reserve s f r.updated = (some j, ⟨a, some r⟩) ↔
      Reservation.job s.account f = some j ∧ a = j.after ∧ charge? s.bucket r.updated = some r := by
  constructor
  · intro ok
    cases job : Reservation.job s.account f <;> cases paid : charge? s.bucket r.updated <;>
      simp [reserve, job, paid] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨job, rfl, paid⟩
    simp [reserve, job, paid]

/-- The projected paid step at the recorded time retains the submitted frame. -/
theorem approval {s f j a} {r : Row} (ok : reserve s f r.updated = (some j, ⟨a, some r⟩)) :
    Rate.Step f.owner s (.paid j r.updated true) ⟨a, some r⟩ ∧ j.f = f := by
  have step := Rate.submit s f r.updated
  rw [ok] at step
  exact ⟨step, (Reservation.job_some (review.mp ok).1).2⟩

end FormLang.Architecture.ServiceResident.Grant
