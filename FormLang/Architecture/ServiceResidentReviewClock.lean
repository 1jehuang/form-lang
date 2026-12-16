import FormLang.Sys.KResidentReviewDebit
import FormLang.Architecture.ServiceResidentGrantDenied

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review

/-- Review needs only the recorded time, even when the sample was clamped. -/
theorem observed {s f now j u} (ok : Rate.reserve s f now = (some j, u)) :
    debit? s f u = some true := by
  rcases u with ⟨a, _ | r⟩
  · unfold Rate.reserve at ok
    split at ok
    · cases ok
    · split at ok <;> cases ok
  obtain ⟨job, rfl, paid⟩ := review.mp (settled ok)
  exact debit_paid.mpr ⟨j, r, rfl, job, paid⟩

/-- With the same settled bucket, a paid review fixes the account as well. -/
theorem immutable {s f now j u} {v : Rate.Snapshot} (ok : Rate.reserve s f now = (some j, u))
    (same : v.bucket = u.bucket) (check : debit? s f v = some true) : v = u := by
  obtain ⟨k, r, rfl, job, _⟩ := debit_paid.mp (observed ok)
  obtain ⟨l, t, rfl, other, _⟩ := debit_paid.mp check
  have eq := Option.some.inj (other.symm.trans job)
  have rows : t = r := Option.some.inj same
  rw [eq, rows]

theorem short_credit {s : Rate.Snapshot} {f : Sys.KServiceSession.Frame} {r : Rate.Row}
    {u : Rate.Snapshot} (low : Rate.charge? s.bucket r.updated = none)
    (row : u.bucket = some r) : debit? s f u ≠ some true := by
  intro check
  obtain ⟨j, t, rfl, _, paid⟩ := debit_paid.mp check
  have eq : t = r := Option.some.inj row
  rw [eq, low] at paid
  contradiction

end FormLang.Architecture.ServiceResident.Grant
