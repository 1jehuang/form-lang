import FormLang.Architecture.ServiceResidentGrantDenied

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KResident.Rate

/-- Exact resident credit after one debit at the recorded timestamp. -/
def credited (b : Bucket) (r : Row) : Prop :=
  let old := b.getD ⟨r.updated, capacity⟩
  old.updated ≤ r.updated ∧
    r.credit + period = min capacity (old.credit + (r.updated - old.updated).toNat)

theorem credit {b r} : credited b r ↔ charge? b r.updated = some r := by
  rw [charged_iff]
  simp only [credited, refill]
  omega

theorem bounded {b r} (p : credited b r) : r.credit ≤ (burst - 1) * period := by
  have cap : r.credit + period ≤ capacity := by rw [p.2]; exact Nat.min_le_left _ _
  exact Nat.le_of_add_le_add_right cap

end FormLang.Architecture.ServiceResident.Grant
