import FormLang.Architecture.PairedProcedures

namespace FormLang.Architecture.ServiceLane
open Sys.KAdmission

/-- Embed lanes in the admission table without renumbering them. -/
def index {n : Nat} (cap : n ≤ 65536) (i : Fin n) : Sys.KAdmission.Tenant :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt cap⟩

theorem distinct {n : Nat} (cap : n ≤ 65536) {i j : Fin n} (ne : i ≠ j) :
    index cap i ≠ index cap j := by
  intro h
  have eq := congrArg Fin.val h
  exact ne (Fin.ext eq)

theorem paired (b : Bool) :
    index (n := 2) (by decide) (if b then 1 else 0) = PairedProcedures.tenant b := by
  cases b <;> rfl

/-- The entire seven-word admission rows of distinct lanes are disjoint. -/
theorem rows_disjoint {n : Nat} (cap : n ≤ 65536) {i j : Fin n} (ne : i ≠ j) :
    row (index cap i) + 7 ≤ row (index cap j) ∨
    row (index cap j) + 7 ≤ row (index cap i) := by
  simp only [row, index]
  omega

end FormLang.Architecture.ServiceLane
