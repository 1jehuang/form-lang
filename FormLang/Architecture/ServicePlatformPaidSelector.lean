import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformPaidSelector
open Sys.KBootQuota Backend.X64.Quota.Low
open ServicePlatformInitReset (ledger)

variable {m x t i z u v n f g} (p : ServicePlatformSettlePair.Pair m x t i z u v n f g)
include p

omit p in
private theorem beforeRow (i : Bool) : base + Sys.Kernel.CUR < addr i := by
  cases i <;> decide

/-- CUR lies above the stack and below the mutable row fields. -/
theorem cur : n (base + Sys.Kernel.CUR) = Sys.Kernel.rec (idOf i).val := by
  obtain ⟨_,⟨_,_,_,_,post⟩,_,_⟩ := p.finish.path
  have ent := p.finish.entry
  have acc : Account (base + Sys.Kernel.CUR) := .inl rfl
  have off : Unchanged i (8 * (base + Sys.Kernel.CUR)) := by
    intro k _ _
    have := beforeRow i
    omega
  rw [← post.view _ acc, post.frame _ (.inr (Nat.le_trans (Nat.le_of_lt ent.stack.2) (by decide))) off,
    ent.view _ acc]
  simp [select, Isa.upd]

/-- Selecting the job keeps its outstanding reservation and saved charge. -/
theorem initial : Held (select (ledger x) i) i 1 false := by
  apply p.start.paid.move
  constructor
  · have ne : saved i ≠ base + Sys.Kernel.CUR := by cases i <;> decide
    simp [select, Isa.upd, ne]
  · intro k _
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (beforeRow i) (Nat.le_add_right _ k))
    simp [select, Isa.upd, ne]

#print axioms cur
#print axioms initial
end FormLang.Architecture.ServicePlatformPaidSelector
