import FormLang.Backend.X64Branch
import FormLang.Sys.KBootQuota

namespace FormLang.Backend.X64.Quota.StalePrice
open Isa Sys Sys.KAdmission Sys.KBootQuota
open Branch

private theorem pass (p q : Nat) {a b c : Stmt} {s : MSt}
    (h : (bill a s).1.regs 16 = 0) (cost : (bill a s).2 + 2 = p)
    (k : (bill b (bill a s).1).2 = q) :
    (bill (.seq a (.ifz 16 b c)) s).2 = p + q := by
  simp only [bill, h, ite_true, k, ← Nat.add_assoc, cost]

private theorem reject {a b : Stmt} {s : MSt}
    (h : (bill a s).1.regs 16 = 1) (cost : (bill a s).2 = 8) :
    (bill (.seq a (.ifz 16 b (.basic (.li 16 0)))) s).2 = 12 := by
  simp only [bill, h, cost, Nat.one_ne_zero, ite_false]
  rfl

/-- CUR and phase match in both directions. The stale epoch fails the fifth guard. -/
theorem price {m i} (held : Held m i 1 true)
    (cur : m (base + Kernel.CUR) = Kernel.rec (idOf i).val) (scratch : Mem) :
    (Branch.bill (gen (transition (idOf i) false .reserve))
      (args scratch (arena m) 0 (m (KBootQuota.saved i)))).2 = 48 := by
  have phase : m (base + slot (idOf i) false) = 0 := held.2.2.phase
  have epoch : m (base + (slot (idOf i) false + 1)) = 1 := held.2.2.epoch
  refine pass 11 37 ?_ (by cases i <;> rfl) ?_
  · change m (base + Kernel.CUR) - Kernel.rec (idOf i).val = 0
    rw [cur, Nat.sub_self]
  refine pass 7 30 ?_ rfl ?_
  · change Kernel.rec (idOf i).val - m (base + Kernel.CUR) = 0
    rw [cur, Nat.sub_self]
  refine pass 11 19 ?_ (by cases i <;> rfl) ?_
  · exact phase
  refine pass 7 12 ?_ rfl ?_
  · change 0 - m (base + slot (idOf i) false) = 0
    rw [phase]
  refine reject ?_ (by cases i <;> rfl)
  exact epoch

end FormLang.Backend.X64.Quota.StalePrice
