import FormLang.Architecture.ServicePlatformSettleABI
import FormLang.Architecture.ServicePlatformSettleOuter
import FormLang.Architecture.ServicePlatformInitReset
import FormLang.Architecture.BootQuotaChain

namespace FormLang.Architecture.ServicePlatformSettleAccount
open Backend.X64 Sys.KBootQuota ServicePlatformSettleABI
open ServicePlatformInitReset (ledger)
open ServicePlatformSettleOuter (result)

private theorem rowView {i x n} (s : State i x n) (j : Bool) (k : Nat) (hk : k ≤ 6) :
    ledger (result i x) (addr j + k) = n (addr j + k) := by
  apply s.view
  right
  have bounds : 0xc0040 ≤ addr j ∧ addr j ≤ 0xc0040 + 7 := by cases j <;> decide
  omega

theorem final {i x n} (s : State i x n) (h : Held n i 1 true) :
    Held (ledger (result i x)) i 1 true ∧ BootQuotaChain.NoReplay (ledger (result i x)) i := by
  have same : Same i n (ledger (result i x)) := ⟨s.reservation, rowView s i⟩
  exact ⟨h.move same, BootQuotaChain.noReplay (h.move same)⟩

theorem peer {i x y n} (s : State i x n) (f : Frame i y x) (eq : Same (!i) (ledger y) n) :
    Same (!i) (ledger y) (ledger (result i x)) := by
  refine ⟨?_, fun k hk => (rowView s (!i) k hk).trans (eq.2 k hk)⟩
  exact f (8 * saved (!i)) (by cases i <;> decide) (by cases i <;> decide)

#print axioms final
#print axioms peer
end FormLang.Architecture.ServicePlatformSettleAccount
