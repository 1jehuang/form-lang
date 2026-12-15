import FormLang.Architecture.ServicePlatformSettlePair
import FormLang.Architecture.ServicePlatformSettleDispatchEffect

namespace FormLang.Architecture.ServicePlatformSettleDispatchLedger
open Backend.X64
open ServicePlatformInitReset (ledger)

def Frame (i : Bool) (x y : XSt) := ∀ a,
    (a < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ a) →
    a ≠ BootPair.token i → a ≠ 0x101130 → y.m.mem a = x.m.mem a

variable {i : Bool} {x y : XSt}

theorem rows (fr : Frame i x y) (j : Bool) : Sys.KBootQuota.Same j (ledger x) (ledger y) := by
  constructor
  · unfold ledger
    apply fr <;> cases i <;> cases j <;> decide
  · intro k _
    have top : BootWrapped.stack i + 8 ≤ 0x400000 := by cases i <;> decide
    have tok : BootPair.token i < 0x400000 := by cases i <;> decide
    have base : 0x400000 ≤ 8 * Sys.KBootQuota.addr j := by cases j <;> decide
    unfold ledger
    apply fr <;> omega

theorem data (fr : Frame i x y) (j : Bool) (k : Nat) (hk : k < 1024) :
    y.m.mem (8 * Sys.KBootQuota.data j + 8*k) = x.m.mem (8 * Sys.KBootQuota.data j + 8*k) := by
  have sep : 8 * Sys.KBootQuota.data j + 8192 ≤ BootPair.token i ∨
      BootWrapped.stack i + 8 ≤ 8 * Sys.KBootQuota.data j := by cases i <;> cases j <;> decide
  have lo : 0x101130 < 8 * Sys.KBootQuota.data j := by cases j <;> decide
  have sp : BootPair.token i + 48 ≤ BootWrapped.stack i := by cases i <;> decide
  apply fr <;> omega

theorem peer (fr : Frame i x y) : y.m.mem (BootPair.token (!i)) = x.m.mem (BootPair.token (!i)) := by
  apply fr <;> cases i <;> decide

end FormLang.Architecture.ServicePlatformSettleDispatchLedger
