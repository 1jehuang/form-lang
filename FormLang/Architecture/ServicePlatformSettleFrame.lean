import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformSettleFrame
open ServicePlatformSettleReload (args)
open ServicePlatformSettleOuter (result)
open ServicePlatformSettleABI (slot)

variable {lsr m irq t j i y z u v n f g}
    (tr : ServicePlatformSettleStart.Trace lsr m irq t j i y)
    (p : ServicePlatformSettlePair.Pair m (ServicePlatformInitABI.back y) t i z u v n f g)
include tr p

-- Keep the same trace-indexed interface as clear and peer, though the pair suffices here.
set_option linter.unusedSectionVars false in
theorem kept (a : Nat) (lo : a < 0x400000) (off : a < slot i - 48 ∨ slot i + 8 ≤ a) :
    (args (result i v)).m.mem a = y.m.mem a :=
  p.frame a lo off

theorem clear (k : Nat) (hk : k < 1024) :
    (args (result i v)).m.mem (8*Sys.KBootQuota.data i + 8*k) = 0 := by
  have bounds : 8*Sys.KBootQuota.data i + 8*1024 ≤ 0x400000 ∧
      (8*Sys.KBootQuota.data i + 8*1024 ≤ slot i - 48 ∨ slot i + 8 ≤ 8*Sys.KBootQuota.data i) :=
    by cases i <;> decide
  exact (kept tr p (8*Sys.KBootQuota.data i + 8*k) (by omega) (by omega)).trans (tr.ready.clear k hk)

theorem peer : (args (result i v)).m.mem (BootPair.token (!i)) = y.m.mem (BootPair.token (!i)) :=
  kept tr p _ (by cases i <;> decide) (by cases i <;> decide)

#print axioms kept
#print axioms clear
#print axioms peer
end FormLang.Architecture.ServicePlatformSettleFrame
