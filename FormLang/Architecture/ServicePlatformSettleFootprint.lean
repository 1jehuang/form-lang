import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformSettleFootprint
open Backend.X64 ServicePlatformSettleABI ServicePlatformSettleDecision

private theorem returnedOff {i op pc x y m n bit k} (s : State i x m)
    (r : Returned i op pc x y m n bit k) (a : Nat)
    (stack : a < slot i - 48 ∨ slot i + 8 ≤ a) (unch : Quota.Low.Unchanged i a) :
    y.m.mem a = x.m.mem a := by
  obtain ⟨v,run,_,rfl⟩ := r.path
  obtain ⟨_,_,_,_,post⟩ := run
  obtain ⟨sp,_,mem,_⟩ := ServicePlatformSettleEnter.pushed s pc
  change v.m.mem a = _
  rw [post.frame a _ unch,mem]
  · exact ite_eq_right (show a ≠ slot i by omega)
  · unfold Quota.Low.Outside; rw [sp]; omega

theorem off {m x t i z u v n f g} (p : ServicePlatformSettlePair.Pair m x t i z u v n f g)
    (a : Nat) (stack : a < slot i - 48 ∨ slot i + 8 ≤ a) (cur : a ≠ 0x4001e0)
    (unch : Quota.Low.Unchanged i a) :
    (ServicePlatformSettleReload.args (ServicePlatformSettleOuter.result i v)).m.mem a = x.m.mem a := by
  have finish := returnedOff p.first.state p.finish a stack unch
  have stale := returnedOff (ServicePlatformSettleChecks.ready p.finish.state) p.stale a stack unch
  exact stale.trans (finish.trans (p.first.off a cur))

#print axioms off
end FormLang.Architecture.ServicePlatformSettleFootprint
