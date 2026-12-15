import FormLang.Architecture.ServicePlatformExitSample
import FormLang.Architecture.ServicePlatformShimReturn

namespace FormLang.Architecture.ServicePlatformSettleEvent

theorem words {i u y m gf a}
    (normal : ServicePlatformExitDelivery.Normal u (ServicePlatformShimReturn.publish y) m gf a i)
    (small : ∀ r ∈ [5,8,9,12], y.r r < 2^64) :
    ∀ r ∈ [5,8,9,12],
      (ServicePlatformExitWarm.irqAt i (a.kernel (ServicePlatformShimReturn.publish y))).r r < 2^64 := by
  intro r hr
  change (a.kernel (ServicePlatformShimReturn.publish y)).m.reg r < _
  rw [normal.regs]
  have h := small r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact h

end FormLang.Architecture.ServicePlatformSettleEvent
