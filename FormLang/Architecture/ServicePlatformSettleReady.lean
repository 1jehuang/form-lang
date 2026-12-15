import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformSettleReady
open Backend.X64
open ServicePlatformSettleReload (args)
open ServicePlatformSettleOuter (result)

/-- Settlement preserves the dispatch ABI, not the entire staged CPU. -/
theorem ready {lsr m irq t j i y z u v n f g}
    (tr : ServicePlatformSettleStart.Trace lsr m irq t j i y)
    (p : ServicePlatformSettlePair.Pair m (ServicePlatformInitABI.back y) t i z u v n f g) :
    BootCallSite.Ready (args (result i v)) i false := by
  have orig := ServiceDispatch.ready tr.reset.incoming tr.reset.ready tr.reset.effect
  obtain ⟨job,df,stable⟩ := p.cpu
  refine ⟨job,?_,rfl,?_,df,fun w => stable.hit (orig.page w),stable.hit orig.cur,
    stable.hit orig.other,fun w => stable.hit (orig.dest w)⟩
  · change v.m.mem (v.r 3 + 16) = _
    rw [job,p.frame _ (by cases i <;> decide) (by cases i <;> decide),← tr.ready.job]
    exact orig.peer
  · rw [show (args (result i v)).r RSP = ServicePlatformSettleABI.slot i + 24 from rfl]
    cases i <;> decide

#print axioms ready
end FormLang.Architecture.ServicePlatformSettleReady
