import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages

private theorem controls {t : Tenant} {x z : XSt} {m : Bytes} (h : ServicePlatformShimLive.Live x m t)
    (eq : z = ServicePlatformShimABI.resultAt t x m) :
    z.m.cr3 = root t * 4096 ∧ z.m.cpl = 3 ∧ z.m.pkru = 0 := by
  subst z
  exact ⟨h.root, h.cpl, h.pk⟩

theorem live_at {t : Tenant} {out m z q}
    (h : ServicePlatformShimLive.Live (ServicePlatformShimWarm.userAt t out m) m t)
    (trace : ServicePlatformShimTrace.Trace out m z t)
    (text : ServicePlatformInvokeText.Text (ServicePlatformShimLive.postAt t m))
    (e : Guest.Low.Wrapper.Entry staged t q z)
    (words : z.m.mem = word (ServicePlatformShimLive.postAt t m)) :
    ServicePlatformInvokeStep.Live z (ServicePlatformShimLive.postAt t m) t := by
  have eq := (ServicePlatformShimCuts.unique trace.steps (ServicePlatformShimTrace.path_at t h).2.1).2.1
  have ctl := controls h eq
  exact ⟨trace.tables, ServicePlatformInvokeMarks.initial_at t h.fixed, text,
    ctl.1, ctl.2.1, ctl.2.2, e.stack, fun a _ => congrFun words.symm a⟩

/-- The deterministic shim trace supplies the control state at wrapper entry. -/
theorem live {ram x scratch gf retire B lsr o e w q d v out z} {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (text : ServicePlatformInvokeText.Text (ServicePlatformShim.memory v)) :
    ServicePlatformInvokeStep.Live z (ServicePlatformShim.memory v) := by
  have h := ServicePlatformShimLive.start c.resumed c.pages
  exact live_at h c.trace text c.entry c.words

#print axioms live_at
#print axioms live
end FormLang.Architecture.ServicePlatformInvokeEntry
