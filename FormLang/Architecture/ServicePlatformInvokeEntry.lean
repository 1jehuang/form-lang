import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages

private theorem controls {x z : XSt} {m : Bytes} (h : ServicePlatformShimLive.Live x m)
    (eq : z = ServicePlatformShimABI.result x m) :
    z.m.cr3 = root .a * 4096 ∧ z.m.cpl = 3 ∧ z.m.pkru = 0 := by
  subst z
  exact ⟨h.root, h.cpl, h.pk⟩

/-- The deterministic shim trace supplies the control state at wrapper entry. -/
theorem live {ram x scratch gf retire B lsr o e w q d v out z} {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (text : ServicePlatformInvokeText.Text (ServicePlatformShim.memory v)) :
    ServicePlatformInvokeStep.Live z (ServicePlatformShim.memory v) := by
  have h := ServicePlatformShimLive.start c.resumed c.pages
  have eq := (ServicePlatformShimCuts.unique c.trace.steps (ServicePlatformShimTrace.path h).2.1).2.1
  have ctl := controls h eq
  exact ⟨c.trace.tables, ServicePlatformInvokeMarks.initial h.fixed, text,
    ctl.1, ctl.2.1, ctl.2.2, c.entry.stack, fun a _ => congrFun c.words.symm a⟩

#print axioms live
end FormLang.Architecture.ServicePlatformInvokeEntry
