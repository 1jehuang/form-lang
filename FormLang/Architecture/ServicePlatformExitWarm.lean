import FormLang.Architecture.ServicePlatformYieldCache

namespace FormLang.Architecture.ServicePlatformExitWarm
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

/-- Explicit low-identity cache projection, not dynamic cache heating by execution. -/
def irq (x : XSt) := BootExitSetup.cached (ServicePlatformYieldCache.project x)

private theorem pages (k x : XSt) (ctx : BootInterrupt.Context (BootExitSetup.cached k) false)
    (hits : BootExitToReset.DataHits (BootExitSetup.cached k) false)
    (md : BootTraceSample.Metadata x false staged) :
    let y := {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    BootInterrupt.Context (BootExitSetup.cached y) false ∧
    BootExitToReset.DataHits (BootExitSetup.cached y) false ∧ BootTraceSample.Metadata y false staged :=
  ⟨⟨ctx.stackPage, ctx.jobs, ctx.resultPage⟩, (fun n hn => hits n hn), md⟩

private theorem incoming {y : XSt} (h : BootInterrupt.Incoming y false)
    (c : BootInterrupt.Context (BootExitSetup.cached y) false) :
    BootInterrupt.Incoming (BootExitSetup.cached y) false :=
  ⟨c, h.sp, h.cs, h.active, h.cr3, h.peer⟩

private theorem transfer {x : XSt} (c : BootInterrupt.Context (BootExitSetup.cached x) false)
    (d : BootExitToReset.DataHits (BootExitSetup.cached x) false)
    (h : BootInterrupt.Incoming x false)
    (off : BootInterrupt.decision x false = false)
    (sample : ∀ ra, BootTraceSample.sample x ra =
      Receipt.exitFrame (BootReportHistory.address false) (ServiceCertificate.answer staged .a))
    (md : BootTraceSample.Metadata x false staged) :
    BootInterrupt.Incoming (BootExitSetup.cached x) false ∧ BootInterrupt.decision (BootExitSetup.cached x) false = false ∧
    (∀ ra, BootTraceSample.sample (BootExitSetup.cached x) ra = Receipt.exitFrame (BootReportHistory.address false)
      (ServiceCertificate.answer staged .a)) ∧ BootExitToReset.DataHits (BootExitSetup.cached x) false := by
  have inc : BootInterrupt.Incoming (BootExitSetup.cached x) false := incoming h c
  refine ⟨inc, off, ?_, d⟩
  intro ra
  exact (BootTraceSample.agreement inc staged_receipt md ra).trans
    ((BootTraceSample.agreement h staged_receipt md ra).symm.trans (sample ra))

theorem warm {x : XSt} (h : BootInterrupt.Incoming (ServicePlatformYieldCache.project x) false)
    (off : BootInterrupt.decision (ServicePlatformYieldCache.project x) false = false)
    (sample : ∀ ra, BootTraceSample.sample (ServicePlatformYieldCache.project x) ra =
      Receipt.exitFrame (BootReportHistory.address false) (ServiceCertificate.answer staged .a))
    (md : BootTraceSample.Metadata x false staged) :
    BootInterrupt.Incoming (irq x) false ∧ BootInterrupt.decision (irq x) false = false ∧
    (∀ ra, BootTraceSample.sample (irq x) ra = Receipt.exitFrame (BootReportHistory.address false)
      (ServiceCertificate.answer staged .a)) ∧ BootExitToReset.DataHits (irq x) false := by
  obtain ⟨ctx, hits⟩ := BootExitSetup.warm_context staged false
  obtain ⟨c, d, metadata⟩ := pages (BootExitContext.kernel staged false) x ctx hits md
  exact transfer c d h off sample metadata

end FormLang.Architecture.ServicePlatformExitWarm
