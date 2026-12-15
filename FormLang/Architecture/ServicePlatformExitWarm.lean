import FormLang.Architecture.ServicePlatformYieldCache

namespace FormLang.Architecture.ServicePlatformExitWarm
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

/-- Explicit low-identity cache projection, not dynamic cache heating by execution. -/
def irqAt (i : Bool) (x : XSt) := BootExitSetup.cached (ServicePlatformYieldCache.projectAt i x)

def irq (x : XSt) := BootExitSetup.cached (ServicePlatformYieldCache.project x)

private theorem pages (i : Bool) (k x : XSt) (ctx : BootInterrupt.Context (BootExitSetup.cached k) i)
    (hits : BootExitToReset.DataHits (BootExitSetup.cached k) i)
    (md : BootTraceSample.Metadata x i staged) :
    let y := {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    BootInterrupt.Context (BootExitSetup.cached y) i ∧
    BootExitToReset.DataHits (BootExitSetup.cached y) i ∧ BootTraceSample.Metadata y i staged :=
  ⟨⟨ctx.stackPage, ctx.jobs, ctx.resultPage⟩, (fun n hn => hits n hn), md⟩

private theorem incoming {i : Bool} {y : XSt} (h : BootInterrupt.Incoming y i)
    (c : BootInterrupt.Context (BootExitSetup.cached y) i) :
    BootInterrupt.Incoming (BootExitSetup.cached y) i :=
  ⟨c, h.sp, h.cs, h.active, h.cr3, h.peer⟩

private theorem transfer {i : Bool} {x : XSt} (c : BootInterrupt.Context (BootExitSetup.cached x) i)
    (d : BootExitToReset.DataHits (BootExitSetup.cached x) i)
    (h : BootInterrupt.Incoming x i)
    (off : BootInterrupt.decision x i = false)
    (sample : ∀ ra, BootTraceSample.sample x ra =
      Receipt.exitFrame (BootReportHistory.address i) (ServiceCertificate.answer staged (ServiceHandoff.jobId i)))
    (md : BootTraceSample.Metadata x i staged) :
    BootInterrupt.Incoming (BootExitSetup.cached x) i ∧ BootInterrupt.decision (BootExitSetup.cached x) i = false ∧
    (∀ ra, BootTraceSample.sample (BootExitSetup.cached x) ra = Receipt.exitFrame (BootReportHistory.address i)
      (ServiceCertificate.answer staged (ServiceHandoff.jobId i))) ∧ BootExitToReset.DataHits (BootExitSetup.cached x) i := by
  have inc : BootInterrupt.Incoming (BootExitSetup.cached x) i := incoming h c
  refine ⟨inc, off, ?_, d⟩
  intro ra
  exact (BootTraceSample.agreement inc staged_receipt md ra).trans
    ((BootTraceSample.agreement h staged_receipt md ra).symm.trans (sample ra))

theorem warm_at (i : Bool) {x : XSt} (h : BootInterrupt.Incoming (ServicePlatformYieldCache.projectAt i x) i)
    (off : BootInterrupt.decision (ServicePlatformYieldCache.projectAt i x) i = false)
    (sample : ∀ ra, BootTraceSample.sample (ServicePlatformYieldCache.projectAt i x) ra =
      Receipt.exitFrame (BootReportHistory.address i) (ServiceCertificate.answer staged (ServiceHandoff.jobId i)))
    (md : BootTraceSample.Metadata x i staged) :
    BootInterrupt.Incoming (irqAt i x) i ∧ BootInterrupt.decision (irqAt i x) i = false ∧
    (∀ ra, BootTraceSample.sample (irqAt i x) ra = Receipt.exitFrame (BootReportHistory.address i)
      (ServiceCertificate.answer staged (ServiceHandoff.jobId i))) ∧ BootExitToReset.DataHits (irqAt i x) i := by
  obtain ⟨ctx, hits⟩ := BootExitSetup.warm_context staged i
  obtain ⟨c, d, metadata⟩ := pages i (BootExitContext.kernel staged i) x ctx hits md
  exact transfer c d h off sample metadata

theorem warm {x : XSt} (h : BootInterrupt.Incoming (ServicePlatformYieldCache.project x) false)
    (off : BootInterrupt.decision (ServicePlatformYieldCache.project x) false = false)
    (sample : ∀ ra, BootTraceSample.sample (ServicePlatformYieldCache.project x) ra =
      Receipt.exitFrame (BootReportHistory.address false) (ServiceCertificate.answer staged .a))
    (md : BootTraceSample.Metadata x false staged) :
    BootInterrupt.Incoming (irq x) false ∧ BootInterrupt.decision (irq x) false = false ∧
    (∀ ra, BootTraceSample.sample (irq x) ra = Receipt.exitFrame (BootReportHistory.address false)
      (ServiceCertificate.answer staged .a)) ∧ BootExitToReset.DataHits (irq x) false :=
  warm_at false h off sample md

end FormLang.Architecture.ServicePlatformExitWarm
