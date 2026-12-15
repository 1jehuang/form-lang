import FormLang.Architecture.ServicePlatformYieldCache

namespace FormLang.Architecture.ServicePlatformExitEvidence
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

private theorem transfer (k u : XSt) (ctx : BootInterrupt.Context (ServiceExitGate.supervisor k u) false)
    (cr : k.m.cr3 = 0x103000) {x : XSt} (sp : x.r RSP = 0x10cfc8) (vec : x.m.mem 0x10cfc8 = 129)
    (cs : x.m.mem 0x10cfe0 = 0x23) (cur : x.m.mem 0x101128 = 0x109000)
    (root : x.m.mem 0x109008 = 0x103000) (other : x.m.mem 0x109010 = 0x113000)
    (md : BootTraceSample.Metadata x false staged) (ok : x.m.mem 0x107000 = 1)
    (v : x.m.mem 0x107008 = 42) :
    let y := {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    BootInterrupt.Incoming y false ∧ BootInterrupt.decision y false = false ∧
      ∀ ra, BootTraceSample.sample y ra = Receipt.exitFrame (BootReportHistory.address false)
        (ServiceCertificate.answer staged .a) := by
  intro y
  have h : BootInterrupt.Incoming y false := by
    refine ⟨⟨ctx.stackPage, ctx.jobs, ctx.resultPage⟩, sp, ?_, cur, root.trans cr.symm, other⟩
    change x.m.mem (x.r RSP + 24) = _
    rw [sp]
    exact cs
  have vector : y.m.mem (y.r RSP) = 129 := by
    change x.m.mem (x.r RSP) = _
    rw [sp, vec]
  refine ⟨h, ?_, ?_⟩
  · rw [BootInterrupt.decision, vector]
    rfl
  · intro ra
    rw [BootTraceSample.agreement h staged_receipt md ra, vector,
      show y.m.mem (BootTraceSample.physical false) = 1 from ok,
      show y.m.mem (BootTraceSample.physical false + 8) = 42 from v,
      Backend.X64StagedPolicy.staged_answers.1]
    rfl

theorem incoming {x : XSt} (sp : x.r RSP = 0x10cfc8) (vec : x.m.mem 0x10cfc8 = 129)
    (cs : x.m.mem 0x10cfe0 = 0x23) (cur : x.m.mem 0x101128 = 0x109000)
    (root : x.m.mem 0x109008 = 0x103000) (other : x.m.mem 0x109010 = 0x113000)
    (md : BootTraceSample.Metadata x false staged) (ok : x.m.mem 0x107000 = 1)
    (v : x.m.mem 0x107008 = 42) :
    let y := ServicePlatformYieldCache.project x
    BootInterrupt.Incoming y false ∧ BootInterrupt.decision y false = false ∧
      ∀ ra, BootTraceSample.sample y ra = Receipt.exitFrame (BootReportHistory.address false)
        (ServiceCertificate.answer staged .a) := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have ctx := BootExitContext.from_record (i := false) cert (BootExitContext.user staged false)
    (fun _ => rfl)
  have pages := staged_pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at pages
  have cr : ∀ b, (BootExitContext.kernel b false).m.cr3 = Sys.KBootPages.jobCR3 b .a := fun _ => rfl
  have a : Sys.KBootPages.jobCR3 staged .a = 0x103000 := pages.2 .a (by simp)
  exact transfer _ _ ctx.toContext ((cr staged).trans a) sp vec cs cur root other md ok v

end FormLang.Architecture.ServicePlatformExitEvidence
