import FormLang.Architecture.ServicePlatformShimReturn
import FormLang.Architecture.ServicePlatformYieldCache

namespace FormLang.Architecture.ServicePlatformExitEvidence
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

private theorem transfer (i : Bool) (k u : XSt) (ctx : BootInterrupt.Context (ServiceExitGate.supervisor k u) i)
    (cr : k.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)
    {x : XSt} (sp : x.r RSP = BootInterrupt.frame i + 120)
    (vec : x.m.mem (BootInterrupt.frame i + 120) = 129)
    (cs : x.m.mem (BootInterrupt.frame i + 144) = 0x23) (cur : x.m.mem 0x101128 = BootPair.token i)
    (root : x.m.mem (BootPair.token i + 8) = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)
    (other : x.m.mem (BootPair.token i + 16) = BootPair.token (!i))
    (md : BootTraceSample.Metadata x i staged)
    (ok : x.m.mem (BootTraceSample.physical i) = 1)
    (v : x.m.mem (BootTraceSample.physical i + 8) = ServicePlatformShimReturn.answer (ServiceHandoff.jobId i)) :
    let y := {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    BootInterrupt.Incoming y i ∧ BootInterrupt.decision y i = false ∧
      ∀ ra, BootTraceSample.sample y ra = Receipt.exitFrame (BootReportHistory.address i)
        (ServiceCertificate.answer staged (ServiceHandoff.jobId i)) := by
  intro y
  have h : BootInterrupt.Incoming y i := by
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
      show y.m.mem (BootTraceSample.physical i) = 1 from ok,
      show y.m.mem (BootTraceSample.physical i + 8) = ServicePlatformShimReturn.answer (ServiceHandoff.jobId i) from v]
    cases i
    · rw [show ServiceHandoff.jobId false = .a from rfl, Backend.X64StagedPolicy.staged_answers.1]
      rfl
    · rw [show ServiceHandoff.jobId true = .b from rfl, Backend.X64StagedPolicy.staged_answers.2]
      rfl

theorem incoming_at (i : Bool) {x : XSt} (sp : x.r RSP = BootInterrupt.frame i + 120)
    (vec : x.m.mem (BootInterrupt.frame i + 120) = 129)
    (cs : x.m.mem (BootInterrupt.frame i + 144) = 0x23) (cur : x.m.mem 0x101128 = BootPair.token i)
    (root : x.m.mem (BootPair.token i + 8) = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)
    (other : x.m.mem (BootPair.token i + 16) = BootPair.token (!i))
    (md : BootTraceSample.Metadata x i staged)
    (ok : x.m.mem (BootTraceSample.physical i) = 1)
    (v : x.m.mem (BootTraceSample.physical i + 8) = ServicePlatformShimReturn.answer (ServiceHandoff.jobId i)) :
    let y := ServicePlatformYieldCache.projectAt i x
    BootInterrupt.Incoming y i ∧ BootInterrupt.decision y i = false ∧
      ∀ ra, BootTraceSample.sample y ra = Receipt.exitFrame (BootReportHistory.address i)
        (ServiceCertificate.answer staged (ServiceHandoff.jobId i)) := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have ctx := BootExitContext.from_record (i := i) cert (BootExitContext.user staged i)
    (fun _ => rfl)
  have pages := staged_pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at pages
  have cr : ∀ b, (BootExitContext.kernel b i).m.cr3 =
      Sys.KBootPages.jobCR3 b (ServiceHandoff.jobId i) := fun _ => rfl
  have page := pages.2 (ServiceHandoff.jobId i) (by cases i <;> simp [ServiceHandoff.jobId, Sys.KBootQuota.job])
  exact transfer i _ _ ctx.toContext ((cr staged).trans page) sp vec cs cur root other md ok v

theorem incoming {x : XSt} (sp : x.r RSP = 0x10cfc8) (vec : x.m.mem 0x10cfc8 = 129)
    (cs : x.m.mem 0x10cfe0 = 0x23) (cur : x.m.mem 0x101128 = 0x109000)
    (root : x.m.mem 0x109008 = 0x103000) (other : x.m.mem 0x109010 = 0x113000)
    (md : BootTraceSample.Metadata x false staged) (ok : x.m.mem 0x107000 = 1)
    (v : x.m.mem 0x107008 = 42) :
    let y := ServicePlatformYieldCache.project x
    BootInterrupt.Incoming y false ∧ BootInterrupt.decision y false = false ∧
      ∀ ra, BootTraceSample.sample y ra = Receipt.exitFrame (BootReportHistory.address false)
        (ServiceCertificate.answer staged .a) := by
  exact incoming_at false sp vec cs cur root other md ok v

end FormLang.Architecture.ServicePlatformExitEvidence
