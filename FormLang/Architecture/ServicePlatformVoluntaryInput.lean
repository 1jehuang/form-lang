import FormLang.Architecture.ServicePlatformYieldCache
import FormLang.Architecture.ServicePlatformYieldState

namespace FormLang.Architecture.ServicePlatformVoluntaryInput
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

/-- Warm supervisor view with the delivered registers and post-trap RAM. -/
def cpu (i : Bool) (o : Output) (e : Event) : XSt :=
  ServicePlatformYieldCache.projectAt i (ServicePlatformFirstData.replace (e.kernel o.cpu) e.ram)

variable {o : Output} {e : Event} {i : Bool}

private theorem root (s : ServicePlatformYieldState.State o e i) :
    (cpu i o e).m.cr3 = o.cpu.m.cr3 := by
  rw [s.input.root]
  have cert := staged_pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at cert
  exact cert.2 (ServiceHandoff.jobId i) (by cases ServiceHandoff.jobId i <;> simp)

theorem incoming (s : ServicePlatformYieldState.State o e i) : BootInterrupt.Incoming (cpu i o e) i := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have ctx := BootExitContext.from_record (i := i) cert (BootExitContext.user staged i)
    (fun _ => rfl)
  have sp : (cpu i o e).r RSP = BootInterrupt.frame i + 120 := s.input.sp
  refine ⟨⟨ctx.stackPage, ctx.jobs, ctx.resultPage⟩, sp, ?_, s.input.current, ?_, s.other⟩
  · rw [sp]
    exact s.input.cs
  · rw [root s, s.input.root]
    exact s.root

theorem fields (s : ServicePlatformYieldState.State o e i) :
    let x := cpu i o e
    x.m.mem (x.r RSP) = 128 ∧ x.m.mem (x.r RSP+16) = 0x200002 ∧
    x.m.mem (x.r RSP+40) = 0x205000 ∧ x.m.mem (x.r RSP+48) = 0x1b ∧ x.m.cr3 = o.cpu.m.cr3 := by
  dsimp only
  rw [(incoming s).sp]
  exact ⟨s.input.vec, s.input.ip, s.input.rsp, s.input.ss, root s⟩

#print axioms incoming
#print axioms fields
end FormLang.Architecture.ServicePlatformVoluntaryInput
