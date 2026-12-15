import FormLang.Architecture.ServicePlatformYieldDispatch

namespace FormLang.Architecture.ServicePlatformPeerIncoming
open Backend.X64 BootCallSite Backend.X64ShippedAccept

private theorem load_root (a : XSt) : (exec1 (.ld 0 0) a).m.cr3 = a.m.cr3 := by
  simp only [exec1,x86,X86.step]
  split <;> rfl

private theorem kernel_root (i : Bool) (b : ByteArray) :
    (BootExitContext.kernel b i).m.cr3 = Sys.KBootPages.jobCR3 b (ServiceHandoff.jobId i) := rfl

private theorem staged_root (t : Sys.KBootPages.Tenant) :
    Sys.KBootPages.jobCR3 staged t = Sys.KBootPages.root t * 4096 := by
  have cert := staged_pages
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  exact cert.2 t (by cases t <;> simp)

/-- Peer selection still runs under the caller’s projected root, before the restore. -/
theorem root_at (i : Bool) {o : ServicePlatformFirstResume.Output} {e : ServicePlatformIntRun.Event}
    {w : XSt} (r : ServicePlatformYieldDispatch.Dispatched o e w i) :
    w.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096 := by
  obtain ⟨c,z,h,path,_,_,rfl⟩ := r.path
  have call := (issued h.ready).2.2.2.2
  obtain ⟨_,en,sv,_,_,_⟩ := prepare h.ready
  generalize issue service c.args = s at en sv path call
  obtain ⟨v,run,stop,_,_,_,_,_,stable⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path run
  refine (load_root ((exec1 .ret z).set 0 service.reload)).trans ?_
  change z.m.cr3 = _
  rw [stable.cr3,call.cr3,h.projected]
  exact (kernel_root i staged).trans (staged_root _)

/-- Peer selection still runs under A's projected root, before the restore. -/
theorem root {o : ServicePlatformFirstResume.Output} {e : ServicePlatformIntRun.Event}
    {w : XSt} (r : ServicePlatformYieldDispatch.Dispatched o e w) : w.m.cr3 = 0x103000 := by
  exact root_at false r

end FormLang.Architecture.ServicePlatformPeerIncoming
