import FormLang.Architecture.ServicePlatformVoluntaryDispatch

namespace FormLang.Architecture.ServicePlatformVoluntaryDispatch
open Backend.X64 BootCallSite
open ServicePlatformInitBytes (byte)
open ServicePlatformSettleDispatchRun (run caller native trans)

private theorem load_root (a : XSt) : (exec1 (.ld 0 0) a).m.cr3 = a.m.cr3 := by
  simp only [exec1,x86,X86.step]
  split <;> rfl

private theorem returned {x i z} (r : Ready x i true)
    (path : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (ra : z.m.mem (z.r RSP) = 0x100326) :
    Guest.RetAccess.destination z = some 0x100326 ∧ (reload service z).m.cr3 = x.m.cr3 := by
  obtain ⟨_,en,sv,_⟩ := prepare r
  obtain ⟨_,_,_,_,call⟩ := issued r
  obtain ⟨_,steps,stop,rsp,tr,_,_,_,stable⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path steps
  refine ⟨?_,(load_root ((exec1 .ret z).set 0 service.reload)).trans (stable.cr3.trans call.cr3)⟩
  rw [Guest.RetAccess.destination,tr,← rsp]
  exact congrArg some ra

theorem raw {x i z m} (txt : ServicePlatformYieldText.Text m) (r : Ready x i true)
    (code : ServicePlatformYieldText.Text (byte x))
    (path : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (ra : z.m.mem (z.r RSP) = 0x100326) (pc : nextPC service z = 0x100337)
    (lsr : Nat → Nat) : run lsr m 31 ⟨x,0x100310,0,[]⟩ = some ⟨reload service z,0x100337,0,[]⟩ ∧
    (reload service z).m.cr3 = x.m.cr3 := by
  obtain ⟨dest,cr3⟩ := returned r path ra
  let t : BootSerialReturn.S := ⟨x,0x100310,0,[]⟩
  have first := caller lsr (ServicePlatformSettleDispatchStep.enter txt t x)
  have body := native lsr m t (ServicePlatformSettleDispatchBody.body r code path dest)
  have last := caller lsr (ServicePlatformSettleDispatchStep.leave txt t z)
  rw [pc] at last
  exact ⟨trans (trans first body) last,cr3⟩

theorem root {o e w i} (d : ServicePlatformYieldDispatch.Dispatched o e w i) :
    w.m.cr3 = (ServicePlatformYieldCall.argsAt i o e).m.cr3 := by
  obtain ⟨c,z,h,path,ra,_,rfl⟩ := d.path
  rw [← h.projected]
  exact (returned h.ready path ra).2

#print axioms raw
#print axioms root
end FormLang.Architecture.ServicePlatformVoluntaryDispatch
