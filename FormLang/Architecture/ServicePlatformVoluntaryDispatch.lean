import FormLang.Architecture.ServicePlatformYieldDispatch
import FormLang.Architecture.ServicePlatformSettleDispatchBody
import FormLang.Architecture.ServicePlatformSettleDispatchRun

namespace FormLang.Architecture.ServicePlatformVoluntaryDispatch
open Backend.X64 BootCallSite
open ServicePlatformInitBytes (byte)
open ServicePlatformYieldCall (Called)
open ServicePlatformYieldState (State)
open ServicePlatformSettleDispatchRun (run caller native trans)

theorem text {o e c i} (s : State o e i) (h : Called o e c i) :
    ServicePlatformYieldText.Text (byte c.args) := by
  intro a lo hi
  exact (ServicePlatformInitBytes.readback _ c.args a (congrFun h.saved _)).trans
    ((ServicePlatformYieldTrace.stable_at s.live 0x100295).text a lo hi)

private theorem destination {x i z} (r : Ready x i true)
    (path : XSteps Dispatch.program 0 (issue service x) 24 z 22)
    (ra : z.m.mem (z.r RSP) = 0x100326) : Guest.RetAccess.destination z = some 0x100326 := by
  obtain ⟨_,en,sv,_⟩ := prepare r
  obtain ⟨_,steps,stop,rsp,tr,_⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path steps
  rw [Guest.RetAccess.destination,tr,← rsp]
  exact congrArg some ra

theorem dispatch {o e w i} (s : State o e i) (d : ServicePlatformYieldDispatch.Dispatched o e w i)
    (lsr : Nat → Nat) : ∀ (c : ServicePlatformYieldRun.Issued), Called o e c i →
    run lsr (byte c.args) 31 ⟨c.args,0x100310,0,[]⟩ = some ⟨w,0x100337,0,[]⟩ := by
  intro c h
  obtain ⟨b,z,hb,path,ra,pc,rfl⟩ := d.path
  have eq := Option.some.inj (hb.run.symm.trans h.run)
  subst b
  let t : BootSerialReturn.S := ⟨c.args,0x100310,0,[]⟩
  have txt := text s h
  have first := caller lsr (ServicePlatformSettleDispatchStep.enter txt t c.args)
  have body := native lsr (byte c.args) t (ServicePlatformSettleDispatchBody.body h.ready txt path
    (destination h.ready path ra))
  have last := caller lsr (ServicePlatformSettleDispatchStep.leave txt t z)
  rw [pc] at last
  exact trans (trans first body) last

#print axioms text
#print axioms dispatch
end FormLang.Architecture.ServicePlatformVoluntaryDispatch
