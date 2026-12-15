import FormLang.Architecture.ServicePlatformExitCuts
import FormLang.Architecture.ServicePlatformStepWidth
import FormLang.Architecture.ServicePlatformStep

namespace FormLang.Architecture.ServicePlatformExitReturn
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitTail (Done)
open ServicePlatformExitGate (Delivered)
open ServicePlatformInitPC (rip)
open ServicePlatformInitABI (back)
open ServicePlatformStep (fetch decodeWindow popPC)

/-- The reset CALL slot is above the scrubber's scratch slots and still translates. -/
theorem ret {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    Guest.RetAccess.destination y = some 0x100521 := by
  have r := o.retired.effect
  have rd := o.report.ready
  have hit : Dispatch.Low.Hit y.m (Scrub.Low.stack .a) false :=
    (rd.stable.trans r.stable).hit
      (BootInterrupt.same_page (d.sample.incoming.stackPage false) (by decide) (by decide))
  have saved := rd.ret
  rw [rd.sp] at saved
  rw [Guest.RetAccess.destination, r.sp, Dispatch.Low.translate hit]
  apply congrArg some
  rw [r.frame _ (.inr (by decide)) (by
    intro i hi
    simp only [Scrub.Low.stack, Scrub.Low.first, Sys.KBootPages.root]
    omega)]
  exact saved

theorem step {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ServicePlatformStep.step (rip 0x100cb0 Scrub.reset 28) y = some (0x100521, back y) := by
  obtain ⟨_,_,_,_,i,inst,_⟩ := ServicePlatformExitCuts.cut d o o.retired.path
  have eq := Option.some.inj (inst.fetch.symm.trans o.retired.ret)
  subst i
  have high := inst.bounds.1
  rw [ServicePlatformStep.step, fetch, decodeWindow, ite_eq_right (by omega),
    ite_eq_left (by omega), ServicePlatformStepWidth.decode inst]
  change popPC y = _
  rw [popPC, ret d o]
  rfl

#print axioms ret
#print axioms step
end FormLang.Architecture.ServicePlatformExitReturn
