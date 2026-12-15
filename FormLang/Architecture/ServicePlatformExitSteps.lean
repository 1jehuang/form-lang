import FormLang.Architecture.ServicePlatformExitCuts
import FormLang.Architecture.ServicePlatformStepBody

namespace FormLang.Architecture.ServicePlatformExitSteps
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitTail (Done)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitReport (entry)

open ServicePlatformExitCuts (Input inputA)

theorem trace_at {i m irq u y} (h : Input i m irq u y) :
    ServicePlatformStep.Trace 0x100cb0 u
      (ServicePlatformInitPC.rip 0x100cb0 Scrub.reset 28) y 11283 := by
  refine ServicePlatformStepBody.liftPath (by decide) h.path ?_
  intro pc b j pre
  obtain ⟨_,_,_,_,i,inst,_⟩ := ServicePlatformExitCuts.cut_at h pre
  exact ⟨trivial,i,inst⟩

theorem trace {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ServicePlatformStep.Trace 0x100cb0 (entry t)
      (ServicePlatformInitPC.rip 0x100cb0 Scrub.reset 28) y 11283 :=
  trace_at (inputA d o)

#print axioms trace_at
#print axioms ServicePlatformExitSteps.trace
end FormLang.Architecture.ServicePlatformExitSteps
