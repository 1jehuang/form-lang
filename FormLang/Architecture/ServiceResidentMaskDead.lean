import FormLang.Architecture.ServiceResidentMaskDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Restoring table words and arming the service preserve the final probe's cleared token. -/
theorem dead {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : x.m.mem 0x109000 = 0 := by
  obtain ⟨w,u,t,z,o,v,i,j,d,e,g,q,r,_,_,timer,rfl⟩ := boot.path
  rw [ServicePilotProbeArm.only _ _ (by decide)]
  exact (ServicePilotRestoreRaw.off _ _ (by decide)).trans timer.returned.handoff.finished.post.dead

#print axioms dead
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
