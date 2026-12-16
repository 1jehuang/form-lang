import FormLang.Architecture.ServiceResidentFabricInstall
import FormLang.Architecture.ServiceResidentFabricLimit
import FormLang.Architecture.ServiceResidentEnrollComplete

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- At the exact enrollment tick count, the projected loop continues from
    the live installation with the traffic-modified backing. -/
theorem resume {ram cpu plan x h m xs u n bs t v st d j}
    (boot : Startup.Run ram cpu plan x) (a : Started ram x st d h v)
    (verified : ServiceResident.Grant.Verified h m xs u n bs t) (f : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs))
    (ie : Bool) (q : List Pulse) (clock : ticks q = price v.reads h) :
    let z := Nonce.Shared.traffic x q
    let r := overlay z.1 v
    execute x ie st d q = some (.header r, z.2) ∧ Installed ram x h r ∧
      ∃ rs y k, Complete ram x f h bs t u n st j r rs y k := by
  have live := installed a.installed (traffic_ready boot q)
  exact ⟨(limit boot (a.clock ie)).finish q clock, live, Enroll.complete live verified f w⟩

#print axioms resume

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
