import FormLang.Architecture.ServiceResidentFulfillSupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

/-- Startup polls consumed by the enrolled header in the resident projection. -/
theorem startup {ram cpu plan x st d h s} (boot : Startup.Run ram cpu plan x)
    (live : Enroll.Started ram x st d h s) :
    Walk st 0 (Traffic.startup h) s.reads true (Traffic.startup h) := by
  let inputs : Controller.Inputs := fun _ =>
    ⟨⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0,fun _ => .quiet⟩
  obtain ⟨_,_,_,r⟩ := ServiceResident.Raw.run boot.armed inputs st d 0 (by decide)
  have set := Prime.setup boot
  rcases Enroll.linked boot set r (Nonce.linked boot set r) with
    ⟨_,_,bad⟩ | ⟨g,v,_,other,_,_,walk⟩
  · exact (bad.not_started live).elim
  obtain ⟨rfl,rfl⟩ := live.unique other
  rw [Enroll.startup live.valid] at walk
  exact walk

#print axioms startup

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
