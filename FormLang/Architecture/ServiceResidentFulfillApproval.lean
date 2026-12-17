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

open ServiceResident
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {st d tail : Status} {irq : Mask.Supply} {h : Header} {j : Nat}
variable {f : Controller.Inputs} {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- Reviewed stop in the fixed 64-bit resident projection only. -/
theorem masked (boot : Startup.Run ram cpu plan x)
    (vfy : Verified h old visits w fresh bs tape)
    (a : Supply st d irq 0 0 (schedule h bs) j) :
    ServiceResident.Grant.Masked ram x f st (offered tape.input tail) j (schedule h bs) .stopped h bs tape w fresh := by
  have r : Raw.Receipt ram x f st (offered tape.input tail) (bs.length + 1) j
      (schedule h bs) .stopped := by
    obtain ⟨valid, offers⟩ := Sys.KResident.offers_iff.mpr ⟨_, _, _, _, vfy.run⟩
    refine (Raw.stopped_iff boot.armed).mpr
      ⟨h, bs, valid, offers, Nat.lt_succ_self _, rfl, ?_, a.poll⟩
    rw [Raw.Follows, (Traffic.ordered vfy.run).rx]
    apply List.ext_getElem
    · rw [Raw.window_length]
    · intro k hk _
      simp [Raw.window, offered, List.getElem?_eq_getElem hk]
  have live := (Cleanup.confirm boot (Charge.statement r)).lift ServiceResidentBus.certify
  have obs := Grant.reviewed vfy r live (Grant.offered_agrees _ _ _)
  exact Grant.masked boot vfy r obs (Grant.scheduled boot vfy r obs)

#print axioms masked
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
