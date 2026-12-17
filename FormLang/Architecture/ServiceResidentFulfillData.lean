import FormLang.Architecture.ServiceResidentFulfillApproval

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
variable {st tail : Status} {irq : Mask.Supply} {h : Header} {j : Nat}
variable {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- In the fixed 64-bit resident projection, the reviewed input supplies every
scheduled read independently of the suffix. -/
theorem supplied (vfy : Verified h old visits w fresh bs tape)
    (poll : Walk st 0 (schedule h bs) j true (schedule h bs)) (wake : Wakes st irq 0 (schedule h bs)) :
    Supply st (offered tape.input tail) irq 0 0 (schedule h bs) j := by
  refine ⟨poll, ?_, wake⟩
  rw [Raw.Follows, (Traffic.ordered vfy.run).rx]
  apply List.ext_getElem
  · rw [Raw.window_length]
  · intro k hk _
    simp [Raw.window, offered, List.getElem?_eq_getElem hk]

#print axioms supplied
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
