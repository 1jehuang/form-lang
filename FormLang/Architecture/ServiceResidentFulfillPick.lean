import FormLang.Architecture.ServiceResidentFulfillMask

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

variable {st d : Status} {irq : Mask.Supply} {s t : S} {n j lo : Nat} {ops : List Op}

theorem Input.picked (inlet : Input st d irq s n ops j) (pick : Done.Choice st d irq s lo t) :
    Supply st d irq t.reads t.rx ops j ∧ t.bp = n ∧ Mask.pair d s = n := by
  obtain ⟨first, last, pair, seen, _, supply⟩ := inlet
  have low := (Poll.unique seen.low pick.polls.low).1
  subst first
  have high := (Poll.unique pick.polls.high seen.high).1
  refine ⟨?_, pick.branch.bp.trans pair, pair⟩
  rw [high, pick.branch.count]
  exact supply

#print axioms Input.picked

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
