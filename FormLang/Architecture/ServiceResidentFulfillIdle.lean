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
open Roundtrip (Ready Admit Arrive)
variable {x : XSt} {st d : Status} {irq : Mask.Supply} {s : S} {n j : Nat} {ops : List Op}

theorem Input.awake (inlet : Input st d irq s n ops j) (start : Mask.Start x s) :
    ¬ Mask.Forever st d irq s ∧ ¬ ∃ k t, Mask.Stuck st d irq s k t := by
  obtain ⟨lo, hi, _, seen, enough, _⟩ := inlet
  obtain ⟨low, high, bound, t, clock, selected, reads⟩ := start.accept seen enough
  have allowed : Mask.Allowed st d irq s :=
    ⟨lo, hi, t, seen, enough, Nat.lt_of_sub_pos low, Nat.lt_of_sub_pos high,
      bound, clock, selected, reads⟩
  obtain ⟨forever, stuck, _⟩ := Mask.apart x s st d irq
  exact ⟨fun h => (forever h).2.2 allowed, fun h => (stuck h).2 allowed⟩

#print axioms Input.awake
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
