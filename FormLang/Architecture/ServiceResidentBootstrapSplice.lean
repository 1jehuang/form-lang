import FormLang.Architecture.ServiceResidentBootstrapIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

theorem Occurrence.left {u es i e row} (o : Occurrence ram x h f st d n u es i e row)
    (lt : i < es.length) (fs : List Entry) :
    Occurrence ram x h f st d n u (es ++ fs) i e row := by
  refine ⟨o.record, o.attempt, ?_⟩
  rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
  exact o.ledger

theorem Occurrence.right {u es m t fs i e row} (o : Occurrence ram x h f st d m t fs i e row)
    (p : History n u es m t) :
    Occurrence ram x h f st d n u (es ++ fs) (es.length + i) e row := by
  refine ⟨o.record, ?_, ?_⟩
  · rw [← Nat.add_assoc, ← p.numbers.1]
    exact o.attempt
  · obtain ⟨a, tr, agree⟩ := o.ledger
    refine ⟨a, ?_, agree⟩
    rw [List.take_length_add_append, ← Nat.add_assoc, ← p.numbers.1]
    exact p.append tr

#print axioms Occurrence.left
#print axioms Occurrence.right

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
