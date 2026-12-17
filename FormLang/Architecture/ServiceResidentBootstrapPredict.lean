import FormLang.Architecture.ServiceResidentBootstrapDeterminism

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

theorem Run.predict (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    rows.map Row.entry = (play h.start b).entries.take rows.length := by
  obtain ⟨_, hist, _⟩ := r.history
  unfold log at hist
  obtain ⟨_, left, _⟩ := hist.split
  have ref := play_history h.start b
  rw [← List.take_append_drop rows.length (play h.start b).entries] at ref
  obtain ⟨_, right, _⟩ := ref.split
  refine (same_history left right ?_).1
  rw [r.first.path.prefix.1, List.map_take, List.map_take,
    Sys.KResident.play_frames, Sys.KResident.play_frames]
  rfl

#print axioms Run.predict
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
