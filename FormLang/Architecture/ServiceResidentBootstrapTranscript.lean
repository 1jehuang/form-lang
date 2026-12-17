import FormLang.Architecture.ServiceResidentBootstrapRun
import FormLang.Architecture.ServiceResidentBootstrapOutput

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

/-- Exact sent bytes in the fixed 64-bit resident projection. -/
theorem Run.transcript (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    let prefixBytes := (Hello.bytes ++ (Enroll.marker ++ Sys.KResident.putLE 8 h.nonce)) ++
      (rows.map Row.entry).flatMap (fun e => e.bytes h.nonce) ++ xs.flatMap (Leg.payload h.nonce)
    (∀ p, dst = .next p → p.io.sent = prefixBytes) ∧
    (∀ t z, dst = .exit true t z → t.sent = prefixBytes ++ Sys.KResident.done (log rows xs).length) := by
  have first := r.first
  have banner := r.src.output.1
  cases r.rest with
  | refused => simp
  | drained _ _ later =>
    have entries := first.path.prefix.1
    rw [first.path.volume.2.1 _ _ _ rfl, List.take_length] at entries
    have sent := (first.output rfl).1
    rw [← entries, banner] at sent
    simpa only [sent, log, List.length_append, List.length_map] using later.output

#print axioms Run.transcript

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
