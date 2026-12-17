import FormLang.Architecture.ServiceResidentBootstrapHistory
import FormLang.Architecture.ServiceResidentBootstrapHorizon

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

/-- Per-slot accounting from the decoded header to a live resident endpoint. -/
theorem Run.accounts (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {p} (live : dst = .next p) (i : Nat) (hi : i < 16) :
    let a := Admission.account Admission.bankLayout p.cpu i
    let start := Sys.KResident.bank h.accounts i
    a.fuel + ((Sys.KResident.owned i (log rows xs)).map Entry.charge).sum = start.fuel ∧
    a.epoch = start.epoch +
      ((Sys.KResident.owned i (log rows xs)).map fun e => Sys.KServiceLedger.tickets e.response).sum := by
  subst dst
  obtain ⟨_, hist, next⟩ := r.history
  have ready : Ready ram x h p := r.safe
  have result := hist.accounting i
  rw [← (next p rfl).2 i hi, ← ready.boundary.live.held i hi] at result
  exact result

#print axioms Run.accounts
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
