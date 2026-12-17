import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripHistory
import FormLang.Architecture.ServiceResidentRoundtripLimit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
open Sys.KResident (owned)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

/-- Per-owner RAM accounting across a live fixed-width resident session. -/
theorem Session.accounts (r : Session ram origin h f u w irq p xs dst)
    (e : dst = .next q) (i : Nat) (hi : i < 16) :
    let before := Admission.account Admission.bankLayout p.cpu i
    let after := Admission.account Admission.bankLayout q.cpu i
    after.fuel + ((owned i (records xs)).map Entry.charge).sum = before.fuel ∧
    after.epoch = before.epoch +
      ((owned i (records xs)).map fun e => Sys.KServiceLedger.tickets e.response).sum := by
  subst dst
  obtain ⟨y, hist, next⟩ := r.history (x := p.bank) (fun _ _ => rfl)
  have ready : Ready ram origin h q := r.safe
  have result := hist.accounting i
  rw [← (next q rfl).2 i hi, ← ready.boundary.live.held i hi,
    ← r.start.boundary.live.held i hi] at result
  exact result

#print axioms Session.accounts
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
