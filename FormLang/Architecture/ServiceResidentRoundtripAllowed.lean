import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripEnabled
import FormLang.Architecture.ServiceResidentRoundtripHistory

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

private theorem turnAllowed (r : Turn ram origin h f u w irq p rows k m dst) :
    ∀ e ∈ rows.map Row.entry, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner = true := by
  cases r with
  | served _ run _ => exact enabled run
  | _ => simp

/-- In the fixed 64-bit projection, publications are consecutive and address enabled
accounts even on a final refusal. This does not authenticate callers. -/
theorem Session.allowed (r : Session ram origin h f u w irq p xs dst) :
    (records xs).map Entry.number = List.range' (p.count + 1) (records xs).length ∧
    ∀ e ∈ records xs, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner = true := by
  constructor
  · obtain ⟨_, trace, _⟩ := r.history (x := p.bank) (fun _ _ => rfl)
    exact trace.numbers.2
  induction r with
  | nil _ => simp [records]
  | last _ turn _ => simpa [records, Leg.entries] using turnAllowed turn
  | more _ turn _ ih =>
    intro e he
    rw [records, List.flatMap_cons] at he
    exact (List.mem_append.mp he).elim (turnAllowed turn e) (ih e)

#print axioms Session.allowed
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
