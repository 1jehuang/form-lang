import FormLang.Architecture.ServiceResidentRoundtripTurn
import FormLang.Architecture.ServiceResidentRoundtripEnabled
import FormLang.Architecture.ServiceResidentRoundtripRebase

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

/-- Replay all publications, retaining agreement on the sixteen resident accounts. -/
theorem Turn.history (r : Turn ram origin h f u w irq p rows k m dst) {x : Bank}
    (same : ∀ i, i < 16 → p.bank i = x i) :
    ∃ y : Bank, History p.count x (rows.map Row.entry) (p.count + rows.length) y ∧
      ∀ q, dst = .next q → q.count = p.count + rows.length ∧ ∀ i, i < 16 → q.bank i = y i := by
  cases r with
  | served _ run last =>
    have owned := fun e he => (enabled run e he).1
    have agree := fun i hi => (Repeat.account p.index p.count p.bank (p := i) hi).trans (same i hi)
    cases last with
    | drained hist _ =>
      obtain ⟨a, replay, final⟩ := rebase hist owned agree
      refine ⟨a, replay, ?_⟩
      intro q eq
      cases eq
      exact ⟨rfl, final⟩
    | exhausted | refused =>
      obtain ⟨_, hist, _⟩ := run.path.debits
      obtain ⟨a, replay, _⟩ := rebase hist owned agree
      exact ⟨a, replay, fun _ eq => nomatch eq⟩
  | broken | quiet | parked | stop | declined =>
    exact ⟨x, .nil _ _, fun _ eq => nomatch eq⟩

#print axioms Turn.history
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
