import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripLedger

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

/-- Replay the fixed 64-bit resident projection, including publications from a final failed turn. -/
theorem Session.history (r : Session ram origin h f u w irq p xs dst) {x : Bank}
    (same : ∀ i, i < 16 → p.bank i = x i) :
    ∃ y : Bank, History p.count x (records xs) (p.count + (records xs).length) y ∧
      (∀ q, dst = .next q → q.count = p.count + (records xs).length ∧
        ∀ i, i < 16 → q.bank i = y i) := by
  induction r generalizing x with
  | nil _ =>
    refine ⟨x, .nil _ _, ?_⟩
    intro q eq
    cases eq
    exact ⟨rfl, same⟩
  | last _ turn _ =>
    simpa [records, Leg.entries] using turn.history same
  | @more p rows k m q xs dst _ turn _ ih =>
    obtain ⟨mid, head, next⟩ := turn.history same
    obtain ⟨count, agree⟩ := next q rfl
    obtain ⟨y, tail, final⟩ := ih agree
    rw [count] at tail final
    refine ⟨y, ?_⟩
    simpa only [records, List.flatMap_cons, Leg.entries, List.length_append,
      List.length_map, Nat.add_assoc] using And.intro (head.append tail) final

#print axioms Session.history
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
