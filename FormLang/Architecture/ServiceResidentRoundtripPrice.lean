import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripBudget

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

/-- Fixed 64-bit projected work, with mask waits accounted for separately. -/
theorem Session.budget (r : Session ram origin h f u w irq p xs dst) :
    (xs.map Leg.cost).sum = (xs.map Leg.work).sum + (xs.map Leg.mask).sum ∧
    173 * xs.length ≤ (xs.map Leg.work).sum ∧
    (xs.map Leg.work).sum ≤ 41312552167 * xs.length ∧
    (records xs).length ≤ 16 * xs.length ∧
    (∀ q, dst = .next q → 36 * xs.length ≤ (xs.map Leg.mask).sum) := by
  induction r with
  | nil => simp [records]
  | last _ turn _ =>
    obtain ⟨low, high, size, mask⟩ := turn.budget
    simpa [Leg.cost, records, Leg.entries] using And.intro low (And.intro high (And.intro size mask))
  | more _ turn _ ih =>
    obtain ⟨low, high, size, mask⟩ := turn.budget
    obtain ⟨bill, lower, upper, count, waits⟩ := ih
    have paid := mask _ rfl
    unfold records at count ⊢
    simp only [List.map_cons, List.sum_cons, Leg.cost, List.length_cons,
      List.flatMap_cons, List.length_append, Leg.entries, List.length_map]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro q eq
    have := waits q eq
    omega

#print axioms Session.budget

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
