import FormLang.Architecture.ServiceResidentBootstrapRun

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

theorem Run.turn_at (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {i : Nat} {a : Leg} (ix : xs[i]? = some a) :
    Run ram x ie st d irq q v h b s j y f rows out (xs.take i) (.next a.start) ∧
    Turn ram x h f st d irq a.start a.rows a.work a.mask a.result := by
  cases r.rest with
  | refused => simp at ix
  | drained debit same later =>
    obtain ⟨past, turn, _⟩ := later.atIndex ix
    exact ⟨⟨r.src, r.first, .drained debit same past⟩, turn⟩

/-- Reference charges after the first batch include the entire failed exchange. -/
theorem Run.later (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {k : Nat} (lt : k < (xs.map Leg.cost).sum) :
    ∃ (i : Nat) (a : Leg) (m : Nat), xs[i]? = some a ∧
      k = ((xs.take i).map Leg.cost).sum + m ∧ m < a.cost ∧
      Run ram x ie st d irq q v h b s j y f rows out (xs.take i) (.next a.start) ∧
      Roundtrip.Cut ram x h f ie st d irq a.start a.rows m := by
  cases r.rest with
  | refused => simp at lt
  | drained debit same later =>
    obtain ⟨i, a, m, ix, eq, within, past, _, cut⟩ := later.cut ie lt
    exact ⟨i, a, m, ix, eq, within, ⟨r.src, r.first, .drained debit same past⟩, cut⟩

#print axioms Run.turn_at
#print axioms Run.later

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
