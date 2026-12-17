import FormLang.Architecture.ServiceResidentBootstrapPrice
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

/-- Fixed 64-bit projection charges, leaving initial and later mask waits uncapped. -/
theorem Run.budget (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    ∃ p lo, Enroll.Started ram x st d h p ∧ p.reads < lo ∧ lo < s.reads ∧
      s.reads-lo ≤ 1000000 ∧ Mask.Enough irq p.reads (lo-p.reads-1) ∧
      let firstWait := Mask.acceptedCost (lo-p.reads) (s.reads-lo)
      ticks q + invoice rows out + (xs.map Leg.cost).sum ≤
        43504555506 + 41312552167 * xs.length + firstWait + (xs.map Leg.mask).sum := by
  obtain ⟨p, lo, start, low, high, cap, enough, price⟩ := r.src.price
  refine ⟨p, lo, start, low, high, cap, enough, ?_⟩
  have init := start.maximum
  have first := r.first.budget.2.2.2
  have tail : (xs.map Leg.cost).sum ≤ 41312552167 * xs.length + (xs.map Leg.mask).sum := by
    cases r.rest with
    | refused => simp
    | drained _ _ later =>
      obtain ⟨cost, _, bound, _⟩ := later.budget
      rw [cost]
      exact Nat.add_le_add_right bound _
  omega

#print axioms Run.budget

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
