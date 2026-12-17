import FormLang.Architecture.ServiceResidentResponsiveFirstBill
import FormLang.Architecture.ServiceResidentResponsiveTurns
import FormLang.Architecture.ServiceResidentResponsiveScale

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)

open ServiceResidentWipe

/-- Fixed 64-bit projection, with one terminal allowance for the whole run. -/
theorem billed {ram x ie st d irq q v h b s j y f rows out xs dst cap}
    (w : Window st cap) (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (defined : ∀ s n t, dst ≠ .parked s n t) :
    Bootstrap.cost q rows out xs ≤ sessionLimit cap xs.length ∧
    sessionLimit cap xs.length ≤ limit cap := by
  obtain ⟨_, _, short, _, finite⟩ := r.limit
  refine ⟨?_, uniform cap (Nat.lt_of_le_of_lt short finite)⟩
  have first := initial_bill w r
  unfold Bootstrap.cost sessionLimit
  rw [Nat.succ_mul xs.length]
  cases r.rest with
  | refused =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero]
    omega
  | drained _ _ later =>
    have masks := (session_bound w later defined).1
    obtain ⟨split, _, work, _⟩ := later.budget
    omega

#print axioms billed

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
