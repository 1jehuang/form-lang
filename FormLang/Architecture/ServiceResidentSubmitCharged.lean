import FormLang.Architecture.ServiceResidentSubmitSweep
import FormLang.Architecture.ServiceResidentPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServicePilotRecurring (counter)

/-- Guest charge for the active sweep and its suffix in the fixed 64-bit
resident projection. This asserts neither hardware nor C reachability. -/
theorem Completion.priced {ram f h y b bs es u z k}
    (a : Completion ram f h y b bs es u z k) (zero : counter y = 0) :
    k = ((es.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum ∧
    4163*counter z ≤ k ∧ k ≤ 4164*counter z + 50*(es.map Entry.charge).sum ∧
    k ≤ 16960*counter z := by
  have count := a.measure.count
  obtain ⟨_, _, _, _, _, _, _, rfl, rfl, front, back⟩ := a.path
  rw [zero, Nat.zero_add] at count
  exact ServiceResident.swept_price front.steps back.steps count

#print axioms Completion.priced

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
