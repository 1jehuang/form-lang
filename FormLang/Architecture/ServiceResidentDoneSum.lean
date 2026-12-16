import FormLang.Architecture.ServiceResidentDonePrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Aborting in the tag skips the count pointer setup. -/
theorem early {st : Status} {i j n : Nat} (lt : n < 4) :
    bill st i j false n = price st i j false n + 9 := by
  simp only [bill, price, Nat.not_le.mpr lt, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- After the tag, both fields pay for setup. Only success pays for the result. -/
theorem both {st : Status} {i j k n : Nat} {ok : Bool} (a : i ≤ j) (b : j ≤ k) :
    bill st i k ok (4+n) = price st i j true 4 + price st j k ok n +
      (if ok then 2 else 0) + 9 := by
  simp only [bill, price, Nat.le_add_right, ↓reduceIte]
  split
  · omega
  · split <;> omega

#print axioms early
#print axioms both

end FormLang.Architecture.ServiceResidentWitnessElf.Done
