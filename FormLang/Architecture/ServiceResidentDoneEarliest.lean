import FormLang.Architecture.ServiceResidentDoneBill
import FormLang.Architecture.ServiceResidentMaskBudget

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done

open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Fixed 64-bit resident projection for the accepted zero mask through RET. -/
theorem elapsed {st : Status} {i lo hi j : Nat} {ok : Bool} {ops : List Traffic.Op}
    (a : i < lo) (b : lo < hi) (cap : hi-lo ≤ 1000000)
    (p : Traffic.Walk st hi (Traffic.send (done 0)) j ok ops) :
    let n := Mask.acceptedCost (lo-i) (hi-lo) + bill st hi j ok ops.length
    n ≤ 8*(j-i)+112 ∧
    (ok = true → 217 ≤ n ∧ (n = 217 ↔ lo = i+1 ∧ hi = lo+1 ∧ j = hi+12)) ∧
    (ok = false → 53 ≤ n) := by
  obtain ⟨floor, earliest, ceiling, _⟩ := Mask.charge (Nat.sub_pos_of_lt a) (Nat.sub_pos_of_lt b) cap
  obtain ⟨success, failure⟩ := bound p
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have progress : hi ≤ j := by
      obtain ⟨_, _, _, walk, lower, _⟩ :=
        ServiceResident.Abort.finite st hi (Traffic.send (done 0)) (Traffic.send_fixed _)
      obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
      omega
    have size : ops.length ≤ 12 := by
      cases ok with
      | false => exact Nat.le_of_lt (failure rfl).1
      | true => rw [(success rfl).1]; decide +kernel
    have upper : bill st hi j ok ops.length ≤ 8*(j-hi)+85 := by
      unfold bill
      repeat' split
      all_goals omega
    omega
  · intro h
    obtain ⟨_, lower, _, exactTime⟩ := success h
    omega
  · intro h
    have lower := (failure h).2.1
    omega

#print axioms elapsed

end FormLang.Architecture.ServiceResidentWitnessElf.Done
