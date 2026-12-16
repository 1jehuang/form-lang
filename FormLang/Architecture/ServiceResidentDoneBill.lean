import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentHelloBill
import FormLang.Architecture.ServiceResidentTrafficPoll
import FormLang.Sys.KResident

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done

open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Fixed 64-bit projection through RET, including pointer setup, status
polls, OUTs and result code. The count pointer is set up after the tag. -/
def bill (st : Status) (i j : Nat) (ok : Bool) (n : Nat) : Nat :=
  8*(j-i) + 6*n + (if 4 ≤ n then 1 else 0) +
    (if ok then 12 else if st (j-1) &&& 0x1e = 0 then 12 else 9)

theorem bound {st i j ok ops count} (p : Traffic.Walk st i (Traffic.send (done count)) j ok ops) :
    (ok = true → ops = Traffic.send (done count) ∧ 181 ≤ bill st i j ok ops.length ∧
      bill st i j ok ops.length ≤ 96000085 ∧ (bill st i j ok ops.length = 181 ↔ j = i+12)) ∧
    (ok = false → ops.length < 12 ∧ 17 ≤ bill st i j ok ops.length ∧
      bill st i j ok ops.length ≤ 96000079) := by
  have fixed : Traffic.idles (Traffic.send (done count)) = 0 := Traffic.send_fixed _
  have len : (Traffic.send (done count)).length = 12 := by
    rw [Traffic.send, List.length_map, done, List.length_append]
    have tag : "DONE".toUTF8.toList.length = 4 := by decide +kernel
    rw [tag]
    rfl
  obtain ⟨_, _, _, walk, lo, hi, full⟩ := ServiceResident.Abort.finite st i _ fixed
  obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
  constructor
  · rintro rfl
    refine ⟨full rfl, ?_⟩
    have size := (congrArg List.length (full rfl)).trans len
    simp only [bill, size, show 4 ≤ 12 by decide, ↓reduceIte] at lo hi ⊢
    omega
  · rintro rfl
    obtain ⟨_, _, _, splitAtOp, _⟩ := p.failed
    rw [splitAtOp, List.length_append, List.length_cons] at len
    simp only [bill, Bool.false_eq_true, ↓reduceIte] at lo hi ⊢
    split <;> split <;> omega

#print axioms bound

end FormLang.Architecture.ServiceResidentWitnessElf.Done
