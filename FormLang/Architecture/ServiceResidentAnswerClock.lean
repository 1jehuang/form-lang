import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Prefix length erased after `k` local ticks: tag, complete pairs, partial pair. -/
def count (k : Nat) :=
  if k < 2 then 0 else if k < 5 then 1 else
    1 + 2*((k-5)/5) + (if 1 ≤ (k-5)%5 then 1 else 0) + (if 3 ≤ (k-5)%5 then 1 else 0)

theorem count_iff {k d : Nat} (hd : d < 271) : d < count k ↔ whenZero d ≤ k := by
  unfold count whenZero
  repeat' split
  all_goals omega

theorem count_le {k : Nat} (h : k ≤ 680) : count k ≤ 271 := by
  unfold count
  repeat' split
  all_goals omega

theorem count_full {k : Nat} (h : k ≤ 680) : count k = 271 ↔ 678 ≤ k := by
  have last : 270 < count k ↔ 678 ≤ k := count_iff (by decide)
  have := count_le h
  omega

theorem count_loop {j r : Nat} (h : r ≤ 5) :
    count (5+5*j+r) = 1+2*j+(if 1 ≤ r then 1 else 0)+(if 3 ≤ r then 1 else 0) := by
  unfold count
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases endPair : r = 5
  · subst r
    simp only [show 1 ≤ 5 by decide, show 3 ≤ 5 by decide, ite_true]
    repeat' split
    all_goals omega
  · rw [show (5+5*j+r-5)/5 = j by omega, show (5+5*j+r-5)%5 = r by omega]

#print axioms count_iff
#print axioms count_le
#print axioms count_full
#print axioms count_loop

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
