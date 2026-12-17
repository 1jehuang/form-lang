import FormLang.Architecture.ServiceResidentReclaimClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (reset)

theorem Slice.cut {a p x q y n k} (s : Slice a p x q y n) (le : k ≤ n) :
    ∃ r z, Slice a p x r z k ∧ Slice (a+k) r z q y (n-k) := by
  induction s generalizing k with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_, _, .nil, .nil⟩
  | @cons a p x i r q y n f go h tail ih =>
    cases k with
    | zero => exact ⟨_, _, .nil, .cons f go h tail⟩
    | succ k =>
      obtain ⟨v, z, left, right⟩ := ih (Nat.le_of_succ_le_succ le)
      refine ⟨v, z, .cons f go h left, ?_⟩
      rw [Nat.succ_sub_succ_eq_sub, show a+k.succ = a+1+k by omega]
      exact right

theorem Slice.steps {a p x q y n} (s : Slice a p x q y n) : XSteps reset p x q y n := by
  induction s with
  | nil => exact .refl
  | cons f go _ _ ih => exact .step f go ih

theorem Slice.cell {a p x q y n} (s : Slice a p x q y n) {i : Nat} (lt : i < 256) :
    y.m.mem (address i) = if a < 20+11*i ∧ 20+11*i ≤ a+n then 0 else x.m.mem (address i) := by
  induction s with
  | nil => rw [ite_eq_right (by omega)]
  | cons _ _ h _ ih =>
    rw [ih, h i lt]
    repeat' first | rfl | split | omega

#print axioms Slice.cut
#print axioms Slice.steps
#print axioms Slice.cell

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
