import FormLang.Architecture.ServiceResidentReclaimExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Observe a successful cut of the fixed 64-bit resident projection. -/
theorem Path.observe {x n s t k v} (a : Path x n s t) (out : stop t.pc)
    (p : Reclaim.drive k s = some v) :
    k ≤ n ∧ Frame x v.cpu ∧ (k < n → Access x v) ∧ (stop v.pc ↔ k = n) ∧
    Reclaim.drive (n-k) v = some t := by
  obtain ⟨bound, halt, cut⟩ := a.first out k
  have tail := (cut v p).2
  refine ⟨bound.mp (by rw [p]; exact nofun), tail.frame, ?_,
    ⟨fun h => halt.mp ⟨v, p, h⟩, ?_⟩, tail.drive⟩
  · intro lt
    rw [← Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt lt)] at tail
    exact tail.2.1
  · rintro rfl
    cases Option.some.inj (a.drive.symm.trans p)
    exact out

private theorem driveThen {k m : Nat} {s v w : S} (p : drive k s = some v)
    (q : drive m v = some w) : drive (k+m) s = some w := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add]
    cases Option.some.inj p
    exact q
  | succ k ih =>
    rw [Nat.succ_add, drive]
    rw [drive] at p
    cases e : advance s <;> rw [e] at p
    · contradiction
    · exact ih p

theorem Path.resume {x n s t k v m w} (a : Path x n s t) (out : stop t.pc)
    (p : Reclaim.drive k s = some v) (q : Reclaim.drive m v = some w) :
    Reclaim.drive (k+m) s = some w ∧ k+m ≤ n ∧ Frame x w.cpu := by
  have joined := driveThen p q
  obtain ⟨bound, frame, _⟩ := a.observe out joined
  exact ⟨joined, bound, frame⟩

#print axioms Path.observe
#print axioms Path.resume

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
