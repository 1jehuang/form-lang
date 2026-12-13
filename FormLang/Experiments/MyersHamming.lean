import FormLang.Experiments.MyersCorridor

/-! Byte mismatches certify a shared tile radius for equal-length pairs. -/
namespace FormLang.MyersHamming
open MyersUnary MyersCorridor

/-- Count unequal aligned bytes, not differing bits. Ignore any unpaired tail. -/
def substitutions : List UInt8 → List UInt8 → Nat
  | x :: xs, y :: ys => (if x = y then 0 else 1) + substitutions xs ys
  | _, _ => 0

/-- The all-diagonal alignment witnesses an upper bound on edit distance. -/
theorem distance_le_substitutions (a b : List UInt8) (h : a.length = b.length) :
    distance a b ≤ substitutions a b := by
  induction a generalizing b with
  | nil => simp [distance, ← h]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      rw [distance, substitutions]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _)
        (Nat.add_le_add_left (ih ys (by simpa using h)) _))

/-- The fixed-radius driver and suffix-grid certificates identify the same
    restricted cost, so reversal preserves the unrestricted distance. -/
theorem reverse_distance (a b : List UInt8) (h : a.length = b.length) :
    distance a.reverse b.reverse = distance a b := by
  have eq := tile_exact a.reverse b.reverse (by simpa using h)
    (fun i => i/64*64) (fun _ => 64) (by intro i; omega)
  rw [List.length_reverse, driver_grid a b h] at eq
  exact eq.symm

/-- Any radius covering the pair's mismatch budget works, including a
    larger radius chosen for the whole batch. Tiles use forward indices. -/
theorem forward_tile_exact (a b : List UInt8) (h : a.length = b.length)
    (r : Nat) (budget : substitutions a b ≤ 2*r+1)
    (offset width : Nat → Nat) (cover : ∀ i, offset i ≤ i ∧ i < offset i + width i) :
    restricted (tile r offset width) a.reverse b.reverse = distance a b := by
  have safe : Contains (tile r offset width) r := by
    intro i j left right
    simp only [tile, decide_eq_true_eq]
    have := cover i
    omega
  have rev := reverse_distance a b h
  have bound := Nat.le_trans (distance_le_substitutions a b h) budget
  have len : a.reverse.length = b.reverse.length := by simpa using h
  exact (preserve safe a.reverse b.reverse (by omega) (by omega)).trans rev

/-- Specialization to the driver's 64-row blocks. -/
theorem driver_grid_exact (a b : List UInt8) (h : a.length = b.length)
    (r : Nat) (budget : substitutions a b ≤ 2*r+1) :
    restricted (tile r (fun i => i/64*64) (fun _ => 64))
      a.reverse b.reverse = distance a b :=
  forward_tile_exact a b h r budget _ _ (by intro i; omega)

/-- A restricted answer certifies itself when the path is inexpensive
    enough. Otherwise retry the fixed safe radius. No distribution assumption. -/
theorem checked_trial (a b : List UInt8) (h : a.length = b.length) (r : Nat) :
    let mask := tile r (fun i => i/64*64) (fun _ => 64)
    let trial := restricted mask a.reverse b.reverse
    (if trial ≤ 2*r+1 then trial else
      restricted (tile (a.length/2) (fun i => i/64*64) (fun _ => 64))
        a.reverse b.reverse) = distance a b := by
  intro mask trial
  split
  · rename_i ok
    have safe : Contains mask r := by
      intro i j left right
      simp only [mask, tile, decide_eq_true_eq]
      omega
    have bound := Nat.le_trans (lower mask a.reverse b.reverse) ok
    have len : a.reverse.length = b.reverse.length := by simpa using h
    exact (preserve safe a.reverse b.reverse (by omega) (by omega)).trans (reverse_distance a b h)
  · exact driver_grid a b h

end FormLang.MyersHamming
