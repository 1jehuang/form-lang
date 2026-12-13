import FormLang.Experiments.MyersUnary

/-! A corridor certificate for global, unit-cost edit distance. Indices are
remaining suffix lengths. The mask only restricts diagonal edges: horizontal
and vertical edges are always available for cost one. -/
namespace FormLang.MyersCorridor
open MyersUnary

abbrev Mask := Nat → Nat → Bool

def restricted (keep : Mask) : List UInt8 → List UInt8 → Nat
  | [], ys => ys.length
  | x::xs, [] => xs.length+1
  | x::xs, y::ys =>
    let axial := min (1 + restricted keep xs (y::ys)) (1 + restricted keep (x::xs) ys)
    if keep xs.length ys.length then
      min axial ((if x = y then 0 else 1) + restricted keep xs ys)
    else axial
termination_by xs ys => xs.length + ys.length

/-- Deleting options cannot reduce a minimum. -/
theorem lower (keep : Mask) (a b : List UInt8) : distance a b ≤ restricted keep a b := by
  induction a generalizing b with
  | nil => simp [restricted, distance]
  | cons x xs ih =>
    induction b with
    | nil => simp [restricted, distance]
    | cons y ys inner =>
      have d := ih ys
      have v := ih (y::ys)
      rw [restricted, distance]
      cases h : keep xs.length ys.length <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Aligning equal lengths by substitutions costs at most their length. -/
theorem diagonal (a b : List UInt8) (h : a.length = b.length) : distance a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [distance, ← h]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have d := ih ys (by simpa using h)
      rw [distance, List.length_cons]
      split <;> omega

/-- Keep all diagonal edges whose endpoint has imbalance at most r. -/
def Contains (keep : Mask) (r : Nat) :=
  ∀ i j, i ≤ j+r → j ≤ i+r → keep i j = true

/-- If the best remaining cost plus the imbalance already accumulated fits
    the budget, an optimal continuation survives. The odd unit in 2*r+1
    is allowed because leaving and returning each cost at least r+1. -/
theorem preserve {keep : Mask} {r : Nat} (safe : Contains keep r)
    (a b : List UInt8)
    (ab : distance a b + a.length ≤ 2*r+1+b.length)
    (ba : distance a b + b.length ≤ 2*r+1+a.length) :
    restricted keep a b = distance a b := by
  apply Nat.le_antisymm _ (lower _ _ _)
  induction a generalizing b with
  | nil => simp [restricted,distance]
  | cons x xs ih =>
    induction b with
    | nil => simp [restricted,distance]
    | cons y ys inner =>
      have u := length_lb (x::xs) (y::ys)
      have v := length_lb (y::ys) (x::xs)
      rw [symmetric (y::ys)] at v
      simp only [List.length_cons] at ab ba u v
      have ok := safe xs.length ys.length (by omega) (by omega)
      rw [restricted, ok]
      simp only [ite_true]
      have opt := distance.eq_3 x xs y ys
      rcases Nat.le_total (1 + distance xs (y::ys))
          (min (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys)) with del | other
      · rw [Nat.min_eq_left del] at opt
        rw [opt] at ab ba ⊢
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _)
          (Nat.add_le_add_left (ih _ (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)) _))
      rw [Nat.min_eq_right other] at opt
      rcases Nat.le_total (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys) with ins | diag
      · rw [Nat.min_eq_left ins] at opt
        rw [opt] at ab ba ⊢
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _)
          (Nat.add_le_add_left (inner (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)) _))
      rw [Nat.min_eq_right diag] at opt
      rw [opt] at ab ba ⊢
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (ih ys (by omega) (by omega)) _)

theorem exact_equal {keep : Mask} (a b : List UInt8) (h : a.length = b.length)
    (safe : Contains keep (a.length / 2)) : restricted keep a b = distance a b := by
  have := diagonal a b h
  exact preserve safe a b (by omega) (by omega)

/-- For a block (p,p+w], [lo,hi] covers every diagonal within radius r.
    Equivalently, for reversed cell indexing the imbalance has the same magnitude. -/
theorem block_bounds (n p w i j r : Nat) (row : p < i ∧ i ≤ p+w)
    (col : 0 < j ∧ j ≤ n) (left : i ≤ j+r) (right : j ≤ i+r) :
    p-r < j ∧ j ≤ min n (p+w+r) := by omega

/-- Keep complete rectangular tiles of rows. `offset` gives the zero-based
    start of the block containing the next pattern character. -/
def tile (r : Nat) (offset width : Nat → Nat) : Mask := fun i j =>
  decide (offset i - r < j+1 ∧ j+1 ≤ offset i + width i + r)

theorem tile_exact (a b : List UInt8) (h : a.length = b.length)
    (offset width : Nat → Nat) (cover : ∀ i, offset i ≤ i ∧ i < offset i + width i) :
    restricted (tile (a.length / 2) offset width) a b = distance a b := by
  apply exact_equal a b h
  intro i j l u
  simp only [tile, decide_eq_true_eq]
  have := cover i
  omega

/-- Outside the corridor, if no diagonal in the new row can land at or
    before this column, the initial vertical difference is exactly +1. -/
theorem vertical (keep : Mask) (x : UInt8) (xs ys : List UInt8)
    (off : ∀ j < ys.length, keep xs.length j = false) :
    restricted keep (x::xs) ys = 1 + restricted keep xs ys := by
  induction ys with
  | nil => cases xs <;> simp [restricted, Nat.add_comm]
  | cons y ys ih =>
    have h := off ys.length (by simp)
    have prev := ih (fun j hj => off j (by simp; omega))
    have axial : restricted keep xs (y::ys) ≤ 1 + restricted keep xs ys := by
      cases xs with
      | nil => simp [restricted, Nat.add_comm]
      | cons z zs =>
        rw [restricted]
        split <;> omega
    rw [restricted, h, prev]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- The right extension beyond the previous tile is a run of insertions:
    the complemented horizontal carry therefore has both bits zero. -/
theorem horizontal (keep : Mask) (y : UInt8) (xs ys : List UInt8)
    (off : ∀ i < xs.length, keep i ys.length = false) :
    restricted keep xs (y::ys) = 1 + restricted keep xs ys := by
  induction xs with
  | nil => simp [restricted, Nat.add_comm]
  | cons x xs ih =>
    have h := off xs.length (by simp)
    have prev := ih (fun i hi => off i (by simp; omega))
    have axial : restricted keep (x::xs) ys ≤ 1 + restricted keep xs ys := by
      cases ys with
      | nil => cases xs <;> simp [restricted, Nat.add_comm]
      | cons z zs =>
        rw [restricted]
        split <;> omega
    rw [restricted, h, prev]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Both block ends extend to the last column by the same number of +1
    steps. Thus the driver may add the vertical score at the clipped end. -/
theorem recover (top bottom topEnd bottomEnd tail : Int)
    (a : topEnd = top + tail) (b : bottomEnd = bottom + tail) :
    bottomEnd - topEnd = bottom - top := by omega

private theorem empty_right (xs : List UInt8) : distance xs [] = xs.length := by rw [symmetric, distance]

/-- Axial or diagonal edits may also be placed after an optimal script.
    A common bound covers appending to one or both inputs. -/
private theorem append_bound (a b u v : List UInt8) :
    distance (a ++ u) (b ++ v) ≤ distance a b + distance u v := by
  induction a generalizing b with
  | nil =>
    simp only [List.nil_append, distance.eq_1]
    induction b with
    | nil => simp
    | cons y ys ih =>
      cases u with
      | nil => simp [distance]; omega
      | cons x xs =>
        rw [List.cons_append, distance]
        exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by simp only [List.length_cons]; omega))
  | cons x xs outer =>
    induction b with
    | nil =>
      have prev := outer []
      simp only [List.nil_append] at prev
      cases v with
      | nil => simp only [List.append_nil, List.length_append, List.length_cons, empty_right]; omega
      | cons y ys =>
        rw [List.cons_append, List.nil_append, distance.eq_3]
        apply Nat.le_trans (Nat.min_le_left _ _)
        cases xs <;> simp only [distance.eq_1,distance.eq_2,List.length_cons,List.length_nil] at prev ⊢ <;> omega
    | cons y ys inner =>
      have del := outer (y::ys)
      have diag := outer ys
      rw [List.cons_append] at del
      rw [List.cons_append] at inner
      rw [List.cons_append, List.cons_append, distance, distance.eq_3 x xs y ys]
      omega

private theorem rev_le (a b : List UInt8) :
    distance a.reverse b.reverse ≤ distance a b := by
  induction a generalizing b with
  | nil => simp [distance]
  | cons x xs outer =>
    induction b with
    | nil => simp only [List.reverse_nil, empty_right, List.length_reverse]; exact Nat.le_refl _
    | cons y ys inner =>
      have del := append_bound xs.reverse (y::ys).reverse [x] []
      have ins := append_bound (x::xs).reverse ys.reverse [] [y]
      have diag := append_bound xs.reverse ys.reverse [x] [y]
      have a := outer (y::ys)
      have b := outer ys
      have cost : distance [x] [y] ≤ (if x = y then 0 else 1) := by
        rw [distance]; simp [distance]; exact Nat.min_le_right _ _
      simp only [List.reverse_cons, List.append_nil, distance.eq_1, distance.eq_2,
        List.length_nil, List.length_cons] at del ins diag a inner ⊢
      rw [distance.eq_3 x xs y ys]
      omega

/-- Forward prefix indexing: i is the number of already consumed bytes.
    Reverse both lists so that stripping the head removes the last byte. -/
theorem driver_grid (a b : List UInt8) (h : a.length = b.length) :
    restricted (tile (a.length/2) (fun i => i/64*64) (fun _ => 64))
      a.reverse b.reverse = distance a b := by
  have rev : distance a.reverse b.reverse = distance a b :=
    Nat.le_antisymm (rev_le a b) (by simpa using rev_le a.reverse b.reverse)
  have eq := tile_exact a.reverse b.reverse (by simpa using h)
    (fun i => i/64*64) (fun _ => 64) (by intro i; omega)
  simpa only [List.length_reverse, rev] using eq

end FormLang.MyersCorridor
