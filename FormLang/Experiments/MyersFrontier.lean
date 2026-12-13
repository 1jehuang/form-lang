import FormLang.Experiments.MyersHamming

/-! Posterior pruning. `restricted` consumes heads, so use suffixes of the
reversed inputs to denote prefixes of the forward grid. The incumbent is a
budget, not an assumed edit score. -/
namespace FormLang.MyersFrontier
open MyersUnary MyersCorridor
abbrev Bytes := List UInt8

/-- Inserting text bytes is always an option, regardless of the diagonal mask. -/
private theorem insert (k : Mask) (a b : Bytes) (y : UInt8) :
    restricted k a (y::b) ≤ 1 + restricted k a b := by
  cases a with
  | nil => simp [restricted, Nat.add_comm]
  | cons x xs => rw [restricted]; split <;> omega

/-- Erasing the last row of an alignment costs at most one extra edit.
    If it ended in a diagonal, replace it with an insertion. -/
private theorem erase (k : Mask) (a b : Bytes) (x : UInt8) :
    restricted k a b ≤ 1 + restricted k (x::a) b := by
  induction b with
  | nil => cases a <;> simp [restricted] <;> omega
  | cons y ys ih =>
    have h := insert k a ys y
    rw [restricted.eq_3 k x a y ys]
    cases e : k a.length ys.length <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- At a grid point (i,j), E=D(i,j)+i-j is nondecreasing down columns
    and nonincreasing along rows. The previous block's E(p,n) therefore
    lower-bounds E(i,j) everywhere in the new block. -/
theorem envelope (k : Mask) (a b rows cols : Bytes) :
    restricted k a (cols ++ b) + a.length + b.length ≤
      restricted k (rows ++ a) b + (rows ++ a).length + (cols ++ b).length := by
  have top : restricted k a (cols ++ b) ≤ restricted k a b + cols.length := by
    induction cols with
    | nil => simp
    | cons y ys ih =>
      rw [List.cons_append, List.length_cons]
      exact Nat.le_trans (insert k a _ y) (by omega)
  induction rows with
  | nil => simp only [List.nil_append, List.length_append]; omega
  | cons x xs ih =>
    have h := erase k (xs ++ a) b x
    rw [List.cons_append, List.length_cons]
    omega

/-- At a forbidden diagonal's source, even a free match and the cheapest
    possible remaining path cannot beat T. -/
def CutSafe (k : Mask) (a b : Bytes) (T : Nat) :=
  ∀ (xs ys : Bytes), xs <:+ a → ys <:+ b → k xs.length ys.length = false →
    T ≤ restricted k xs ys + (xs.length - ys.length) + (ys.length - xs.length)

private theorem keep_optimal {k : Mask} {T : Nat} (a b : Bytes)
    (safe : CutSafe k a b T)
    (h₁ : distance a b + a.length < T + b.length)
    (h₂ : distance a b + b.length < T + a.length) :
    restricted k a b = distance a b := by
  apply Nat.le_antisymm _ (lower _ _ _)
  induction a generalizing b with
  | nil => simp [restricted, distance]
  | cons x xs ih =>
    induction b with
    | nil => simp [restricted, distance]
    | cons y ys inner =>
      have a' : xs <:+ x::xs := ⟨[x], rfl⟩
      have b' : ys <:+ y::ys := ⟨[y], rfl⟩
      have opt := distance.eq_3 x xs y ys
      simp only [List.length_cons] at h₁ h₂
      rcases Nat.le_total (1 + distance xs (y::ys))
          (min (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys)) with del | other
      · rw [Nat.min_eq_left del] at opt
        rw [opt] at h₁ h₂ ⊢
        have prev := ih (y::ys) (fun u v hu hv => safe u v (hu.trans a') hv)
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        rw [restricted]
        split <;> omega
      rw [Nat.min_eq_right other] at opt
      rcases Nat.le_total (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys) with ins | diag
      · rw [Nat.min_eq_left ins] at opt
        rw [opt] at h₁ h₂ ⊢
        have prev := inner (fun u v hu hv => safe u v hu (hv.trans b'))
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        rw [restricted]
        split <;> omega
      rw [Nat.min_eq_right diag] at opt
      rw [opt] at h₁ h₂ ⊢
      have prev := ih ys (fun u v hu hv => safe u v (hu.trans a') (hv.trans b'))
        (by omega) (by omega)
      have enabled : k xs.length ys.length = true := by
        cases eq : k xs.length ys.length with
        | true => rfl
        | false => have := safe xs ys a' b' eq; omega
      rw [restricted, enabled]
      simp only [ite_true]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left prev _)

/-- When a right edge is omitted, the block starts at row p, ends at
    b ≤ n, and the omitted diagonal starts in column ≥ b + margin. -/
theorem right_cut {k : Mask} {T e : Nat} (a b rows cols : Bytes)
    (floor : e + (cols ++ b).length ≤ restricted k a (cols ++ b) + a.length)
    (outside : (rows ++ a).length < b.length)
    (margin : (T-e)/2 + (rows ++ a).length < b.length) :
    T < restricted k (rows ++ a) b + (b.length - (rows ++ a).length) := by
  have := envelope k a b rows cols
  omega

/-- Certificate for the actual rule. `e` may be shared across lanes and
    may come from an earlier block. The mask is arbitrary elsewhere.
    A rejected score falls back to the exact half-width computation. -/
def Covered (k : Mask) (a b : Bytes) (radius : Nat) : Prop :=
  ∀ xs ys : Bytes, xs <:+ a → ys <:+ b → k xs.length ys.length = false →
    ys.length + radius < xs.length ∨
    ∃ top rows : Bytes, ∃ e : Nat, xs = rows ++ top ∧
      e + b.length ≤ restricted k top b + top.length ∧
      (2*radius+1-e)/2 + xs.length < ys.length

theorem safe_cut {k : Mask} {a b : Bytes} {radius : Nat}
    (h : Covered k a b radius) : CutSafe k a b (2*radius+2) := by
  intro xs ys hx hy missing
  rcases h xs ys hx hy missing with left | ⟨top,rows,e,rfl,lb,margin⟩
  · have u := lower k xs ys
    have v := length_lb ys xs
    rw [symmetric ys] at v
    omega
  · obtain ⟨cols, rfl⟩ := hy
    have := right_cut (T:=2*radius+1) top ys rows cols lb (by omega) margin
    omega

/-- Every true score at or below the threshold survives, including ties.
    Thus tightening cannot force an additional retry. -/
theorem fits {k : Mask} {a b : Bytes} {radius : Nat}
    (h : Covered k a b radius) (len : a.length = b.length)
    (score : distance a b ≤ 2*radius+1) : restricted k a b = distance a b :=
  keep_optimal a b (safe_cut h) (by omega) (by omega)

theorem same_retry {k : Mask} {a b : Bytes} {radius : Nat}
    (h : Covered k a b radius) (len : a.length = b.length) :
    restricted k a b ≤ 2*radius+1 ↔ distance a b ≤ 2*radius+1 := by
  refine ⟨Nat.le_trans (lower _ _ _), fun score => ?_⟩
  rw [fits h len score]
  exact score

theorem driver {k : Mask} {a b : Bytes} {radius : Nat}
    (h : Covered k a.reverse b.reverse radius) (len : a.length = b.length) :
    let trial := restricted k a.reverse b.reverse
    (if trial ≤ 2*radius+1 then trial else
      restricted (tile (a.length/2) (fun i => i/64*64) (fun _ => 64))
        a.reverse b.reverse) = distance a b := by
  intro trial
  split
  · rename_i ok
    exact (fits h (by simpa using len) (Nat.le_trans (lower _ _ _) ok)).trans (MyersHamming.reverse_distance a b len)
  · exact driver_grid a b len

/-- The real block shape. Values beyond the grid are marked present only to
    avoid imposing conditions on nonexistent diagonals. `hi` is indexed by
    the first row of each 64-row block, starting at zero. -/
def frontier (n radius : Nat) (hi : Nat → Nat) : Mask := fun i j =>
  let p := i/64*64
  decide (i ≥ n ∨ j ≥ n ∨ (p-radius ≤ j ∧ j < hi p))

/-- If a lane stores `delta = D(p,n) - n`, sharing the minimum over all
    lanes and clamping the resulting excess at zero is conservative. -/
theorem common_floor (k : Mask) (top text : Bytes) (minimum : Int)
    (le : minimum ≤ (restricted k top text : Int) - text.length) :
    (minimum + top.length).toNat + text.length ≤ restricted k top text + top.length := by
  have := lower k top text
  have := length_lb top text
  omega

/-- Sufficient local contract for each cut. The driver may round hi upwards
    (e.g. to the preceding hi) or leave the entire block unpruned. -/
theorem block_certificate (a b : Bytes) (r : Nat) (hi e : Nat → Nat)
    (cuts : ∀ p < b.length, p % 64 = 0 →
      min b.length (p+64+(2*r+1-e p)/2) ≤ hi p)
    (floors : ∀ top : Bytes, top <:+ a → top.length % 64 = 0 →
      e top.length + b.length ≤ restricted (frontier b.length r hi) top b + top.length) :
    Covered (frontier b.length r hi) a b r := by
  intro xs ys hx hy missing
  simp only [frontier, decide_eq_false_iff_not] at missing
  let p := xs.length/64*64
  by_cases left : ys.length+r < xs.length
  · exact .inl left
  have align : p%64=0 := by unfold p; omega
  have row : p ≤ xs.length ∧ xs.length < p+64 := by unfold p; omega
  have valid : p < b.length := by unfold p; omega
  have miss : hi p ≤ ys.length := by unfold p; omega
  have bound := cuts p valid align
  let top := xs.drop (xs.length-p)
  have length : top.length = p := by simp only [top,List.length_drop]; omega
  have split : xs = xs.take (xs.length-p) ++ top := (List.take_append_drop _ _).symm
  have sub : top <:+ xs := ⟨_,split.symm⟩
  have lb := floors top (sub.trans hx) (by rw [length]; exact align)
  rw [length] at lb
  exact .inr ⟨top,_,e p,split,by rw [length]; exact lb,by omega⟩

end FormLang.MyersFrontier
