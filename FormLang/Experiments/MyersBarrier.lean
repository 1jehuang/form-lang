import FormLang.Experiments.MyersCorridor

/-! A four-symbol obstruction to shrinking any fixed corridor without
certification. Index bytes by the number of bytes remaining after them. -/
namespace FormLang.MyersBarrier
open MyersUnary MyersCorridor

def word (f : Nat → UInt8) (n : Nat) := ((List.range n).reverse).map f

@[simp] theorem size (f : Nat → UInt8) (n : Nat) : (word f n).length = n := by
  simp [word]

@[simp] theorem succ (f : Nat → UInt8) (n : Nat) :
    word f (n+1) = f n :: word f n := by simp [word, List.range_succ]

/-- If every retained match lands in the same off-diagonal rectangle,
    a match cannot reduce the answer below the initial row count. -/
theorem barrier (r : Nat) (f g : Nat → UInt8) (keep : Mask)
    (allowed : ∀ i j, keep i j = true → f i = g j → i < r ∧ r ≤ j) (m n : Nat) :
    max m (min r n) ≤ restricted keep (word f m) (word g n) := by
  induction m generalizing n with
  | zero =>
    change max 0 (min r n) ≤ restricted keep [] (word g n)
    rw [restricted, size]; omega
  | succ m ih =>
    induction n with
    | zero =>
      change _ ≤ restricted keep (word f (m+1)) []
      rw [succ, restricted, size]; omega
    | succ n inner =>
      have del := ih (n+1)
      have diag := ih n
      rw [succ] at del inner
      rw [succ, succ, restricted, size, size]
      clear ih
      have axial : max (m+1) (min r (n+1)) ≤
          min (1 + restricted keep (word f m) (g n :: word g n))
            (1 + restricted keep (f m :: word f m) (word g n)) := by
        apply Nat.le_min.mpr
        constructor
        · apply Nat.le_trans _ (Nat.add_le_add_left del 1)
          clear inner del diag
          omega
        · apply Nat.le_trans _ (Nat.add_le_add_left inner 1)
          clear inner del diag
          omega
      split
      · rename_i h
        apply Nat.le_min.mpr
        refine ⟨axial, ?_⟩
        clear inner del axial
        split
        · rename_i eq
          have := allowed m n h eq
          omega
        · omega
      · exact axial

-- At length 2r+1+pad the words are 0^r 1 2^r 0^pad and 1 2^r 3^(r+pad).
-- Only the unique marker 1 can match outside the barrier rectangle.
def left (r pad i : Nat) : UInt8 :=
  if i = r+pad then 1 else if pad ≤ i ∧ i < r+pad then 2 else 0

def right (r pad j : Nat) : UInt8 :=
  if j = 2*r+pad then 1 else if j < r+pad then 3 else 2

private theorem prepend (x : UInt8) (a b : List UInt8) :
    distance (x::a) b ≤ 1 + distance a b := by
  cases b with
  | nil => rw [symmetric _ [], symmetric a [], distance, distance]; simp [Nat.add_comm]
  | cons y ys => rw [distance]; exact Nat.min_le_left _ _

private theorem substitute (a b : List UInt8) (h : a.length ≤ b.length) :
    distance a b ≤ b.length := by
  induction a generalizing b with
  | nil => simp [distance]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have := ih ys (by simpa using h)
      rw [distance, List.length_cons]
      apply Nat.le_trans (Nat.min_le_right _ _)
      apply Nat.le_trans (Nat.min_le_right _ _)
      split <;> omega

private theorem align (f g : Nat → UInt8) (i j : Nat) (h : f i = g j) :
    distance (word f (i+1)) (word g (j+1)) ≤ distance (word f i) (word g j) := by
  rw [succ, succ, distance]
  apply Nat.le_trans (Nat.min_le_right _ _)
  apply Nat.le_trans (Nat.min_le_right _ _)
  simp [h]

private theorem cheap (r pad : Nat) :
    distance (word (left r pad) (2*r+pad+1)) (word (right r pad) (2*r+pad+1)) ≤ 2*r+pad := by
  have mid (k : Nat) (hk : k ≤ r) :
      distance (word (left r pad) (pad+k)) (word (right r pad) (r+pad+k)) ≤ r+pad := by
    induction k with
    | zero =>
      have := substitute (word (left r pad) pad) (word (right r pad) (r+pad)) (by simp)
      simpa using this
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      apply Nat.le_trans (align _ _ _ _ _) (ih (by omega))
      unfold left right
      simp [show pad+k ≠ r+pad by omega, show pad+k < r+pad by omega,
        show r+pad+k ≠ 2*r+pad by omega, show ¬r+pad+k < r+pad by omega]
  have drop (k : Nat) : distance (word (left r pad) (r+pad+1+k))
      (word (right r pad) (2*r+pad+1)) ≤ r+pad+k := by
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      apply Nat.le_trans (align _ _ _ _ (by simp [left,right]))
      simpa only [show pad+r = r+pad by omega, show r+pad+r = 2*r+pad by omega] using mid r (by omega)
    | succ k ih =>
      rw [← Nat.add_assoc, succ]
      exact Nat.le_trans (prepend _ _ _) (by omega)
  simpa only [show r+pad+1+r = 2*r+pad+1 by omega, show r+pad+r = 2*r+pad by omega] using drop r

/-- No fixed mask may omit this edge. There is no assumption of a particular
    schedule, tier of SIMD packing, or amount of computation inside the mask. -/
theorem necessary (r pad : Nat) (keep : Mask) (missed : keep (r+pad) (2*r+pad) = false) :
    distance (word (left r pad) (2*r+pad+1)) (word (right r pad) (2*r+pad+1)) <
    restricted keep (word (left r pad) (2*r+pad+1)) (word (right r pad) (2*r+pad+1)) := by
  have h := barrier (r+pad) (left r pad) (right r pad) keep (by
    intro i j ok eq
    unfold left right at eq
    split at eq <;> split at eq <;> simp_all <;> grind) (2*r+pad+1) (2*r+pad+1)
  have := cheap r pad
  omega

def diagonalBand (r : Nat) : Mask := fun i j => decide (i ≤ j+r ∧ j ≤ i+r)

private theorem substitutions (keep : Mask) (diag : ∀ i, keep i i = true)
    (a b : List UInt8) (h : a.length = b.length) : restricted keep a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [restricted, ← h]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using h
      have ok : keep xs.length ys.length = true := by rw [len, diag]
      have := ih ys len
      rw [restricted, ok, List.length_cons]
      simp only [ite_true]
      apply Nat.le_trans (Nat.min_le_right _ _)
      split <;> omega

/-- Exact minimum uniform radius. This concerns diagonal edges (not rounded
    tiles), exact scores (not traceback), and no second pass or certificate. -/
theorem sharp (n r : Nat) (hn : 0 < n) :
    (∀ a b : List UInt8, a.length = n → b.length = n →
      restricted (diagonalBand r) a b = distance a b) ↔ (n-1)/2 ≤ r := by
  constructor
  · intro ok
    apply Decidable.byContradiction
    intro h
    let k := (n-1)/2
    let pad := n-1-2*k
    have len : 2*k+pad+1 = n := by unfold pad k; omega
    have missed : diagonalBand r (k+pad) (2*k+pad) = false := by
      simp only [diagonalBand, decide_eq_false_iff_not]
      unfold k
      omega
    have bad := necessary k pad _ missed
    exact (Nat.ne_of_lt bad) (ok _ _ (by rw [size,len]) (by rw [size,len])).symm
  · intro bound a b ha hb
    have safe : Contains (diagonalBand r) r := fun _ _ l u => decide_eq_true ⟨l,u⟩
    by_cases fits : distance a b ≤ 2*r+1
    · exact preserve safe a b (by omega) (by omega)
    · have sub := substitutions (diagonalBand r) (by intro i; simp [diagonalBand]) a b (by omega)
      have := lower (diagonalBand r) a b
      omega

/-- The radius used by a 46% speculative trial is not safe unconditionally,
    even after rounding every block outwards to a 64-row tile. -/
theorem needs_retry_750 :
    ∃ a b : List UInt8, a.length = 750 ∧ b.length = 750 ∧
      distance a b < restricted (tile 345 (fun i => i/64*64) (fun _ => 64)) a b := by
  exact ⟨_, _, by rw [size], by rw [size], necessary 374 1 _ (by decide)⟩

end FormLang.MyersBarrier
