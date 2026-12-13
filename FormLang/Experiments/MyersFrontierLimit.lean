import FormLang.Experiments.MyersFrontier
import FormLang.Experiments.MyersBarrier

/-! A limit on shrinking a cut while relying on the unchanged acceptance test. -/
namespace FormLang.MyersFrontierLimit
open MyersUnary MyersCorridor MyersBarrier

-- Axial moves are always available. Erasing a row can turn a diagonal
-- into an insertion, so it can increase the optimum by at most one.
private theorem add_row (k : Mask) (a b : List UInt8) (x : UInt8) :
    restricted k (x::a) b ≤ 1 + restricted k a b := by
  cases b with
  | nil => cases a <;> simp [restricted, Nat.add_comm]
  | cons y ys => rw [restricted]; split <;> omega

private theorem erase_col (k : Mask) (a b : List UInt8) (x : UInt8) :
    restricted k a b ≤ 1 + restricted k a (x::b) := by
  induction a with
  | nil => simp [restricted]; omega
  | cons y ys ih =>
    have h := add_row k ys b y
    rw [restricted.eq_3 k y ys x b]
    cases e : k ys.length b.length <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem same (k : Mask) (diag : ∀ i, k i i = true)
    (a b : List UInt8) (h : a.length = b.length) (x : UInt8) :
    restricted k (x::a) (x::b) = restricted k a b := by
  have col := erase_col k a b x
  have row := MyersFrontier.envelope k a b [x] []
  simp only [List.singleton_append, List.nil_append, List.length_cons] at row
  rw [restricted, h, diag]
  simp only [ite_true, Nat.zero_add]
  omega

private theorem diagonal_score (k : Mask) (diag : ∀ i, k i i = true)
    (a b : List UInt8) (h : a.length = b.length) : restricted k a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [restricted, ← h]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using h
      have bound := ih ys len
      rw [restricted, len, diag]
      simp only [ite_true, List.length_cons]
      apply Nat.le_trans (Nat.min_le_right _ _)
      split <;> omega

/-- For any r and any amount of common trailing padding in forward order,
    omitting the marker can yield a wrong answer *inside* the trial threshold.
    This is not an impossibility theorem for methods with extra certificates. -/
theorem false_accept (r : Nat) (tail : List UInt8) (k : Mask)
    (diag : ∀ i, k i i = true) (miss : k r (2*r) = false) :
    ∃ a b : List UInt8, a.length = 2*r+1+tail.length ∧ b.length = a.length ∧
      distance a b < restricted k a b ∧ restricted k a b ≤ 2*r+1 := by
  induction tail with
  | nil =>
    let a := word (left r 0) (2*r+0+1)
    let b := word (right r 0) (2*r+0+1)
    have bad := necessary r 0 k (by simpa using miss)
    have h : a.length = b.length := by rw [size, size]
    refine ⟨a,b,by rw [size]; rfl,h.symm,bad,?_⟩
    exact Nat.le_trans (diagonal_score k diag a b h) (by rw [size]; omega)
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,less,small⟩ := ih
    refine ⟨x::a,x::b,by simp [ha,Nat.add_assoc],by simp [hb],?_⟩
    rw [same k diag a b hb.symm x]
    refine ⟨?_,small⟩
    rw [distance]
    apply Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    apply Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    simpa using less

end FormLang.MyersFrontierLimit
