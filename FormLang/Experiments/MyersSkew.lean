import FormLang.Experiments.MyersCorridor

/-! Unequal-length, forward 64-row tiles for global unit-cost Levenshtein. -/
namespace FormLang.MyersSkew
open MyersUnary MyersCorridor

/-- Along an optimal path, each directional budget is nonincreasing.
The length lower bound charges a second unit for each unit of drift. -/
theorem preserve_skew {keep : Mask} {L R : Nat}
    (safe : ∀ i j, i ≤ j + L → j ≤ i + R → keep i j = true)
    (a b : List UInt8)
    (ab : distance a b + a.length ≤ 2*L+1+b.length)
    (ba : distance a b + b.length ≤ 2*R+1+a.length) :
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

private theorem add_head (x : UInt8) (u v : List UInt8) :
    distance (x::u) v ≤ 1 + distance u v := by
  cases v with
  | nil => rw [symmetric u, distance, distance]; omega
  | cons y ys => rw [distance]; exact Nat.min_le_left _ _

private theorem add_other (y : UInt8) (u v : List UInt8) :
    distance u (y::v) ≤ 1 + distance u v := by
  rw [symmetric, symmetric u v]
  exact add_head _ _ _

/-- Transfer an alignment into two accumulators, reversing the edits. -/
private theorem transfer (a b u v : List UInt8) :
    distance (a.reverse ++ u) (b.reverse ++ v) ≤ distance a b + distance u v := by
  induction a generalizing b u v with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, distance.eq_1]
    induction b generalizing v with
    | nil => simp
    | cons y ys ih =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      have := ih (y::v)
      have := add_other y u v
      omega
  | cons x xs outer =>
    induction b generalizing u v with
    | nil =>
      have h := outer [] (x::u) v
      rw [symmetric xs, distance.eq_1] at h
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.reverse_nil,
        List.nil_append, distance.eq_2] at h ⊢
      have := add_head x u v
      omega
    | cons y ys inner =>
      have del := outer (y::ys) (x::u) v
      have ins := inner u (y::v)
      have diag := outer ys (x::u) (y::v)
      have d := add_head x u v
      have i := add_other y u v
      have c : distance (x::u) (y::v) ≤ (if x = y then 0 else 1) + distance u v := by
        rw [distance]
        exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at del ins ⊢
      rw [distance.eq_3 x xs y ys]
      omega

theorem reverse_distance (a b : List UInt8) : distance a.reverse b.reverse = distance a b := by
  apply Nat.le_antisymm
  · simpa [distance.eq_1] using transfer a b [] []
  · simpa [distance.eq_1] using transfer a.reverse b.reverse [] []

/-- Substitute the shorter input, then insert the unpaired tail. -/
theorem upper (a b : List UInt8) (h : a.length ≤ b.length) : distance a b ≤ b.length := by
  induction a generalizing b with
  | nil => simp [distance]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have := ih ys (by simpa using h)
      rw [distance, List.length_cons]
      split <;> omega

/-- A row block starting at p includes columns in (p-L, p+64+R]. -/
def tile64 (L R : Nat) : Mask := fun i j =>
  let p := i / 64 * 64
  decide (p - L < j+1 ∧ j+1 ≤ p+64+R)

/-- The longer target requires extra width only on the right. Both margins
may be enlarged to accommodate other pairs in the same batch. -/
theorem forward_tile_exact (a b : List UInt8) (h : a.length ≤ b.length)
    (L R : Nat) (left : a.length / 2 ≤ L) (right : b.length - (a.length+1)/2 ≤ R) :
    restricted (tile64 L R) a.reverse b.reverse = distance a b := by
  have safe : ∀ i j, i ≤ j + L → j ≤ i + R → tile64 L R i j = true := by
    intro i j lo hi
    simp only [tile64, decide_eq_true_eq]
    omega
  have bound := upper a b h
  rw [← reverse_distance a b]
  apply preserve_skew safe <;> rw [reverse_distance, List.length_reverse, List.length_reverse] <;> omega

/-- Test each lane against both shared margins. A rejected lane must not
    be published; the driver can always replay the unrestricted grid. -/
theorem checked_tile (a b : List UInt8) (h : a.length ≤ b.length)
    (L R : Nat) (room : b.length - a.length ≤ R)
    (ok : restricted (tile64 L R) a.reverse b.reverse ≤
      b.length - a.length + 2 * min L (R - (b.length - a.length)) + 1) :
    restricted (tile64 L R) a.reverse b.reverse = distance a b := by
  have safe : ∀ i j, i ≤ j + L → j ≤ i + R → tile64 L R i j = true := by
    intro i j lo hi
    simp only [tile64, decide_eq_true_eq]
    omega
  have bound := Nat.le_trans (lower _ _ _) ok
  rw [← reverse_distance a b]
  apply preserve_skew safe <;> rw [List.length_reverse, List.length_reverse] <;> omega

end FormLang.MyersSkew
