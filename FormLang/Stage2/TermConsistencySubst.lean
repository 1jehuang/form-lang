import FormLang.Stage2.TermRulesRewrite

/-!
# Open substitution for the term kernel

These are identities of the kernel's actual one-based operations, with no
scope or normality assumptions. In particular substitution commutes with
contraction even under a binder. This is needed both for confluence and for
preserving the result type of an application during substitution.
-/
namespace FormLang.Stage2.TermKernel.Term

variable {c d : Nat}

/-- A second shift whose cutoff falls in the first gap enlarges that gap. -/
theorem shift_fuse (t : Term) (n m : Nat) (lo : c ≤ d) (hi : d ≤ c + n) :
    (t.shift n c).shift m d = t.shift (n + m) c := by
  induction t generalizing c d with
  | sort => rfl
  | var i =>
    simp only [shift]
    congr 1
    split <;> split <;> omega
  | pi _ _ ha hb | lam _ _ ha hb =>
    simp only [shift, ha lo hi, hb (Nat.succ_le_succ lo) (by omega : d+1 ≤ c+1+n)]
  | app _ _ hf hx => simp only [shift, hf lo hi, hx lo hi]

/-- Commute two shifts, adjusting the higher cutoff for the lower gap. -/
theorem shift_comm (t : Term) (m n : Nat) (le : c ≤ d) :
    (t.shift m d).shift n c = (t.shift n c).shift m (d + n) := by
  induction t generalizing c d with
  | sort => rfl
  | var i =>
    simp only [shift]
    congr 1
    repeat
      first | split | omega
  | pi _ _ ha hb | lam _ _ ha hb =>
    simp only [shift, ha le, hb (Nat.succ_le_succ le), Nat.succ_add]
  | app _ _ hf hx => simp only [shift, hf le, hx le]

theorem shift_subst_cancel (t x : Term) (c : Nat) :
    (t.shift 1 c).subst x c = t := by
  induction t generalizing c with
  | sort => rfl
  | var i =>
    by_cases h : i ≤ c
    · simp [shift, subst, h]
    · simp [shift, subst, h, show ¬i+1 ≤ c by omega, show i ≠ c by omega]
  | pi _ _ ha hb | lam _ _ ha hb | app _ _ ha hb => simp only [shift, subst, ha, hb]

/-- A shift below the deleted binder also raises its index. -/
theorem subst_shift_low (t x : Term) (n : Nat) (le : c ≤ d) :
    (t.subst x d).shift n c = (t.shift n c).subst x (d + n) := by
  induction t generalizing c d with
  | sort => rfl
  | var i =>
    by_cases h : i ≤ c
    · simp [shift, subst, h, show i ≤ d by omega, show i ≤ d+n by omega]
    by_cases k : i ≤ d
    · simp [shift, subst, h, k]
    by_cases e : i = d + 1
    · subst i
      simp only [subst, shift, ite_eq_right h, ite_eq_right k, Nat.succ_add,
        ite_eq_right (by omega : ¬d+n+1 ≤ d+n)]
      exact shift_fuse x d n (Nat.zero_le c) (by omega)
    · simp only [shift, subst, ite_eq_right h, ite_eq_right k, ite_eq_right e,
        ite_eq_right (by omega : ¬i-1 ≤ c), ite_eq_right (by omega : ¬i+n ≤ d+n),
        ite_eq_right (by omega : i+n ≠ d+n+1)]
      exact congrArg var (by omega)
  | pi _ _ ha hb | lam _ _ ha hb =>
    simp only [shift, subst, ha le, hb (Nat.succ_le_succ le), Nat.succ_add]
  | app _ _ hf hx => simp only [shift, subst, hf le, hx le]

/-- A shift above the deleted binder acts on the inserted term too. -/
theorem subst_shift_high (t x : Term) (n d c : Nat) :
    (t.subst x c).shift n (d+c) = (t.shift n (d+c+1)).subst (x.shift n d) c := by
  induction t generalizing c with
  | sort => rfl
  | var i =>
    by_cases h : i ≤ c
    · simp [shift, subst, h, show i ≤ d+c by omega, show i ≤ d+c+1 by omega]
    by_cases e : i = c+1
    · simp only [shift, subst, ite_eq_right h, ite_eq_left e, ite_eq_left (by omega : i ≤ d+c+1)]
      exact (shift_comm x n c (Nat.zero_le d)).symm
    by_cases k : i ≤ d+c+1
    · simp [shift, subst, h, e, k, show i-1 ≤ d+c by omega]
    · simp only [shift, subst, ite_eq_right h, ite_eq_right e, ite_eq_right k,
        ite_eq_right (by omega : ¬i+n ≤ c), ite_eq_right (by omega : i+n ≠ c+1),
        ite_eq_right (by omega : ¬i-1 ≤ d+c)]
      exact congrArg var (by omega)
  | pi _ _ ha hb | lam _ _ ha hb =>
    simp only [shift, subst, ha]
    congr 1
    exact hb (c+1)
  | app _ _ ha hb => simp only [shift, subst, ha, hb]

/-- Substitute in a beta contractum by first substituting in the body and
argument. `c` counts intervening binders in the body. -/
theorem subst_subst (t x y : Term) (d c : Nat) :
    (t.subst x c).subst y (d+c) = (t.subst y (d+c+1)).subst (x.subst y d) c := by
  induction t generalizing c with
  | sort => rfl
  | var i =>
    by_cases h : i ≤ c
    · simp [subst, h, show i ≤ d+c by omega, show i ≤ d+c+1 by omega]
    by_cases e : i = c+1
    · simp only [subst, ite_eq_right h, ite_eq_left e, ite_eq_left (by omega : i ≤ d+c+1)]
      exact (subst_shift_low x y c (Nat.zero_le d)).symm
    by_cases k : i ≤ d+c+1
    · simp [subst, h, e, k, show i-1 ≤ d+c by omega]
    by_cases atY : i = d+c+1+1
    · subst i
      simp [subst, h, k, show d+c+1 ≠ c by omega, Nat.not_succ_le_self]
      rw [← shift_fuse y (d+c) 1 (Nat.zero_le c) (by omega), shift_subst_cancel]
    · simp only [subst, ite_eq_right h, ite_eq_right e, ite_eq_right k, ite_eq_right atY,
        ite_eq_right (by omega : ¬i-1 ≤ d+c), ite_eq_right (by omega : i-1 ≠ d+c+1),
        ite_eq_right (by omega : ¬i-1 ≤ c), ite_eq_right (by omega : i-1 ≠ c+1)]
  | pi _ _ ha hb | lam _ _ ha hb =>
    simp only [subst, ha]
    congr 1
    exact hb (c+1)
  | app _ _ ha hb => simp only [subst, ha, hb]

end FormLang.Stage2.TermKernel.Term
