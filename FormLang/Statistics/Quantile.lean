import FormLang.Statistics.Finite
import FormLang.Refine

namespace FormLang.Statistics.Law
variable {α : Type} (d : Law α) (x : α → Nat) (r : Risk)

private def ceiling (x : α → Nat) : Dist α → Nat
  | [] => 0
  | a::xs => max (x a.2) (ceiling x xs)

private theorem ceiling_mass (xs : Dist α) (n : Nat) (h : ceiling x xs ≤ n) :
    xs.mass (fun a => decide (n < x a)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [ceiling,Nat.max_le] at h
    have z := ih h.2
    simp only [Dist.mass,List.map_cons,List.foldr_cons] at z ⊢
    rw [z]; simp [Nat.not_lt_of_ge h.1]

/-- Search among observed values rather than enumerating the numeric range.
If a bound holds at b, it also holds at the largest observed value ≤ b
(or zero). This handles gaps, ties and zero-weight rows. -/
private def below (x : α → Nat) (b : Nat) : Dist α → Nat
  | [] => 0
  | a::xs => if x a.2 ≤ b then max (x a.2) (below x b xs) else below x b xs

private theorem below_spec (b : Nat) (xs : Dist α) :
    below x b xs ≤ b ∧ (below x b xs = 0 ∨ ∃ a ∈ xs, x a.2 = below x b xs) ∧
    ∀ a ∈ xs, x a.2 ≤ b → x a.2 ≤ below x b xs := by
  induction xs with
  | nil => simp [below]
  | cons a xs ih =>
    rw [below]
    have old : below x b xs = 0 ∨ ∃ v ∈ a::xs, x v.2 = below x b xs := by
      rcases ih.2.1 with z|⟨v,m,e⟩
      · exact .inl z
      exact .inr ⟨v,List.mem_cons_of_mem _ m,e⟩
    split
    · next h =>
      refine ⟨Nat.max_le.mpr ⟨h,ih.1⟩,?_,?_⟩
      · by_cases le : x a.2 ≤ below x b xs
        · rw [Nat.max_eq_right le]; exact old
        · exact .inr ⟨a,by simp,(Nat.max_eq_left (by omega)).symm⟩
      · intro v m hv
        rcases List.mem_cons.mp m with rfl|m
        · exact Nat.le_max_left _ _
        exact Nat.le_trans (ih.2.2 _ m hv) (Nat.le_max_right _ _)
    · next h =>
      refine ⟨ih.1,old,?_⟩
      intro v m hv
      rcases List.mem_cons.mp m with rfl|m
      · contradiction
      exact ih.2.2 _ m hv

private theorem lower_tail (b : Nat) (h : d.Tail x b r) : d.Tail x (below x b d.data) r := by
  have eq : d.data.mass (fun i => decide (below x b d.data < x i)) =
      d.data.mass (fun i => decide (b < x i)) := by
    unfold Dist.mass
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨le,_,greatest⟩ := below_spec x b d.data
    by_cases h : x a.2 ≤ b
    · simp [Nat.not_lt_of_ge h,Nat.not_lt_of_ge (greatest _ ha h)]
    · simp [Nat.lt_of_not_ge h,Nat.lt_of_le_of_lt le (Nat.lt_of_not_ge h)]
  unfold Tail AtMost at *
  rw [eq]; exact h

private def search (good : Nat → Bool) (z : Nat) : List Nat → Nat
  | [] => z
  | b::bs => if good b then min b (search good z bs) else search good z bs

private theorem search_spec (good : Nat → Bool) (z : Nat) (hz : good z) (bs : List Nat) :
    good (search good z bs) ∧ ∀ b ∈ bs, good b → search good z bs ≤ b := by
  induction bs with
  | nil => simp [search,hz]
  | cons a as ih =>
    rw [search]; split
    · next ha =>
      constructor
      · cases Nat.le_total a (search good z as) with
        | inl h => rw [Nat.min_eq_left h]; exact ha
        | inr h => rw [Nat.min_eq_right h]; exact ih.1
      · intro b m hb
        rcases List.mem_cons.mp m with rfl|m
        · exact Nat.min_le_left _ _
        exact Nat.le_trans (Nat.min_le_right _ _) (ih.2 _ m hb)
    · refine ⟨ih.1,?_⟩
      intro b m hb
      rcases List.mem_cons.mp m with rfl|m
      · contradiction
      exact ih.2 _ m hb

def quantile := search (fun b => decide (d.Tail x b r)) (ceiling x d.data)
  (0 :: d.data.map fun a => x a.2)

theorem quantile_le_iff (b : Nat) : d.quantile x r ≤ b ↔ d.Tail x b r := by
  have upper : d.Tail x (ceiling x d.data) r := by
    unfold Tail AtMost
    rw [ceiling_mass _ _ _ (Nat.le_refl _),Nat.mul_zero]; exact Nat.zero_le _
  have h := search_spec (fun b => decide (d.Tail x b r)) _ (decide_eq_true upper)
    (0 :: d.data.map fun a => x a.2)
  constructor
  · intro hb
    exact transfer (of_decide_eq_true h.1) (fun _ ha => Nat.le_trans ha hb)
  · intro ok
    refine Nat.le_trans (h.2 _ ?_ (decide_eq_true (lower_tail d x r b ok))) (below_spec x b d.data).1
    rcases (below_spec x b d.data).2.1 with z|⟨a,m,e⟩
    · exact List.mem_cons.mpr (.inl z)
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a,m,e⟩))

/-- Refinement transfers the entire quantile, not just an upper bound. -/
theorem compiled {R : Type} {I L : Iface R} (A : Impl I L) (p : Prog I.Op I.St)
    (worlds : Law L.St) (k : R) :
    worlds.quantile (fun t => (cost L (A.compile p) t).get k) r =
      (worlds.map A.abs).quantile (fun s => (cost I p s).get k) r := by
  have equiv (b : Nat) : worlds.Tail (fun t => (cost L (A.compile p) t).get k) b r ↔
      (worlds.map A.abs).Tail (fun s => (cost I p s).get k) b r := by
    simp [Tail,map_iff,Function.comp_def,A.cost_compile]
  apply Nat.le_antisymm
  · rw [quantile_le_iff,equiv,← quantile_le_iff]; exact Nat.le_refl _
  · rw [quantile_le_iff,← equiv,← quantile_le_iff]; exact Nat.le_refl _

end FormLang.Statistics.Law
