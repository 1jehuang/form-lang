import FormLang.Stage2.TermUniverseFormation

/-!
# Exact shell formation and its typed boundary

In the signed graph the extra tests on a positive sort are necessary,
not just a sufficient criterion. A continuous operation can change a
family on one of those extra tests without changing it at any actual
argument, even for a constant family. This obstructs *this graph*, not
the model laws in isolation.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra SeparatedAlgebra

variable {a b x : D} {n i j : Nat} {X : D → Prop} {s : Sign}

private theorem shell_tests (h : Signal x s) (eq : x = pair (instanceD.univ (n+1)) b)
    (scalar : s ≠ .pos) : ∀ y, Window.possibleCode n y → mem (app b y) (instanceD.univ 0) := by
  induction h with
  | point | sort | pi => exact False.elim (scalar rfl)
  | atom v =>
    have near : Near (bit v) (pair (instanceD.univ (n+1)) b) := .inl (by rw [eq]; exact le_refl _)
    exact False.elim (bit_not_pair near)
  | imp dom fam =>
    obtain ⟨h, rfl⟩ := base.prod_inj eq
    have pos := dom.holds (.high n) (.inl (h ▸ le_refl _))
    exact fun y _ => scalar_sorted (fam pos y)
  | quant sh fam =>
    obtain ⟨h, rfl⟩ := base.prod_inj eq
    cases sh.agree (.high n) (.inl (h ▸ le_refl _))
    exact fun y hy => scalar_sorted (fam y hy)
  | @join u v _ _ _ l r =>
    have up : pair (instanceD.univ (n+1)) b ≤ unionD u v := by rw [eq]; exact le_refl _
    have down : unionD u v ≤ pair (instanceD.univ (n+1)) b := by rw [eq]; exact le_refl _
    rcases pair_prime up with h | h
    · exact l (le_antisymm (le_trans (into_union_left _ _) down) h) scalar
    · exact r (le_antisymm (le_trans (into_union_right _ _) down) h) scalar

/-- Exact criterion for a positive universe as the domain. -/
theorem shell_iff : mem (pair (instanceD.univ (n+1)) b) (instanceD.univ 0) ↔
    ∀ y, Window.possibleCode n y → mem (app b y) (instanceD.univ 0) :=
  ⟨fun h => shell_tests (scalar_of_sorted h) rfl (by intro e; cases e), shell n⟩

/-- Prior stages never create new codes at an earlier level. -/
theorem restrict (le : i ≤ n) (h : tower n i a X) : atLevel i a X := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero le; exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le le with e | lt
    · subst i; exact h
    cases h with
    | prior p q => exact ih p q
    | point | sort | pi => exact False.elim (Nat.lt_irrefl _ lt)

/-- Inside a positive universe, a product has a sorted domain within
its level bound. This fails for the raw pairs allowed by `possibleCode`. -/
theorem pair_domain (h : mem (pair a b) (instanceD.univ (n+1))) :
    ∃ i, i ≤ n+1 ∧ mem a (instanceD.univ i) := by
  obtain ⟨Z, h⟩ := sorted.mp h
  change Stage n (tower n) (n+1) (pair a b) Z at h
  generalize eq : pair a b = c at h
  cases h with
  | prior le => exact False.elim (Nat.not_succ_le_self _ le)
  | point => exact False.elim (base.prod_ne_top _ _ eq)
  | sort => exact False.elim (base.prod_ne_univ _ _ _ eq)
  | pi _ _ dom =>
    obtain ⟨rfl, _⟩ := base.prod_inj eq
    have le := stage_bound dom
    exact ⟨_, le, sorted.mpr ⟨_, restrict le dom⟩⟩

theorem near_univ (h : mem a (instanceD.univ i)) (cmp : Near a (instanceD.univ j)) :
    i = j+1 := by
  cases i with
  | zero => exact False.elim ((scalar_of_sorted h).not_sort cmp)
  | succ =>
    rcases upper (sorted.mp h) with rfl | rfl | ⟨_, _, rfl⟩
    · exact False.elim (bit_not_sort cmp)
    · cases sort_near cmp; rfl
    · exact False.elim (pair_not_sort cmp)

private def inspect (n : Nat) := lam fun a => app K (test (.atom (n+4)) a)

private theorem inspect_pair (a b : D) :
    (app (pair a b) (inspect n)).has (.atom 2) ↔ instanceD.univ (n+1) ≤ a := by
  rw [projected, inspect, app_lam (.app (.const K) (continuous .id _)), appK]
  exact ⟨fun h => tag_below.mpr h.2, fun h => ⟨rfl, tag_below.mp h⟩⟩

private theorem inspect_misses (h : mem x (instanceD.univ (n+1))) :
    ¬ (app x (inspect n)).has (.atom 2) := by
  rcases upper (sorted.mp h) with rfl | rfl | ⟨a, b, rfl⟩
  · rw [show bit true = tag 1 from rfl, app_tag]
    exact Nat.succ_ne_self 1
  · rw [show instanceD.univ n = tag (n+3) from rfl, app_tag]
    change ¬ 2 = n+3
    omega
  · intro hit
    obtain ⟨i, le, dom⟩ := pair_domain h
    have := near_univ dom (.inr ((inspect_pair _ _).mp hit))
    omega

private def extra (n : Nat) (x : D) : D where
  has t := t.color = 3 ∧ (app x (inspect n)).has (.atom 2)
  closed h p := ⟨h.color_eq.symm.trans p.1, p.2⟩

private theorem extra_cont (n : Nat) : Continuous (extra n) := by
  intro x t hx
  obtain ⟨a, ha, force⟩ := Continuous.app .id (.const (inspect n)) x (.atom 2) hx.2
  exact ⟨a, ha, fun y hy => ⟨hx.1, force y hy⟩⟩

/-- Add the universe tag on detecting a domain which is itself at least
the universe being quantified over. The test is positive and finite. -/
def perturb (n : Nat) (b : D) := unionD b (lam (extra n))

theorem perturb_agrees (h : mem x (instanceD.univ (n+1))) : app (perturb n b) x = app b x := by
  rw [perturb, app_union, app_lam (extra_cont _)]
  have le : extra n x ≤ app b x := fun hit => False.elim (inspect_misses h hit.2)
  exact le_antisymm (union_le (le_refl _) le) (into_union_left _ _)

theorem perturb_fails (n : Nat) (b : D) :
    ¬ mem (pair (instanceD.univ (n+1)) (perturb n b)) (instanceD.univ 0) := by
  intro h
  have hit := shell_iff.mp h (pair (instanceD.univ (n+1)) K) (.inr (.inr ⟨_, _, rfl⟩))
  apply (scalar_of_sorted hit).not_sort (n := 0)
  rw [perturb, app_union, app_lam (extra_cont _)]
  exact .inr (fun t => .inr ⟨t, (inspect_pair _ _).mpr (le_refl _)⟩)

/-- Any actual family has an equal-on-arguments replacement that fails
formation in the signed graph. This includes all constant families. -/
theorem actual_gap (n : Nat) :
    mem (instanceD.univ (n+1)) (instanceD.univ (n+2)) ∧
    ∃ b, (∀ x, mem x (instanceD.univ (n+1)) → mem (app b x) (instanceD.univ 0)) ∧
      (∀ f, mem f (pair (instanceD.univ (n+1)) b)) ∧
      ¬ mem (pair (instanceD.univ (n+1)) b) (instanceD.univ 0) := by
  have eq (x : D) (hx : mem x (instanceD.univ (n+1))) :
      app (perturb n (app K instanceD.top)) x = instanceD.top :=
    (perturb_agrees hx).trans (appK _ _)
  have fam (x : D) (hx : mem x (instanceD.univ (n+1))) :
      mem (app (perturb n (app K instanceD.top)) x) (instanceD.univ 0) := by
    rw [eq x hx]; exact nontrivial.2.1
  refine ⟨successor _, _, fam, fun f => (product (successor _) fam).mpr ?_, perturb_fails _ _⟩
  intro x hx
  rw [eq x hx]
  exact nontrivial.2.2.2 _

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
