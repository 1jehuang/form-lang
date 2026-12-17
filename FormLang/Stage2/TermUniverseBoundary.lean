import FormLang.Stage2.TermUniverseFinite

/-!
# Exact boundary of the finite-table graph at a positive universe

A continuous observation of the tag distinguishes universe codes from
other decoded types. It is a scalar family on every positive universe,
yet is not scalar on arbitrary raw realizers. This separates total-family
formation from the formation demanded by `Model`. The counterexample is
to the graph `Tables.graph`, not to model existence.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra SeparatedAlgebra

variable {x y a b : D} {P : Prop} {n : Nat}

private theorem near_eq (e : x = y) : Near x y := by
  cases e
  exact .inl (le_refl _)

private theorem whole_of_formula (h : Formula x P)
    (eq : x = pair (instanceD.univ (n+1)) b) : ∀ z, mem (app b z) (instanceD.univ 0) := by
  induction h with
  | atom => exact False.elim (bit_not_pair (near_eq eq))
  | pi dom _ =>
    obtain ⟨args, _⟩ := base.prod_inj eq
    exact False.elim (dom.not_sort (near_eq args))
  | quant sh _ =>
    obtain ⟨args, _⟩ := base.prod_inj eq
    exact False.elim (sh.not_high (near_eq args))
  | high fam =>
    obtain ⟨_, rfl⟩ := base.prod_inj eq
    exact fun z => (fam z).sorted
  | @join u v _ _ _ l r =>
    have up : pair (instanceD.univ (n+1)) b ≤ unionD u v := by rw [eq]; exact le_refl _
    have down : unionD u v ≤ pair (instanceD.univ (n+1)) b := by rw [eq]; exact le_refl _
    rcases pair_prime up with h | h
    · exact l (le_antisymm (le_trans (into_union_left _ _) down) h)
    · exact r (le_antisymm (le_trans (into_union_right _ _) down) h)

/-- Even the presence of arbitrary joins adds no implicitly sorted
non-total family to this special case. -/
theorem high_iff : mem (pair (instanceD.univ (n+1)) b) (instanceD.univ 0) ↔
    ∀ z, mem (app b z) (instanceD.univ 0) :=
  ⟨fun h => whole_of_formula (formula_of_sorted h) rfl, high n⟩

private def Low (x : D) := (∃ t, x.has t) ∧ ∀ t, x.has t → t.color < 3

private theorem low_pair (a b : D) : Low (pair a b) := by
  refine ⟨pair_hit a b, ?_⟩
  intro t ht
  rw [pair_color ht]
  decide

private theorem low_formula (p : Formula x P) : Low x := by
  induction p with
  | atom v =>
    refine ⟨⟨.atom v.toNat, rfl⟩, ?_⟩
    intro t ht
    have eq : t.color = v.toNat := ht
    have := bit_low v
    omega
  | pi | quant | high => exact low_pair _ _
  | join _ _ l r =>
    obtain ⟨t, ht⟩ := l.1
    exact ⟨⟨t, .inl ht⟩, fun u hu => hu.elim (l.2 u) (r.2 u)⟩

/-- A monotone observation, not a total procedure deciding whether `x`
is a universe. Ambiguous raw inputs may give both colors or neither. -/
def observe (x : D) : D where
  has t := ∃ u, x.has u ∧ t.color = if u.color < 3 then 0 else 1
  closed h e := by
    obtain ⟨u, hu, r⟩ := e
    exact ⟨u, hu, h.color_eq.symm.trans r⟩

def detector := lam observe

theorem detected (x : D) : app detector x = observe x := by
  apply app_lam
  rintro a t ⟨u, hu, r⟩
  exact ⟨[u], fun s hs => List.mem_singleton.mp hs ▸ hu,
    fun _ h => ⟨u, h u (.head _), r⟩⟩

private theorem detect_low (h : Low x) : app detector x = bit false := by
  rw [detected]
  apply D.ext
  intro t
  constructor
  · rintro ⟨u, hu, e⟩
    rw [ite_eq_left (h.2 u hu)] at e
    exact e
  · intro e
    obtain ⟨u, hu⟩ := h.1
    exact ⟨u, hu, by rw [ite_eq_left (h.2 u hu)]; exact e⟩

theorem detect_sort (n : Nat) : app detector (instanceD.univ n) = bit true := by
  rw [detected]
  apply D.ext
  intro t
  constructor
  · rintro ⟨u, hu, e⟩
    have eq : u.color = n+3 := hu
    rw [ite_eq_right (by omega)] at e
    exact e
  · intro e
    refine ⟨.atom (n+3), rfl, ?_⟩
    rw [ite_eq_right (by change ¬ n+3 < 3; omega)]
    exact e

theorem detector_sorted (h : mem x (instanceD.univ n)) : mem (app detector x) (instanceD.univ 0) := by
  obtain ⟨_, hx⟩ := (realizes_sort separated).mp h
  cases decode_level hx with
  | ground g =>
    obtain ⟨_, p, _⟩ := g
    rw [detect_low (low_formula p)]
    exact (Formula.atom false).sorted
  | sort => rw [detect_sort]; exact (Formula.atom true).sorted
  | @pi a b =>
    change mem (app detector (pair a b)) _
    rw [detect_low (low_pair _ _)]
    exact (Formula.atom false).sorted

/-- Both observations occur *inside* every positive universe. -/
theorem detector_varies (n : Nat) :
    ∃ x y, mem x (instanceD.univ (n+1)) ∧ mem y (instanceD.univ (n+1)) ∧
      ¬ mem K (app detector x) ∧ mem K (app detector y) := by
  refine ⟨bit false, instanceD.univ n, ?_, successor _, ?_, ?_⟩
  · exact (realizes_sort separated).mpr ⟨_, level_ground (G := graph)
      (X := fun _ => false = true) ⟨_, .atom false, rfl⟩ _⟩
  · rw [detect_low (low_formula (.atom false))]
    exact nontrivial.2.2.1 _
  · rw [detect_sort]
    exact nontrivial.2.2.2 _

/-- A genuinely nonconstant sorted family missing at *every* higher
universe. Its ordinary product membership equivalence still holds. -/
theorem positive_domain_gap (n : Nat) :
    mem (instanceD.univ (n+1)) (instanceD.univ (n+2)) ∧
    (∀ x, mem x (instanceD.univ (n+1)) → mem (app detector x) (instanceD.univ 0)) ∧
    ¬ mem (pair (instanceD.univ (n+1)) detector) (instanceD.univ 0) := by
  refine ⟨successor _, fun _ h => detector_sorted h, ?_⟩
  intro bad
  obtain ⟨x, y, _, _, hx, hy⟩ := detector_varies n
  have all (z : D) := formula_of_sorted (high_iff.mp bad z)
  have u := all (unionD x y)
  have l := (all x).agree u (.inl (mono_right detector (into_union_left _ _)))
  have r := (all y).agree u (.inl (mono_right detector (into_union_right _ _)))
  exact hx (l.mpr (r.mp hy))

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
