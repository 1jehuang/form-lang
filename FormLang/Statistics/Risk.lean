import FormLang.Tail

/-! Finite family-wise risk in units of weight. Events denote failures.
The additive bounds allow arbitrary dependence and repeated comparisons. -/
namespace FormLang.Statistics
variable {α ι : Type} (d : Dist α)

theorem mass_union_inter (E F : α → Bool) :
    d.mass (fun x => E x || F x) + d.mass (fun x => E x && F x) =
      d.mass E + d.mass F := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [Dist.mass, List.map, List.foldr] at *
    by_cases he : E x.2 = true <;> by_cases hf : F x.2 = true <;> simp [he, hf] at * <;> omega

theorem mass_complement (E : α → Bool) :
    d.mass (fun x => !E x) + d.mass E = d.mass (fun _ => true) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [Dist.mass, List.map, List.foldr] at *
    by_cases he : E x.2 = true <;> simp [he] at * <;> omega

variable (tests : List ι) (failure : ι → α → Bool)

theorem union_bound :
    d.mass (fun x => tests.any (fun i => failure i x)) ≤
      (tests.map (fun i => d.mass (failure i))).sum := by
  induction tests with
  | nil => simp [Dist.mass_false]
  | cons i tail ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have := mass_union_inter d (failure i) (fun x => tail.any (fun j => failure j x))
    omega

theorem allocated_union_bound (budget : ι → Nat)
    (h : ∀ i ∈ tests, d.mass (failure i) ≤ budget i) :
    d.mass (fun x => tests.any (fun i => failure i x)) ≤ (tests.map budget).sum := by
  apply Nat.le_trans (union_bound d tests failure)
  induction tests with
  | nil => exact Nat.le_refl _
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem simultaneous_coverage (budget : ι → Nat) (cap : Nat)
    (h : ∀ i ∈ tests, d.mass (failure i) ≤ budget i)
    (spent : (tests.map budget).sum ≤ cap) :
    d.mass (fun _ => true) - cap ≤ d.mass (fun x => !(tests.any (fun i => failure i x))) := by
  have := allocated_union_bound d tests failure budget h
  have := mass_complement d (fun x => tests.any (fun i => failure i x))
  omega

/-- Bonferroni correction: round each share down to whole weight units. -/
theorem bonferroni (cap : Nat)
    (h : ∀ i ∈ tests, d.mass (failure i) ≤ cap / tests.length) :
    d.mass (fun x => tests.any (fun i => failure i x)) ≤ cap := by
  apply Nat.le_trans (allocated_union_bound d tests failure (fun _ => cap / tests.length) h)
  have constSum (n : Nat) (xs : List ι) : (xs.map (fun _ => n)).sum = xs.length * n := by
    induction xs with
    | nil => simp
    | cons i tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [constSum]
  exact Nat.mul_div_le _ _

/-- Cross multiplication avoids rounding. Normalization requires positive total mass. -/
def IndependentEvents (A B : α → Bool) : Prop :=
  0 < d.mass (fun _ => true) ∧
  d.mass (fun x => A x && B x) * d.mass (fun _ => true) = d.mass A * d.mass B

/-- Product budget for both failures, unlike the additive bound for either. -/
theorem independent_joint_bound (A B : α → Bool) (h : IndependentEvents d A B)
    {a b : Nat} (ha : d.mass A ≤ a) (hb : d.mass B ≤ b) :
    d.mass (fun x => A x && B x) ≤ (a * b) / d.mass (fun _ => true) := by
  apply (Nat.le_div_iff_mul_le h.1).mpr
  rw [h.2]
  exact Nat.mul_le_mul ha hb

/-- Reusing one fair coin twice gives joint probability 1/2, not 1/4. -/
theorem repeated_coin_exceeds_product :
    let coin : Dist Bool := [(1, true), (1, false)]
    coin.mass id * coin.mass id < coin.mass (fun x => x && x) * coin.mass (fun _ => true) := by
  decide

end FormLang.Statistics
