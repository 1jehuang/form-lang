import FormLang.Stage2.TermUniverseShape

/-!
# Join-saturated scalar observations

Products over a recognized finite shape are tested at its canonical
representatives. The rule for larger universes additionally admits a
family certified over the whole carrier. It does not assert that all
families sorted on a large universe have such a certificate.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra SeparatedAlgebra

inductive Formula : Scalars where
  | atom (v) : Formula (bit v) (v = true)
  | pi {a b P} {Q : D → Prop} : Formula a P → (P → ∀ x, Formula (app b x) (Q x)) →
      Formula (pair a b) (P → ∀ x, Q x)
  | quant {a b} {s : Simple} {Q : s.Value → Prop} : Shape a s →
      (∀ v, Formula (app b (s.probe v)) (Q v)) → Formula (pair a b) (∀ v, Q v)
  | high {b n} {Q : D → Prop} : (∀ x, Formula (app b x) (Q x)) →
      Formula (pair (instanceD.univ (n+1)) b) (∀ x, Q x)
  | join {x y P} : Formula x P → Formula y P → Formula (unionD x y) P

variable {x y a b : D} {P Q : Prop} {s : Simple} {n : Nat}

namespace Formula

theorem not_sort (h : Formula x P) : ¬ Near x (instanceD.univ n) := by
  induction h with
  | atom => exact bit_not_sort
  | pi | quant | high => exact pair_not_sort
  | join _ _ ih ik =>
    exact fun e => (Prime.near (prime_sort _) e.flip).elim (fun r => ih r.flip) (fun r => ik r.flip)

theorem not_shape (h : Formula x P) (k : Shape y s) : ¬ Near x y := by
  induction h generalizing y s with
  | atom => exact k.not_bit
  | pi _ _ ih _ =>
    cases k with
    | prop => exact pair_not_sort
    | arr dom _ => exact fun r => ih dom (pair_near r).1
  | @quant _ _ t _ shape _ ih =>
    cases k with
    | prop => exact pair_not_sort
    | arr dom family =>
      intro r
      obtain ⟨args, funs⟩ := pair_near r
      cases shape.agree dom args
      exact ih t.table.stock.first (family _) (near_app instanceD funs _)
  | high =>
    cases k with
    | prop => exact pair_not_sort
    | arr dom _ => exact fun r => dom.not_high (pair_near r).1.flip
  | join _ _ ih ik =>
    exact fun r => (Prime.near k.prime r.flip).elim (fun e => ih k e.flip) (fun e => ik k e.flip)

/-- Pass through a join on the right of a comparison. -/
private theorem join_right {z : D} (p : Prime x) (l : Near x y → P = Q)
    (r : Near x z → P = Q) (rel : Near x (unionD y z)) : P = Q :=
  (p.near rel).elim l r

private theorem join_left {z : D}
    (ih : ∀ {u R}, Formula u R → Near x u → P = R)
    (ik : ∀ {u R}, Formula u R → Near y u → P = R)
    (k : Formula z Q) (rel : Near (unionD x y) z) : P = Q := by
  have via {u R} (p : Prime u) (hu : Formula u R) (e : Near (unionD x y) u) : P = R :=
    (p.near e.flip).elim (fun f => ih hu f.flip) (fun f => ik hu f.flip)
  induction k with
  | atom v => exact via (prime_bit v) (.atom v) rel
  | pi dom fam => exact via (prime_pair _ _) (.pi dom fam) rel
  | quant shape fam => exact via (prime_pair _ _) (.quant shape fam) rel
  | high fam => exact via (prime_pair _ _) (.high fam) rel
  | join u v iu _ =>
    rcases rel with le | le
    · exact ih (.join u v) (.inl (le_trans (into_union_left _ _) le))
    · exact iu (.inr (le_trans (into_union_left _ _) le))

/-- The semantic proposition remains unique even after arbitrarily many
finite joins of equal-truth observations. -/
theorem agree (h : Formula x P) (k : Formula y Q) (rel : Near x y) : P = Q := by
  induction h generalizing y Q with
  | atom v =>
    induction k with
    | atom w => cases bit_near rel; rfl
    | pi | quant | high => exact False.elim (bit_not_pair rel)
    | join _ _ l r => exact join_right (prime_bit v) l r rel
  | pi dom _ ih ik =>
    induction k with
    | atom => exact False.elim (bit_not_pair rel.flip)
    | pi dom' fam' =>
      obtain ⟨args, funs⟩ := pair_near rel
      cases ih dom' args
      exact propext ⟨fun f p x => ik p x (fam' p x) (near_app instanceD funs x) ▸ f p x,
        fun f p x => (ik p x (fam' p x) (near_app instanceD funs x)).symm ▸ f p x⟩
    | quant sh _ => exact False.elim (dom.not_shape sh (pair_near rel).1)
    | high => exact False.elim (dom.not_sort (pair_near rel).1)
    | join _ _ l r => exact join_right (prime_pair _ _) l r rel
  | quant sh _ ih =>
    induction k with
    | atom => exact False.elim (bit_not_pair rel.flip)
    | pi dom _ => exact False.elim (dom.not_shape sh (pair_near rel).1.flip)
    | quant sh' fam' =>
      obtain ⟨args, funs⟩ := pair_near rel
      cases sh.agree sh' args
      exact propext ⟨fun f v => ih v (fam' v) (near_app instanceD funs _) ▸ f v,
        fun f v => (ih v (fam' v) (near_app instanceD funs _)).symm ▸ f v⟩
    | high => exact False.elim (sh.not_high (pair_near rel).1)
    | join _ _ l r => exact join_right (prime_pair _ _) l r rel
  | high _ ih =>
    induction k with
    | atom => exact False.elim (bit_not_pair rel.flip)
    | pi dom _ => exact False.elim (dom.not_sort (pair_near rel).1.flip)
    | quant sh _ => exact False.elim (sh.not_high (pair_near rel).1.flip)
    | high fam =>
      have funs := (pair_near rel).2
      exact propext ⟨fun f x => ih x (fam x) (near_app instanceD funs _) ▸ f x,
        fun f x => (ih x (fam x) (near_app instanceD funs _)).symm ▸ f x⟩
    | join _ _ l r => exact join_right (prime_pair _ _) l r rel
  | join _ _ ih ik => exact join_left ih ik k rel

/-- Constant represented families suffice for the table language. -/
theorem coherent : Coherent Formula where
  atom := .atom
  arrow := by
    intro x y P Q p q
    have eq : (P → ∀ _ : D, Q) = (P → Q) :=
      propext ⟨fun h e => h e K, fun h e _ => h e⟩
    exact (congrArg (Formula (implies x y)) eq).mp
      (.pi (Q := fun _ => Q) p fun _ _ => by rw [appK]; exact q)
  agree := agree
  union := .join

end Formula

def graph : Graph D := fun x X => ∃ P, Formula x P ∧ X = fun _ => P

theorem separated : instanceD.Separated graph where
  functional := by
    rintro x X Y ⟨P, p, rfl⟩ ⟨Q, q, rfl⟩
    cases p.agree q (.inl (le_refl _))
    rfl
  noSort := by
    rintro n X ⟨_, p, _⟩
    exact p.not_sort (.inl (le_refl _))

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
