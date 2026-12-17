import FormLang.Stage2.TermUniverseSimple

/-!
# Recognizing finite domains at probes

The shape rule for a product observes its family only on the probes for
the input shape. It does not demand a constant family realizer. Whether
other arguments decode will be checked separately on actual typed domains.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra

variable {a b c d x y : D} {s t : Simple} {m n : Nat} {v w : Bool}

/-- A prime observation of a join is already present on one side. -/
def Prime (x : D) : Prop := ∀ {y z}, x ≤ unionD y z → x ≤ y ∨ x ≤ z

theorem prime_pair (a b : D) : Prime (pair a b) := fun h => pair_prime h

theorem prime_bit (v : Bool) : Prime (bit v) := fun h => tag_prime h

theorem prime_sort (n : Nat) : Prime (instanceD.univ n) := fun h => tag_prime h

theorem Prime.near (p : Prime x) (rel : Near x (unionD a b)) : Near x a ∨ Near x b := by
  rcases rel with h | h
  · exact (p h).imp Or.inl Or.inl
  · exact .inl (.inr (le_trans (into_union_left _ _) h))

theorem pair_near (rel : Near (pair a b) (pair c d)) : Near a c ∧ Near b d := by
  rcases rel with h | h
  · exact ⟨.inl (pair_le h).1, .inl (pair_le h).2⟩
  · exact ⟨.inr (pair_le h).1, .inr (pair_le h).2⟩

theorem sort_near (rel : Near (instanceD.univ m) (instanceD.univ n)) : m = n :=
  rel.elim instanceD.univ_le (fun h => (instanceD.univ_le h).symm)

theorem bit_near (rel : Near (bit v) (bit w)) : v = w :=
  rel.elim (fun h => bit_eq_of_tag (tag_le h)) (fun h => (bit_eq_of_tag (tag_le h)).symm)

theorem bit_not_sort : ¬ Near (bit v) (instanceD.univ n) := by
  have low := bit_low v
  rintro (h | h) <;> have := tag_le h <;> omega

theorem bit_not_pair : ¬ Near (bit v) (pair a b) := by
  have low := bit_low v
  rintro (h | h)
  · exact (Nat.ne_of_lt low) (tag_pair h)
  · exact (Nat.ne_of_lt low) (pair_tag h).symm

theorem pair_not_sort : ¬ Near (pair a b) (instanceD.univ n) :=
  fun h => h.elim (instanceD.prod_not_le_univ _ _ _) (instanceD.univ_not_le_prod _ _ _)

/-- A finite simple shape can be recognized before scalar decoding is
defined. Its probes depend only on the algebra, never on a graph of codes. -/
inductive Shape : D → Simple → Prop where
  | prop : Shape (instanceD.univ 0) .prop
  | arr {a b : D} {s t : Simple} : Shape a s → (∀ v, Shape (app b (s.probe v)) t) →
      Shape (pair a b) (.arr s t)

namespace Shape

theorem prime (h : Shape a s) : Prime a := by
  cases h with
  | prop => exact prime_sort _
  | arr => exact prime_pair _ _

theorem not_bit (h : Shape a s) : ¬ Near (bit v) a := by
  cases h with
  | prop => exact bit_not_sort
  | arr => exact bit_not_pair

theorem not_high (h : Shape a s) : ¬ Near a (instanceD.univ (n+1)) := by
  cases h with
  | prop => exact fun rel => Nat.zero_ne_add_one _ (sort_near rel)
  | arr => exact pair_not_sort

theorem agree (h : Shape a s) (k : Shape b t) (rel : Near a b) : s = t := by
  induction h generalizing b t with
  | prop =>
    cases k with
    | prop => rfl
    | arr => exact False.elim (pair_not_sort rel.flip)
  | @arr a f s u _ _ ih ik =>
    cases k with
    | prop => exact False.elim (pair_not_sort rel)
    | arr dom family =>
      obtain ⟨args, funs⟩ := pair_near rel
      cases ih dom args
      have eq := ik s.table.stock.first (family _) (near_app instanceD funs _)
      cases eq
      rfl

end Shape

namespace Simple

/-- A concrete instance of every shape, including every higher arrow. -/
def code : Simple → D
  | .prop => instanceD.univ 0
  | .arr s t => pair s.code (app K t.code)

theorem shape (s : Simple) : Shape s.code s := by
  induction s with
  | prop => exact .prop
  | arr s t ih ik => exact .arr ih fun _ => by rw [appK]; exact ik

end Simple
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
