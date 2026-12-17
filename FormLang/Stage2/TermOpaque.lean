import FormLang.Stage2.TermOpaqueSeparation

/-!
# A separated algebra with opaque products

Labels 0, 1, 2 and `i+3` name the product constructor, bottom, top and
universe `i` respectively. They are ordinary projections, not fixed
realizers. Equality over all environments separates products, yet in a
single environment all products have the same value while the two bits
remain distinct. Pointwise application prevents a represented decoder
from recovering even their constant families' diagonal values.

This is an algebra of computations, not an interpretation of membership.
No claim is made here that the bits are sorted or that a full `Model`
exists. The obstruction concerns represented operations, not external
inversion of the injective constructor.
-/
namespace FormLang.Stage2.TermKernel.TermOpaque

/-- All computational laws hold without a decoder assumption. -/
def algebra : SeparatedAlgebra D where
  app := D.app
  K := D.K
  S := D.S
  appK := D.appK
  appS := D.appS
  extensional := D.extensional
  univ i := D.proj (i+3)
  bot := D.proj 1
  top := D.proj 2
  prodCode := D.proj 0
  univ_inj h := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (D.proj_inj h)))
  prod_inj := D.proj_inj₂
  bot_ne_top h := Nat.succ_ne_self 1 (D.proj_inj h.symm)
  univ_ne_bot _ h := Nat.succ_ne_zero _ (Nat.succ.inj (D.proj_inj h))
  univ_ne_top _ h := Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj (D.proj_inj h)))
  prod_ne_bot := D.head_ne (Ne.symm (Nat.succ_ne_zero _))
  prod_ne_top := D.head_ne (Ne.symm (Nat.succ_ne_zero _))
  prod_ne_univ a b _ := D.head_ne (Ne.symm (Nat.succ_ne_zero _)) a b

/-- All products collapse when the head is assigned the constant tag 0. -/
theorem eval_prod (a b : D) :
    (algebra.prod a b).eval TermAlgebra.tag = TermAlgebra.tag 0 := D.eval_head 0 a b

/-- Even a decoder using the product variable internally must respect this
collapse: its own value is evaluated at the same assignment both times. -/
theorem eval_decoder (d a b c e : D) :
    (algebra.app d (algebra.prod a b)).eval TermAlgebra.tag =
      (algebra.app d (algebra.prod c e)).eval TermAlgebra.tag := by
  change TermAlgebra.app (d.eval TermAlgebra.tag) ((algebra.prod a b).eval TermAlgebra.tag) =
    TermAlgebra.app (d.eval TermAlgebra.tag) ((algebra.prod c e).eval TermAlgebra.tag)
  rw [eval_prod, eval_prod]

/-- A represented constant family. -/
def fn (c : D) : D := algebra.app algebra.K c

/-- Already the two constant families defeat uniform diagonal evaluation. -/
theorem no_decoder_constants (a : D) :
    ¬ ∃ d : D, ∀ c, c = algebra.bot ∨ c = algebra.top →
      algebra.app d (algebra.prod a (fn c)) = algebra.app (fn c) (algebra.prod a (fn c)) := by
  rintro ⟨d, h⟩
  have eq := eval_decoder d a (fn algebra.bot) a (fn algebra.top)
  rw [h _ (.inl rfl), h _ (.inr rfl), fn, fn, algebra.appK, algebra.appK] at eq
  exact Nat.succ_ne_self 1 (TermAlgebra.tag_inj eq.symm)

/-- In particular a restriction to admissible predicates cannot help if
both constant families are admissible. Admissibility itself is external. -/
theorem no_decoder_on (a : D) {P : D → Prop}
    (bot : P (fn algebra.bot)) (top : P (fn algebra.top)) :
    ¬ ∃ d : D, ∀ b, P b →
      algebra.app d (algebra.prod a b) = algebra.app b (algebra.prod a b) := by
  rintro ⟨d, h⟩
  apply no_decoder_constants a
  refine ⟨d, ?_⟩
  rintro c (rfl | rfl)
  · exact h _ bot
  · exact h _ top

/-- The unrestricted diagonal operation on product names is not represented. -/
theorem no_decoder : ¬ ∃ d : D, ∀ b : D,
    algebra.app d (algebra.prod (algebra.univ 0) b) =
      algebra.app b (algebra.prod (algebra.univ 0) b) := by
  rintro ⟨d, h⟩
  exact no_decoder_constants (algebra.univ 0) ⟨d, fun c _ => h (fn c)⟩

end FormLang.Stage2.TermKernel.TermOpaque
