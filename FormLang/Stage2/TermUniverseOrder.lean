import FormLang.Stage2.TermUniverseBase

/-!
# Ordered observations of universe codes

The order is information inclusion. A bridge adds a bit to a product
without losing its product component. This lets a proposition and its
semantic truth value be connected by comparable elements. No operation
for computing this bit from a realizer is required or postulated.
-/
namespace FormLang.Stage2.TermKernel

universe u

/-- The two separated base codes, indexed by a bit. -/
def SeparatedAlgebra.bit {D : Type u} (A : SeparatedAlgebra D) (v : Bool) : D :=
  if v then A.top else A.bot

structure OrderedAlgebra (D : Type u) [LE D] extends SeparatedAlgebra D where
  refl : ∀ x : D, x ≤ x
  trans : ∀ {x y z : D}, x ≤ y → y ≤ z → x ≤ z
  app_mono : ∀ {f g x y : D}, f ≤ g → x ≤ y → app f x ≤ app g y
  prod_le : ∀ {a b c d}, toSeparatedAlgebra.prod a b ≤ toSeparatedAlgebra.prod c d →
    a ≤ c ∧ b ≤ d
  univ_le : ∀ {i j}, univ i ≤ univ j → i = j
  bit_le : ∀ {v w}, toSeparatedAlgebra.bit v ≤ toSeparatedAlgebra.bit w → v = w
  prod_not_le_univ : ∀ a b i, ¬ toSeparatedAlgebra.prod a b ≤ univ i
  univ_not_le_prod : ∀ i a b, ¬ univ i ≤ toSeparatedAlgebra.prod a b
  bit_not_le_univ : ∀ v i, ¬ toSeparatedAlgebra.bit v ≤ univ i
  univ_not_le_bit : ∀ i v, ¬ univ i ≤ toSeparatedAlgebra.bit v
  prod_not_le_bit : ∀ a b v, ¬ toSeparatedAlgebra.prod a b ≤ toSeparatedAlgebra.bit v
  bit_not_le_prod : ∀ v a b, ¬ toSeparatedAlgebra.bit v ≤ toSeparatedAlgebra.prod a b
  bridge : D → D → Bool → D
  prod_le_bridge : ∀ a b v, toSeparatedAlgebra.prod a b ≤ bridge a b v
  bit_le_bridge : ∀ a b v, toSeparatedAlgebra.bit v ≤ bridge a b v
  bridge_prod : ∀ {a b c d v}, toSeparatedAlgebra.prod a b ≤ bridge c d v →
    toSeparatedAlgebra.prod a b ≤ toSeparatedAlgebra.prod c d
  bridge_bit : ∀ {v a b w}, toSeparatedAlgebra.bit v ≤ bridge a b w → v = w
  univ_not_le_bridge : ∀ i a b v, ¬ univ i ≤ bridge a b v

end FormLang.Stage2.TermKernel
