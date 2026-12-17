import Init

/-!
# Computational assumptions for the term universe construction

These are just operations, equations for S and K, extensionality, and free
constructors for codes. In particular there is no relation of membership,
well-formedness, or truth on the carrier. Nothing requires the constructor
trees to be well founded. The product tag is represented by an element, not
an external pairing operation.
-/
namespace FormLang.Stage2.TermKernel

universe u

structure SeparatedAlgebra (D : Type u) where
  app : D → D → D
  K : D
  S : D
  appK : ∀ x y, app (app K x) y = x
  appS : ∀ f g x, app (app (app S f) g) x = app (app f x) (app g x)
  extensional : ∀ {f g}, (∀ x, app f x = app g x) → f = g
  univ : Nat → D
  bot : D
  top : D
  prodCode : D
  univ_inj : ∀ {i j}, univ i = univ j → i = j
  prod_inj : ∀ {a b c d}, app (app prodCode a) b = app (app prodCode c) d → a = c ∧ b = d
  bot_ne_top : bot ≠ top
  univ_ne_bot : ∀ i, univ i ≠ bot
  univ_ne_top : ∀ i, univ i ≠ top
  prod_ne_bot : ∀ a b, app (app prodCode a) b ≠ bot
  prod_ne_top : ∀ a b, app (app prodCode a) b ≠ top
  prod_ne_univ : ∀ a b i, app (app prodCode a) b ≠ univ i

namespace SeparatedAlgebra

variable {D : Type u} (A : SeparatedAlgebra D)

/-- The fully applied product constructor. -/
def prod (a b : D) : D := A.app (A.app A.prodCode a) b

end SeparatedAlgebra
end FormLang.Stage2.TermKernel
