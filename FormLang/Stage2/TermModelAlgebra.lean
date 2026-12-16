import Init

/-!
# An external algebra of realizers and type codes

`Model D` is a hypothesis, not an existence theorem. In particular, the laws
below do not assert that any proposition is empty. They mention neither the
object language nor a typing or checking relation. `app` is total, but only
S, K and their consequences have computation rules. The product constructor
is *itself an element* of the algebra, so it can occur under abstractions.

A product law is required only for a domain in a universe and a family in a
fixed universe on that domain. There is no characterization of membership
for arbitrary self-referential, unsorted codes. Sort zero is impredicative.
Positive sorts use the maximum, with no cumulativity law required.
-/
namespace FormLang.Stage2.TermKernel

universe u

structure Model (D : Type u) where
  app : D → D → D
  K : D
  S : D
  appK : ∀ x y, app (app K x) y = x
  appS : ∀ f g x, app (app (app S f) g) x = app (app f x) (app g x)
  extensional : ∀ {f g}, (∀ x, app f x = app g x) → f = g
  mem : D → D → Prop
  univ : Nat → D
  prodCode : D
  successor : ∀ i, mem (univ i) (univ (i+1))
  product : ∀ {a b : D} {i j : Nat},
    mem a (univ i) → (∀ x, mem x a → mem (app b x) (univ j)) →
    mem (app (app prodCode a) b) (univ (if j = 0 then 0 else max i j)) ∧
    ∀ f, mem f (app (app prodCode a) b) ↔ ∀ x, mem x a → mem (app f x) (app b x)

namespace Model

variable {D : Type u} (M : Model D)

/-- A code for the dependent product of `a` and the represented family `b`. -/
def prod (a b : D) : D := M.app (M.app M.prodCode a) b

/-- Truth is inhabitation of a proposition, not a primitive valuation. -/
def Holds (p : D) : Prop := M.mem p (M.univ 0) ∧ ∃ r, M.mem r p

variable {M} {a b f : D} {i j : Nat}

/-- Both directions use the *same* realizer on every input. In particular,
pointwise existence of unrelated outputs is not sufficient. -/
theorem mem_prod (dom : M.mem a (M.univ i))
    (family : ∀ x, M.mem x a → M.mem (M.app b x) (M.univ j)) :
    M.mem f (M.prod a b) ↔ ∀ x, M.mem x a → M.mem (M.app f x) (M.app b x) :=
  (M.product dom family).2 f

theorem Holds.specialize (dom : M.mem a (M.univ i))
    (family : ∀ x, M.mem x a → M.mem (M.app b x) (M.univ 0))
    (all : M.Holds (M.prod a b)) {x : D} (arg : M.mem x a) : M.Holds (M.app b x) := by
  obtain ⟨_, f, hf⟩ := all
  exact ⟨family x arg, M.app f x, (mem_prod dom family).mp hf x arg⟩

end Model
end FormLang.Stage2.TermKernel
