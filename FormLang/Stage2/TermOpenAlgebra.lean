import Init

/-!
# An extensional SK algebra with neutral heads

The head labels are external data. They do not carry any typing, membership
or reduction assumptions. Neutrality means that a head and its entire list
of arguments can be recovered from an iterated application.
-/
namespace FormLang.Stage2.TermKernel

universe u

structure NeutralAlgebra (R T : Type u) where
  app : R → R → R
  K : R
  S : R
  appK : ∀ x y, app (app K x) y = x
  appS : ∀ f g x, app (app (app S f) g) x = app (app f x) (app g x)
  extensional : ∀ {f g}, (∀ x, app f x = app g x) → f = g
  atom : T → R
  spine_inj : ∀ {i j : T} {xs ys : List R},
    xs.foldl app (atom i) = ys.foldl app (atom j) → i = j ∧ xs = ys

end FormLang.Stage2.TermKernel
