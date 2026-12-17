import FormLang.Stage2.TermOpenAlgebra

/-!
# Ordered neutral observations

Primality here concerns only finite joins built from neutral spines. It is
not a claim about arbitrary joins of arbitrary realizers.
-/
namespace FormLang.Stage2.TermKernel

universe u

/-- A finite nonempty join tree of observations admitted by `P`. -/
inductive Cover {R T : Type u} (app join : R → R → R) (atom : T → R)
    (P : T → List R → Prop) : R → Prop where
  | head {i xs} : P i xs → Cover app join atom P (xs.foldl app (atom i))
  | join {x y} : Cover app join atom P x → Cover app join atom P y →
      Cover app join atom P (join x y)

/-- Pointwise comparison, including equality of the list shapes. -/
inductive SpineLE {R : Type u} [LE R] : List R → List R → Prop where
  | nil : SpineLE [] []
  | cons {x y xs ys} : x ≤ y → SpineLE xs ys → SpineLE (x :: xs) (y :: ys)

structure NeutralOrder (R T : Type u) [LE R] extends NeutralAlgebra R T where
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  app_mono : ∀ {f g x y}, f ≤ g → x ≤ y → app f x ≤ app g y
  join : R → R → R
  le_join_left : ∀ x y, x ≤ join x y
  le_join_right : ∀ x y, y ≤ join x y
  app_join : ∀ f g x, app (join f g) x = join (app f x) (app g x)
  spine_prime : ∀ {P i} {xs : List R} {y}, Cover app join atom P y → xs.foldl app (atom i) ≤ y →
    ∃ ys, P i ys ∧ SpineLE xs ys

/-- The singleton-cover case also reflects order of the head and arguments. -/
theorem NeutralOrder.spine_le {R T : Type u} [LE R] (A : NeutralOrder R T)
    {i j : T} {xs ys : List R}
    (h : xs.foldl A.app (A.atom i) ≤ ys.foldl A.app (A.atom j)) :
    i = j ∧ SpineLE xs ys := by
  obtain ⟨zs, ⟨hi, rfl⟩, le⟩ := A.spine_prime (P := fun k ws => k = j ∧ ws = ys)
    (.head ⟨rfl, rfl⟩) h
  exact ⟨hi, le⟩

end FormLang.Stage2.TermKernel
