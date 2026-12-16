import FormLang.Stage2.ProofLogic

/-! Geometry of a published slot-12 frame. Only labelled nodes must be
in the triple region. Tables of distinct labelled binders have separate
slices. No credit is taken for private unlabelled templates. -/
namespace FormLang.Stage2.ProofLogic
open LogicCheck

structure Footprint (w : Frame) (L : Labels) (lo hi n : Nat) : Prop where
  lower : base + 2 ≤ lo
  upper : hi ≤ base + w.length
  node : ∀ {p f}, L p = some f → lo ≤ p ∧ p+3 ≤ hi ∧ p%3 = lo%3
  table : ∀ {p f t k}, L p = some f → triple w p = some (3,t,k) →
    k = n ∧ hi ≤ t ∧ t+k ≤ base+w.length
  ordered : ∀ {p q f g t u k}, L p = some f → L q = some g →
    triple w p = some (3,t,k) → triple w q = some (3,u,k) → p < q → t+k ≤ u

end FormLang.Stage2.ProofLogic
