import FormLang.Stage2.TermOpaquePolynomial

/-!
# Cancellation at a projection head

It is not enough to set the head variable to the usual Church pair: the
operands can themselves use that variable. For each environment and two
finite tests, shift all colors and give each variable one extra observation
with fresh output color 0. Erasing 0 reflects the old tests of *every*
polynomial. Thus the new output signal tests the original two operands,
without any freshness hypothesis on them.
-/
namespace FormLang.Stage2.TermKernel.TermOpaque

open TermAlgebra (Token)

namespace Probe

open Palette

/-- Keep the old observations under a shift, and add exactly one generating
observation of the reserved color. -/
def mark (x : TermAlgebra.D) (l r : List Token) : TermAlgebra.D where
  has t := (∃ s, x.has s ∧ Token.Entails (shift.token s) t) ∨
    Token.Entails (.arr (shift.tests l) (.arr (shift.tests r) (.atom 0))) t
  closed e h := h.imp (fun ⟨s, hs, a⟩ => ⟨s, hs, a.trans e⟩) (fun a => a.trans e)

theorem into (x : TermAlgebra.D) (l r : List Token) : shift.Rel x (mark x l r) :=
  fun t _ ht => .inl ⟨t, ht, .refl⟩

theorem out (x : TermAlgebra.D) (l r : List Token) : erase.Rel (mark x l r) x := by
  rintro t keep (⟨s, hs, e⟩ | e)
  · have h := erase.entails e
    rw [erase_token] at h
    exact x.closed h hs
  · rw [← e.color_eq] at keep
    contradiction

theorem signal (x y z : TermAlgebra.D) (l r : List Token) :
    (TermAlgebra.app (TermAlgebra.app (mark x l r) y) z).has (.atom 0) ↔
      y.Covers (shift.tests l) ∧ z.Covers (shift.tests r) := by
  constructor
  · rintro ⟨b, ⟨a, h, ha⟩, hb⟩
    rcases h with ⟨s, _, e⟩ | e
    · have eq := e.color_eq
      rw [shift.color] at eq
      exact False.elim (Nat.succ_ne_zero _ eq)
    · have left : (TermAlgebra.D.point a).Covers (shift.tests l) := e.view.1
      have right : (TermAlgebra.D.point b).Covers (shift.tests r) := e.view.2.view.1
      exact ⟨left.mono ha.le, right.mono hb.le⟩
  · exact fun ⟨hl, hr⟩ => ⟨_, ⟨_, .inr .refl, hl⟩, hr⟩

def assign (ρ : Env) (l r : List Token) : Env := fun i => mark (ρ i) l r

theorem preserves (ρ : Env) (l r : List Token) (f : D) (a : List Token) :
    (f.eval (assign ρ l r)).Covers (shift.tests a) ↔ (f.eval ρ).Covers a := by
  constructor
  · intro h
    have back := (f.transfer (ρ := assign ρ l r) (σ := ρ) (p := erase)
      (fun i => out (ρ i) l r)).covers h
    rw [erase_tests] at back
    exact back
  · exact (f.transfer (p := shift) (fun i => into (ρ i) l r)).covers

theorem reads (ρ : Env) (l r : List Token) (i : Nat) (a b : D) :
    ((D.app (D.app (D.proj i) a) b).eval (assign ρ l r)).has (.atom 0) ↔
      (a.eval ρ).Covers l ∧ (b.eval ρ).Covers r :=
  (signal (ρ i) (a.eval (assign ρ l r)) (b.eval (assign ρ l r)) l r).trans
    (and_congr (preserves ρ l r a l) (preserves ρ l r b r))

end Probe

namespace D

private theorem covers_nil (x : TermAlgebra.D) : x.Covers [] := fun _ h => nomatch h

private theorem covers_one (x : TermAlgebra.D) (t : Token) : x.Covers [t] ↔ x.has t := by
  constructor
  · exact fun h => h t (.head _)
  · intro ht u hu
    exact List.mem_singleton.mp hu ▸ ht

/-- Every projection acts as an injective binary constructor on polynomials. -/
theorem proj_inj₂ {i : Nat} {a b c d : D}
    (h : app (app (proj i) a) b = app (app (proj i) c) d) : a = c ∧ b = d := by
  have checks (ρ : Env) (l r : List Token) :
      ((a.eval ρ).Covers l ∧ (b.eval ρ).Covers r) ↔
        ((c.eval ρ).Covers l ∧ (d.eval ρ).Covers r) := by
    rw [← Probe.reads ρ l r i a b, ← Probe.reads ρ l r i c d, h]
  constructor
  · refine ext fun ρ => TermAlgebra.D.ext fun t => ?_
    simpa only [covers_one, covers_nil, and_true] using checks ρ [t] []
  · refine ext fun ρ => TermAlgebra.D.ext fun t => ?_
    simpa only [covers_one, covers_nil, true_and] using checks ρ [] [t]

theorem proj_inj {i j : Nat} (h : proj i = proj j) : i = j :=
  TermAlgebra.tag_inj (congrArg (fun x => x.eval TermAlgebra.tag) h)

theorem eval_head (i : Nat) (a b : D) :
    (app (app (proj i) a) b).eval TermAlgebra.tag = TermAlgebra.tag i := by
  change TermAlgebra.app (TermAlgebra.app (TermAlgebra.tag i) _) _ = _
  rw [TermAlgebra.app_tag, TermAlgebra.app_tag]

theorem head_ne {i j : Nat} (ne : i ≠ j) (a b : D) : app (app (proj i) a) b ≠ proj j :=
  fun h => ne (TermAlgebra.tag_inj ((eval_head i a b).symm.trans
    (congrArg (fun x => x.eval TermAlgebra.tag) h)))

end D
end FormLang.Stage2.TermKernel.TermOpaque
