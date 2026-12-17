import FormLang.Stage2.TermUniverseShape

/-!
# Probe windows for infinite domains

A finite type has a complete set of tabulated probes. A positive sort
instead has a lower set of obligatory observations and an upper set of
possible observations. The function-space bounds are contravariant in
the input and covariant in the output. These predicates are fixed before
defining any graph, so using them for testing is strictly positive.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra

inductive Window where
  | small (s : Simple)
  | high (n : Nat)
  | maps (src dst : Window)

namespace Window

/-- A positive code will be either the common point, the previous
universe, or a product. The product operands may be entirely arbitrary. -/
def possibleCode (n : Nat) (x : D) : Prop :=
  x = bit true ∨ x = instanceD.univ n ∨ ∃ a b, x = pair a b

mutual
  /-- Every actual extension of the indicated shape contains these. -/
  def must : Window → D → Prop
    | .small s, x => ∃ v, x = s.probe v
    | .high n, x => x = bit true ∨ x = instanceD.univ n ∨ ∃ b, x = pair (bit false) b
    | .maps p q, f => ∀ x, p.may x → q.must (app f x)

  /-- Every actual element lies inside this upper bound. -/
  def may : Window → D → Prop
    | .small _, _ => True
    | .high n, x => possibleCode n x
    | .maps p q, f => ∀ x, p.must x → q.may (app f x)
end

def tests : Window → D → Prop
  | .small s => (small s).must
  | .high n => (high n).may
  | .maps p q => (maps p q).may

/-- The all-finite arrow already has the sharper table presentation. -/
def Mixed (p q : Window) : Prop := ∀ s t, p = small s → q = small t → False

variable {p q : Window} {x : D}

theorem within (h : p.must x) : p.may x := by
  induction p generalizing x with
  | small => trivial
  | high => exact h.imp_right (fun e => e.imp_right fun ⟨_, eq⟩ => ⟨_, _, eq⟩)
  | maps a b ih ik => exact fun y hy => ik (h y (ih hy))

theorem tested (h : p.must x) : p.tests x := by
  cases p with
  | small => exact h
  | high | maps => exact within h

theorem present (p : Window) : ∃ x, p.must x := by
  induction p with
  | small s => exact ⟨_, s.table.stock.first, rfl⟩
  | high => exact ⟨_, .inl rfl⟩
  | maps p q _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨app K x, fun y _ => by rw [appK]; exact hx⟩

end Window

/-- No sort hypothesis is made here. If a code actually decodes, these
observations will imply the lower/upper bounds on its extension. -/
inductive Matches : D → Window → Prop where
  | small {a s} : Shape a s → Matches a (.small s)
  | high (n) : Matches (instanceD.univ (n+1)) (.high n)
  | maps {a b} {p q : Window} : p.Mixed q → Matches a p →
      (∀ x, p.may x → Matches (app b x) q) → Matches (pair a b) (.maps p q)

namespace Matches

variable {a b : D} {s : Simple} {p q : Window} {v : Bool} {n : Nat}

theorem prime (h : Matches a p) : Prime a := by
  cases h with
  | small sh => exact sh.prime
  | high => exact prime_sort _
  | maps => exact prime_pair _ _

theorem not_bit (h : Matches a p) : ¬ Near (bit v) a := by
  cases h with
  | small sh => exact sh.not_bit
  | high => exact bit_not_sort
  | maps => exact bit_not_pair

theorem against_small (sh : Shape a s) (h : Matches b p) (r : Near a b) : p = .small s := by
  induction sh generalizing b p with
  | prop =>
    cases h with
    | small k => exact congrArg Window.small (k.agree .prop r.flip)
    | high => exact False.elim (Shape.prop.not_high r)
    | maps => exact False.elim (pair_not_sort r.flip)
  | @arr a f s t sh family ih ik =>
    cases h with
    | small k => exact congrArg Window.small (k.agree (.arr sh family) r.flip)
    | high => exact False.elim (pair_not_sort r)
    | maps mix dom fibers =>
      obtain ⟨args, funs⟩ := pair_near r
      cases ih dom args
      exact False.elim (mix s t rfl (ik s.table.stock.first (fibers _ trivial)
        (near_app instanceD funs _)))

theorem agree (h : Matches a p) (k : Matches b q) (r : Near a b) : p = q := by
  induction h generalizing b q with
  | small sh => exact (against_small sh k r).symm
  | high n =>
    cases k with
    | small sh => exact False.elim (sh.not_high r.flip)
    | high => cases Nat.succ.inj (sort_near r); rfl
    | maps => exact False.elim (pair_not_sort r.flip)
  | @maps a f p q mix dom fam ih ik =>
    cases k with
    | small sh => exact against_small sh (.maps mix dom fam) r.flip
    | high => exact False.elim (pair_not_sort r)
    | maps _ dom' fam' =>
      obtain ⟨args, funs⟩ := pair_near r
      cases ih dom' args
      obtain ⟨x, hx⟩ := p.present
      cases ik x (Window.within hx) (fam' _ (Window.within hx)) (near_app instanceD funs _)
      rfl

end Matches
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
