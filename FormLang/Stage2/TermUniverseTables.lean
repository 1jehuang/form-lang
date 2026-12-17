import FormLang.Stage2.TermUniverseJoins

/-!
# Truth tables as continuous realizer operations

A table only needs to cover finitely many semantic values. Its inputs can
be arbitrary realizers, not just encodings from the table. Discrimination
returns a *formula*, not a computed Boolean. Thus no continuity or
representability of truth evaluation is assumed, even at higher orders.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

abbrev Scalars := D → Prop → Prop

def bit (v : Bool) := tag v.toNat

def implies (x y : D) := pair x (app K y)

def neg (x : D) := implies x (bit false)

def both (x y : D) := neg (implies x (neg y))

/-- The fragment of scalar semantics used by the operations in this file. -/
structure Logic (L : Scalars) : Prop where
  atom : ∀ v, L (bit v) (v = true)
  arrow : ∀ {x y P Q}, L x P → L y Q → L (implies x y) (P → Q)

variable {L : Scalars} {P Q R : Prop} {x y z : D}

namespace Logic

variable (h : Logic L)
include h

theorem negates (p : L x P) : L (neg x) (¬ P) := by
  have eq : (P → false = true) = (¬ P) := propext ⟨
    fun f hp => Bool.false_ne_true (f hp), fun f hp => False.elim (f hp)⟩
  exact eq ▸ h.arrow p (h.atom false)

theorem conjoins (p : L x P) (q : L y Q) : L (both x y) (P ∧ Q) := by
  have eq : (¬ (P → ¬ Q)) = (P ∧ Q) := by
    apply propext
    constructor
    · intro n
      exact ⟨Classical.byContradiction fun np => n fun hp _ => np hp,
        Classical.byContradiction fun nq => n fun _ => nq⟩
    · exact fun e f => f e.1 e.2
  exact eq ▸ h.negates (h.arrow p (h.negates q))

end Logic

variable {F G : D → D}

theorem cont_imp (hf : Continuous F) (hg : Continuous G) :
    Continuous fun t => implies (F t) (G t) :=
  .app (.app (.const pairing) hf) (.app (.const K) hg)

theorem cont_neg (hf : Continuous F) : Continuous fun t => neg (F t) :=
  cont_imp hf (.const _)

theorem cont_both (hf : Continuous F) (hg : Continuous G) :
    Continuous fun t => both (F t) (G t) :=
  cont_neg (cont_imp hf (cont_neg hg))

/-- Explicit enumerations avoid assuming any finiteness of the algebra. -/
structure Stock (V : Type) where
  values : List V
  covers : ∀ v, v ∈ values
  first : V

variable {V W : Type}

namespace Stock

private theorem functions (w : Stock W) (xs : List V) :
    ∃ fs : List (V → W), ∀ f : V → W, ∃ g ∈ fs, ∀ x ∈ xs, g x = f x := by
  classical
  induction xs with
  | nil => exact ⟨[fun _ => w.first], fun _ => ⟨_, .head _, fun _ hx => nomatch hx⟩⟩
  | cons x xs ih =>
    obtain ⟨fs, h⟩ := ih
    refine ⟨fs.flatMap fun g => w.values.map fun y t => if t = x then y else g t, ?_⟩
    intro f
    obtain ⟨g, hg, ok⟩ := h f
    refine ⟨fun t => if t = x then f x else g t,
      List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f x, w.covers _, rfl⟩⟩, ?_⟩
    intro t ht
    dsimp only
    split
    · rename_i eq
      exact congrArg f eq.symm
    · rename_i ne
      exact ok _ ((List.mem_cons.mp ht).resolve_left ne)

noncomputable def arrow (v : Stock V) (w : Stock W) : Stock (V → W) where
  values := Classical.choose (functions w v.values)
  covers f := by
    obtain ⟨g, hg, ok⟩ := Classical.choose_spec (functions w v.values) f
    have eq : g = f := funext fun x => ok x (v.covers x)
    exact eq ▸ hg
  first := fun _ => w.first

end Stock

/-- Operations on a representation of `V`. `check v x` is the formula
asserting that `x` has index `v`. `branch` branches symbolically. -/
structure Table (V : Type) where
  stock : Stock V
  encode : V → D
  check : V → D → D
  branch : D → D → D → D
  check_cont : ∀ v {f : D → D}, Continuous f → Continuous (fun t => check v (f t))
  branch_cont : ∀ {c f g : D → D}, Continuous c → Continuous f → Continuous g →
    Continuous fun t => branch (c t) (f t) (g t)

namespace Table

/-- The relation connects a realizer to its semantic index. In particular
we do not require that every realizer is an output of `encode`. -/
structure Sound (T : Table V) (L : Scalars) (E : D → V → Prop) : Prop where
  encoded : ∀ v, E (T.encode v) v
  test : ∀ {x v}, E x v → ∀ w, L (T.check w x) (v = w)
  yes : ∀ {p P x v y w}, L p P → E x v → E y w → P → E (T.branch p x y) v
  no : ∀ {p P x v y w}, L p P → E x v → E y w → ¬ P → E (T.branch p x y) w

def bool : Table Bool where
  stock := ⟨[false, true], by intro v; cases v <;> simp, false⟩
  encode := bit
  check v x := if v then x else neg x
  branch c x y := both (implies c x) (implies (neg c) y)
  check_cont := by
    intro v f hf
    cases v
    · exact cont_neg hf
    · exact hf
  branch_cont := fun hc hf hg => cont_both (cont_imp hc hf) (cont_imp (cont_neg hc) hg)

theorem bool_sound (h : Logic L) : bool.Sound L (fun x v => L x (v = true)) where
  encoded := h.atom
  test := by
    intro x v hv w
    cases w
    · have eq : (¬ v = true) = (v = false) := by cases v <;> simp
      exact eq ▸ h.negates hv
    · exact hv
  yes := by
    intro p P x v y w hp hx hy pos
    have eq : ((P → v = true) ∧ (¬ P → w = true)) = (v = true) :=
      propext ⟨fun e => e.1 pos, fun hv => ⟨fun _ => hv, fun n => False.elim (n pos)⟩⟩
    exact eq ▸ h.conjoins (h.arrow hp hx) (h.arrow (h.negates hp) hy)
  no := by
    intro p P x v y w hp hx hy negP
    have eq : ((P → v = true) ∧ (¬ P → w = true)) = (w = true) :=
      propext ⟨fun e => e.2 negP, fun hw => ⟨fun p => False.elim (negP p), fun _ => hw⟩⟩
    exact eq ▸ h.conjoins (h.arrow hp hx) (h.arrow (h.negates hp) hy)

end Table
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
