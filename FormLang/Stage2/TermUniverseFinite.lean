import FormLang.Stage2.TermUniverseComparison
import FormLang.Stage2.TermUniversePointed

/-!
# Concrete membership with higher-order proposition probes

This interpretation has the successor, strict universe, unrestricted
sorted product extension and positive formation laws. It has level-zero
formation over all propositions and the entire finite simple hierarchy
over `Prop`, including arbitrary functions at each order. On larger
universes the rule below requires a total scalar family. It is not a
construction of the full `Model`.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open SeparatedAlgebra

def mem (f a : D) := instanceD.realizes graph f a

variable {a b f x : D} {P : Prop} {s : Simple} {i j : Nat}

theorem successor (i : Nat) : mem (instanceD.univ i) (instanceD.univ (i+1)) :=
  SeparatedAlgebra.successor base graph i

theorem strict : mem (instanceD.univ i) (instanceD.univ j) ↔ i < j :=
  realizes_sort_sort separated

theorem Formula.mem_iff (p : Formula a P) : mem x a ↔ P :=
  realizes_iff separated (.ground (X := fun _ => P) ⟨P, p, rfl⟩)

theorem Formula.sorted (p : Formula a P) : mem a (instanceD.univ 0) :=
  (realizes_ground separated).mpr ⟨_, P, p, rfl⟩

theorem formula_of_sorted (h : mem a (instanceD.univ 0)) : Formula a (mem K a) := by
  obtain ⟨_, _, p, _⟩ := (realizes_ground separated).mp h
  exact (propext p.mem_iff).symm ▸ p

theorem nontrivial : mem instanceD.bot (instanceD.univ 0) ∧
    mem instanceD.top (instanceD.univ 0) ∧
    (∀ x, ¬ mem x instanceD.bot) ∧ (∀ x, mem x instanceD.top) :=
  ⟨(Formula.atom false).sorted, (Formula.atom true).sorted,
    fun _ p => Bool.false_ne_true ((Formula.atom false).mem_iff.mp p),
    fun _ => (Formula.atom true).mem_iff.mpr rfl⟩

theorem pointed : instanceD.Pointed graph instanceD.top where
  fixed := app_tag 1
  code := ⟨_, _, .atom true, rfl⟩
  ground := by
    rintro a X x ⟨_, _, rfl⟩ hx
    exact hx

theorem common_witness (h : mem x a) : mem instanceD.top a := pointed.realizes h

/-- This statement is for each given `f`, not just for existence of a section. -/
theorem product (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ j)) :
    mem f (pair a b) ↔ ∀ x, mem x a → mem (app f x) (app b x) :=
  factors.realizes_product separated dom fam

theorem positive (pos : j ≠ 0) (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ j)) :
    mem (pair a b) (instanceD.univ (max i j)) :=
  factors.realizes_positive separated pos dom fam

theorem scalar (dom : mem a (instanceD.univ 0))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ 0)) :
    mem (pair a b) (instanceD.univ 0) := by
  have p := formula_of_sorted dom
  exact (Formula.pi (Q := fun x => mem K (app b x)) p
    (fun h x => formula_of_sorted (fam x (p.mem_iff.mpr h)))).sorted

/-- All simple types genuinely occur as domain codes of the interpretation. -/
theorem Simple.sorted (s : Simple) : mem s.code (instanceD.univ 1) := by
  induction s with
  | prop => exact successor 0
  | arr s t ih ik =>
    exact positive (j := 1) (by decide) ih (b := app K t.code) fun x _ => by rw [appK]; exact ik

theorem Shape.mem_iff (sh : Shape a s) (dom : mem a (instanceD.univ i)) :
    mem x a ↔ Simple.Has Formula s x := by
  have dec := decode_level (level_realizes separated dom)
  have eq := (Stable.of_decode dec).reflects.shape sh (.inl (le_refl _))
  exact Iff.of_eq (congrFun eq x)

/-- No condition on the family off the actual typed domain, and no need
for the family realizer to be itself one of the tabulated probes. -/
theorem finite (sh : Shape a s) (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ 0)) :
    mem (pair a b) (instanceD.univ 0) := by
  refine (Formula.quant (Q := fun v => mem K (app b (s.probe v))) sh ?_).sorted
  exact fun v => formula_of_sorted (fam _ ((sh.mem_iff dom).mpr (Simple.probe_has Formula.coherent v)))

theorem Simple.product (s : Simple)
    (fam : ∀ x, mem x s.code → mem (app b x) (instanceD.univ 0)) :
    mem (pair s.code b) (instanceD.univ 0) := finite s.shape s.sorted fam

/-- Includes actual self-quantification over the whole scalar graph. -/
theorem universal (fam : ∀ x, mem x (instanceD.univ 0) → mem (app b x) (instanceD.univ 0)) :
    mem (pair (instanceD.univ 0) b) (instanceD.univ 0) := Simple.prop.product fam

theorem high (n : Nat) (fam : ∀ x, mem (app b x) (instanceD.univ 0)) :
    mem (pair (instanceD.univ (n+1)) b) (instanceD.univ 0) :=
  (Formula.high (Q := fun x => mem K (app b x))
    (fun x => formula_of_sorted (fam x))).sorted

/-- In particular the failure exhibited by `Ordered.higher_domain_gap` in
the two-probe interpretation is no longer present, at any successor level. -/
theorem higher_constant (n : Nat) (q : mem a (instanceD.univ 0)) :
    mem (pair (instanceD.univ (n+1)) (app K a)) (instanceD.univ 0) :=
  high n fun x => by rw [appK]; exact q

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
