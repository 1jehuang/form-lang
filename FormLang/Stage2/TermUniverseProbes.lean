import FormLang.Stage2.TermAlgebraOrdered
import FormLang.Stage2.TermUniverseSaturation

/-!
# What the two-probe graph interprets

This file instantiates the graph on an actual extensional combinatory
algebra. It proves the full product membership equivalence for arbitrary
sorted domains and targets, strict universe ordering, and formation over
scalar domains, over `Prop` itself, or into a positive sort. The last result
records an explicit missing formation instance. Thus this construction
alone must **not** be used as an inhabitant of `Model`.
-/
namespace FormLang.Stage2.TermKernel.OrderedAlgebra

open SeparatedAlgebra
universe u
variable {D : Type u} [LE D] (A : OrderedAlgebra D)

/-- Membership associated to the two-probe graph. -/
def mem (f a : D) : Prop := A.realizes A.scalars f a

variable {A} {a b f x : D} {P : Prop} {i j : Nat}

theorem Truth.mem_iff (t : A.Truth a P) : A.mem x a ↔ P :=
  realizes_iff A.scalars_separated (.ground t.graph)

theorem Truth.sorted (t : A.Truth a P) : A.mem a (A.univ 0) :=
  (realizes_ground A.scalars_separated).mpr t.in_scalars

theorem truth_of_sorted (h : A.mem a (A.univ 0)) : A.Truth a (A.mem A.K a) := by
  obtain ⟨_, _, t, _⟩ := (realizes_ground A.scalars_separated).mp h
  exact (propext t.mem_iff).symm ▸ t

theorem bit_sorted (A : OrderedAlgebra D) (v : Bool) : A.mem (A.bit v) (A.univ 0) :=
  (Truth.bit v).sorted

theorem mem_sort_sort : A.mem (A.univ i) (A.univ j) ↔ i < j :=
  realizes_sort_sort A.scalars_separated

theorem mem_product (dom : A.mem a (A.univ i))
    (family : ∀ x, A.mem x a → A.mem (A.app b x) (A.univ j)) :
    A.mem f (A.prod a b) ↔ ∀ x, A.mem x a → A.mem (A.app f x) (A.app b x) :=
  realizes_product A.scalars_separated A.scalars_invert dom family

theorem positive_product (pos : j ≠ 0) (dom : A.mem a (A.univ i))
    (family : ∀ x, A.mem x a → A.mem (A.app b x) (A.univ j)) :
    A.mem (A.prod a b) (A.univ (max i j)) :=
  realizes_positive A.scalars_separated A.scalars_invert pos dom family

theorem scalar_product (dom : A.mem a (A.univ 0))
    (family : ∀ x, A.mem x a → A.mem (A.app b x) (A.univ 0)) :
    A.mem (A.prod a b) (A.univ 0) := by
  have t := truth_of_sorted dom
  exact (Truth.pi (Q := fun x => A.mem A.K (A.app b x)) t
    (fun hp x => truth_of_sorted (family x (t.mem_iff.mpr hp))) .raw).sorted

/-- Genuine self-quantification: the domain consists of *all* proposition
codes, including the resulting product code, not just the two probes. -/
theorem universal_product (family : ∀ x, A.mem x (A.univ 0) → A.mem (A.app b x) (A.univ 0)) :
    A.mem (A.prod (A.univ 0) b) (A.univ 0) :=
  (Truth.all (Q := fun v => A.mem A.K (A.app b (A.bit v)))
    (fun v => truth_of_sorted (family _ (A.bit_sorted v))) .raw).sorted

theorem universal_iff (family : ∀ x, A.mem x (A.univ 0) → A.mem (A.app b x) (A.univ 0)) :
    A.mem f (A.prod (A.univ 0) b) ↔ ∀ v, A.mem A.K (A.app b (A.bit v)) :=
  (Truth.all (Q := fun v => A.mem A.K (A.app b (A.bit v)))
    (fun v => truth_of_sorted (family _ (A.bit_sorted v))) .raw).mem_iff

/-- Exact boundary of zero formation in this graph. -/
theorem scalar_domain (h : A.mem (A.prod a b) (A.univ 0)) :
    A.mem a (A.univ 0) ∨ a = A.univ 0 := by
  obtain ⟨_, _, t, _⟩ := (realizes_ground A.scalars_separated).mp h
  generalize eq : A.prod a b = c at t
  cases t with
  | bit v =>
    exfalso
    apply A.prod_not_le_bit a b v
    rw [eq]
    exact A.refl _
  | pi dom _ stamp =>
    obtain ⟨rfl, _⟩ := stamp.raw_inv eq.symm
    exact .inl dom.sorted
  | all _ stamp => exact .inr (stamp.raw_inv eq.symm).1.symm

end OrderedAlgebra

namespace TermAlgebra.Ordered

open OrderedAlgebra

/-- The computed order algebra supplies the carrier, tags, S, K and
application. The ordered-algebra laws are discharged, not parameters. -/
theorem nontrivial :
    instanceD.mem instanceD.bot (instanceD.univ 0) ∧
    instanceD.mem instanceD.top (instanceD.univ 0) ∧
    (∀ x, ¬ instanceD.mem x instanceD.bot) ∧
    (∀ x, instanceD.mem x instanceD.top) := by
  refine ⟨instanceD.bit_sorted false, instanceD.bit_sorted true, ?_, ?_⟩
  · exact fun _ h => Bool.false_ne_true ((Truth.bit (A := instanceD) false).mem_iff.mp h)
  · exact fun _ => (Truth.bit (A := instanceD) true).mem_iff.mpr rfl

/-- A missing case of *this graph*, not a counterexample to consistency of
`Model`. Even a constant scalar family on the next universe needs more
than the two-probe rules. -/
theorem higher_domain_gap :
    instanceD.mem (instanceD.univ 1) (instanceD.univ 2) ∧
    (∀ x, instanceD.mem x (instanceD.univ 1) →
      instanceD.mem (instanceD.app (instanceD.app instanceD.K instanceD.top) x)
        (instanceD.univ 0)) ∧
    ¬ instanceD.mem (instanceD.prod (instanceD.univ 1) (instanceD.app instanceD.K instanceD.top))
        (instanceD.univ 0) := by
  refine ⟨mem_sort_sort.mpr (by decide), ?_, ?_⟩
  · intro x _
    rw [instanceD.appK]
    exact nontrivial.2.1
  · intro h
    rcases scalar_domain h with e | e
    · exact Nat.not_lt_zero _ (mem_sort_sort.mp e)
    · exact Nat.one_ne_zero (instanceD.univ_inj e)

end TermAlgebra.Ordered
end FormLang.Stage2.TermKernel
