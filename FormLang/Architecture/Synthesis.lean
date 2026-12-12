import FormLang.Architecture
import FormLang.Architecture.Dominance

/-! Verified search over generators sharing one M5 contract and observation map. -/
namespace FormLang.Architecture.Synthesis
open Isa Sys

variable {S A I : Type} {D : Spec S A} {view : MSt → S}

/-- `I` encodes design choices. Exact prices must hold on every safe, enabled
input. This allows loops if a uniform cost can be proved for each action. -/
structure Family (I : Type) {S A : Type} (D : Spec S A) (view : MSt → S) where
  build : I → Certified D view
  price : I → A → Cost Res
  exactCost : ∀ i s a, D.safe (view s) → D.enabled (view s) a →
    ∃ t, Eval (gen ((build i).program a)) s t (price i a)

namespace Family
variable (F : Family I D view)

/-- Derive costs from code instead of accepting estimates. -/
def straight (build : I → Certified D view)
    (ok : ∀ i a, Straight (gen ((build i).program a)) = true) : Family I D view where
  build := build
  price i a := costOf ((build i).program a)
  exactCost i s a _ _ := ⟨_, straight_eval _ (ok i a) s⟩

theorem compiled (i : I) (s : MSt) (a : A) (hs : D.safe (view s)) (ha : D.enabled (view s) a) :
    ∃ t, Run (F.build i).program s a t (F.price i a) ∧
      D.next (view s) a (view t) (F.price i a) ∧ D.safe (view t) := by
  obtain ⟨t, he⟩ := F.exactCost i s a hs ha
  have run : Run (F.build i).program s a t (F.price i a) := sys_correct _ he
  exact ⟨t, run, (F.build i).checked.refines hs ha run⟩

/-- Search one action at a time. Apply constraints before comparison. Equal
costs and incomparable tradeoffs survive. Input order and multiplicity remain. -/
def frontier (a : A) (allow : I → Bool) (pool : List I) : List I :=
  let valid := pool.filter allow
  valid.filter fun i => valid.all fun j => !(beats (F.price j a) (F.price i a))

theorem mem_frontier {a : A} {allow : I → Bool} {pool : List I} {i : I} :
    i ∈ F.frontier a allow pool ↔ i ∈ pool ∧ allow i = true ∧
      ∀ j ∈ pool, allow j = true → ¬ Dominates (F.price j a) (F.price i a) := by
  simp only [frontier, List.mem_filter, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, beats_iff, and_assoc, and_imp]

/-- Each result carries the evidence needed to extract its certified program. -/
def synthesize (a : A) (allow : I → Bool) (pool : List I) :=
  (F.frontier a allow pool).attach

def implementation {a : A} {allow : I → Bool} {pool : List I}
    (result : {i // i ∈ F.frontier a allow pool}) : Certified D view :=
  F.build result.val

/-- A finite search suffices for a possibly infinite grammar if each
admissible design has a no-more-expensive admissible representative. -/
def Covers (a : A) (allow : I → Bool) (pool : List I) : Prop :=
  ∀ j, allow j = true → ∃ k ∈ pool, allow k = true ∧ F.price k a ≤ F.price j a

theorem undominated {a : A} {allow : I → Bool} {pool : List I} {i : I}
    (cover : F.Covers a allow pool) (selected : i ∈ F.frontier a allow pool) :
    ∀ j, allow j = true → ¬ Dominates (F.price j a) (F.price i a) := by
  rintro j hj ⟨le, r, lt⟩
  obtain ⟨k, hk, ok, bound⟩ := cover j hj
  exact (F.mem_frontier.mp selected).2.2 k hk ok
    ⟨Cost.le_trans bound le, r, Nat.lt_of_le_of_lt (bound r) lt⟩

/-- Matching a proved vector lower bound is stronger than being undominated. -/
theorem optimal_of_bound {a : A} {allow : I → Bool} {pool : List I} {i : I}
    (selected : i ∈ F.frontier a allow pool) (lb : Cost Res)
    (bound : ∀ j, allow j = true → lb ≤ F.price j a) (attains : F.price i a = lb) :
    allow i = true ∧ ∀ j, allow j = true → F.price i a ≤ F.price j a := by
  exact ⟨(F.mem_frontier.mp selected).2.1, attains.symm ▸ bound⟩
end Family
end FormLang.Architecture.Synthesis
