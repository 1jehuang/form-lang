import FormLang.Architecture.Synthesis

/-! Synthesize a fourfold scaling operation by lookup or recomputation. -/
namespace FormLang.Architecture.Synthesis.Lookup
open Isa Sys

/-- Input r0 indexes a precomputed table. Output r1. The table entry and input
must survive repeated calls. Provisioning the table is outside this contract. -/
def ready (s : MSt) := s.mem (s.regs 0) = 4 * s.regs 0

def spec : Spec MSt Unit where
  init := ready
  safe := ready
  enabled _ _ := True
  next s _ t _ := t.regs 1 = 4 * s.regs 0 ∧ t.regs 0 = s.regs 0 ∧ t.mem = s.mem
  initial _ h := h
  preserve _ _ _ _ hs _ hn := by unfold ready; rw [hn.2.2, hn.2.1]; exact hs

inductive Plan where
  | lookup | arithmetic | fenced (inner : Plan)
  deriving DecidableEq, Repr
open Plan

def code : Plan → Stmt
  | lookup => .basic (.ld 1 0)
  | arithmetic => .seq (.basic (.add 1 0 0)) (.basic (.add 1 1 1))
  | fenced p => .seq (.basic .fence) (code p)

theorem straight (p : Plan) : Straight (code p) = true := by
  induction p with
  | fenced _ ih => exact ih
  | _ => rfl

theorem correct (p : Plan) (s : MSt) (h : ready s) :
    spec.next s () (srun (code p) s) (scost (code p)) := by
  induction p with
  | lookup => exact ⟨h, rfl, rfl⟩
  | arithmetic =>
    refine ⟨?_, rfl, rfl⟩
    change s.regs 0 + s.regs 0 + (s.regs 0 + s.regs 0) = 4 * s.regs 0
    omega
  | fenced _ ih => exact ih

def build (p : Plan) : Certified spec id where
  program _ := emit (code p)
  checked s _ hs _ := ⟨_, _, straight_eval _ (straight p) s, correct p s hs⟩

def family : Family Plan spec id := Family.straight build fun p _ => straight p

def generate : Nat → List Plan
  | 0 => [lookup, arithmetic]
  | n+1 => [lookup, arithmetic] ++ (generate n).map fenced

def pool := generate 1
def anyPlan (_ : Plan) := true
def noLoad (p : Plan) := decide ((family.price p ()).get .load = 0)

theorem tradeoff : family.frontier () anyPlan pool = [lookup, arithmetic] := by decide
theorem restricted : family.frontier () noLoad pool = [arithmetic] := by decide
example : family.frontier () (fun _ => false) pool = [] := by decide
example : family.frontier () anyPlan [] = [] := by decide

/-- The selected result emits the two adds, not merely a design label. -/
example : (family.synthesize () noLoad pool).map
    (fun r => compile (gen ((family.implementation r).program ()))) =
    [compile (code arithmetic)] := rfl

/-- Any number of leading fences is represented by a no-costlier base case. -/
theorem covers : family.Covers () anyPlan pool := by
  intro p _
  induction p with
  | lookup => exact ⟨lookup, by decide, rfl, Cost.le_refl _⟩
  | arithmetic => exact ⟨arithmetic, by decide, rfl, Cost.le_refl _⟩
  | fenced p ih =>
    obtain ⟨q, hq, ok, le⟩ := ih rfl
    exact ⟨q, hq, ok, fun r => Nat.le_trans (le r) (Nat.le_add_left _ _)⟩

theorem pareto {p : Plan} (selected : p ∈ family.frontier () anyPlan pool) (q : Plan) :
    ¬ Dominates (family.price q ()) (family.price p ()) :=
  family.undominated covers selected q rfl

theorem arithmetic_price : family.price arithmetic () = mk 2 0 0 0 := by
  apply cost_ext <;> rfl

theorem lower (p : Plan) (ok : noLoad p = true) : mk 2 0 0 0 ≤ family.price p () := by
  induction p with
  | lookup => contradiction
  | arithmetic => rw [arithmetic_price]; exact Cost.le_refl _
  | fenced p ih =>
    have hp : noLoad p = true := by
      simp only [noLoad, decide_eq_true_eq] at ok ⊢
      change 0 + (family.price p ()).get .load = 0 at ok
      simpa using ok
    exact fun r => Nat.le_trans (ih hp r) (Nat.le_add_left _ _)

theorem optimal : noLoad arithmetic = true ∧
    ∀ p, noLoad p = true → family.price arithmetic () ≤ family.price p () :=
  family.optimal_of_bound (a := ()) (pool := pool) (by rw [restricted]; simp)
    (mk 2 0 0 0) lower arithmetic_price

end FormLang.Architecture.Synthesis.Lookup
