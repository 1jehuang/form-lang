import Init

/-! Conditional safety for a Rust transition model. The caller supplies the actual
step semantics (including exceptional control flow) and evidence for local checks.
No correspondence between a particular Rust program and this model is assumed. -/

namespace FormLang.RustClosure

variable {State : Type u}

/-- Every finite execution prefix ends at a reachable state. -/
inductive Reachable (initial : State → Prop) (step : State → State → Prop) : State → Prop
  | start {s} : initial s → Reachable initial step s
  | next {s t} : Reachable initial step s → step s t → Reachable initial step t

variable {initial inv : State → Prop} {step checked : State → State → Prop}

/-- Only edges out of actually reachable states need a preservation proof. -/
theorem finite_execution_safe
    (base : ∀ s, initial s → inv s)
    (localStep : ∀ s t, Reachable initial step s → step s t → inv s → inv t)
    {endState} (run : Reachable initial step endState) : inv endState := by
  induction run with
  | start h => exact base _ h
  | next prefixRun edge ih => exact localStep _ _ prefixRun edge ih

/-- Separate the graph coverage obligation from individual edge checks.
Coverage is measured against the actual graph, not the checked subgraph. -/
theorem checked_execution_safe
    (base : ∀ s, initial s → inv s)
    (cover : ∀ s t, Reachable initial step s → step s t → checked s t)
    (preserve : ∀ s t, Reachable initial step s → checked s t → inv s → inv t)
    {endState} (run : Reachable initial step endState) : inv endState :=
  finite_execution_safe base
    (fun s t reach edge => preserve s t reach (cover s t reach edge)) run

/-- Checking the safe self-loop misses the exit to an unsafe state. Even a
nonempty checked subgraph with only real edges and sound checks is insufficient. -/
theorem missing_edge_unsound :
    ∃ (initial inv : Bool → Prop) (step checked : Bool → Bool → Prop),
      (∀ s, initial s → inv s) ∧
      (∀ s t, checked s t → step s t) ∧
      (∃ s t, initial s ∧ checked s t) ∧
      (∀ s t, Reachable initial step s → checked s t → inv s → inv t) ∧
      (∃ s t, Reachable initial step s ∧ step s t ∧ ¬ checked s t ∧
        Reachable initial step t ∧ ¬ inv t) := by
  refine ⟨(· = false), (· = false), (fun s _ => s = false),
    (fun s t => s = false ∧ t = false), fun _ h => h, fun _ _ h => h.1,
    ⟨false, false, rfl, rfl, rfl⟩, fun _ _ _ h _ => h.2,
    false, true, .start rfl, rfl, ?_, .next (.start (s := false) rfl) rfl, ?_⟩
  · intro h
    cases h.2
  · decide

end FormLang.RustClosure
