import Lean
import FormLang.Architecture.Progress

namespace FormLang.Architecture.ProgressRegression
open Isa Sys Concurrent

/-- Independent register counters. Both programs actually execute instructions. -/
def bump (i : Bool) : Sys Unit := do
  let one ← imm 1
  setAdd (arg i.toNat) (arg i.toNat) one

def counters (i : Bool) : Component Nat Unit where
  spec := Example.counter
  view s := s.regs i.toNat
  rely s t := t = s
  stable _ _ _ _ := trivial
  impl := {
    program := fun _ => gen (bump i)
    checked := by
      intro s _ _ _
      cases i <;> exact ⟨_, _, straight_eval _ rfl s, rfl, rfl⟩ }

theorem compatible : Compatible counters := by
  rintro s ⟨i, _⟩ t c _ _ run j ne
  have eval := sys_straight (bump i) (by cases i <;> rfl) s
  obtain ⟨rfl, _⟩ := Steps.det (fetch_end _) eval run
  change j ≠ i at ne
  cases i <;> cases j <;> first | contradiction | rfl

def states (schedule : Nat → Bool) : Trace MSt
  | 0 => ⟨fun _ => 0, fun _ => 0⟩
  | n+1 => srun (gen (bump (schedule n))) (states schedule n)

def events (schedule : Nat → Bool) (n : Nat) := (schedule n, ())
def costs (schedule : Nat → Bool) (n : Nat) := costOf (bump (schedule n))

theorem runs (f : Nat → Bool) (n : Nat) :
    Step counters (states f n) (events f n) (states f (n+1)) (costs f n) :=
  sys_straight (bump (f n)) (by cases f n <;> rfl) (states f n)

def alternating (n : Nat) := decide (n % 2 = 1)

theorem both_grow (i : Bool) (v : Nat) :
    leadsTo ((counters i).view ∘ states alternating) (· = v) (· > v) := by
  refine component_progress counters i (fun _ _ h => h) ?law compatible (states alternating)
    (events alternating) (costs alternating) (fun _ => rfl) (fun _ => trivial) (runs alternating) ?fair
  case fair =>
    intro n
    cases i
    · exact ⟨2*n, by omega, by simp [events, alternating]⟩
    · exact ⟨2*n+1, by omega, by simp [events, alternating, Nat.add_mod]⟩
  · intro y _ steps n hn
    obtain ⟨_, _, _, h⟩ := steps n
    have inc : y (n+1) = y n + 1 := h.1
    exact ⟨n+1, Nat.le_succ _, by omega⟩

def unfair (_ : Nat) := false

/-- Valid compiled calls and continuous enabledness do not prevent starvation. -/
theorem starvation :
    Init counters (states unfair 0) ∧
    (∀ n, Enabled counters (states unfair n) (events unfair n) ∧
      Enabled counters (states unfair n) (true, ()) ∧
      Step counters (states unfair n) (events unfair n) (states unfair (n+1)) (costs unfair n)) ∧
    ¬ (privateView counters true (fun _ _ h => h)).VisibleOften (events unfair) ∧
    ¬ leadsTo ((counters true).view ∘ states unfair) (· = 0) (· > 0) := by
  refine ⟨fun _ => rfl, fun n => ⟨trivial, trivial, runs unfair n⟩, ?_, ?_⟩
  · intro fair
    obtain ⟨_, _, _, eq⟩ := fair 0
    contradiction
  · intro live
    obtain ⟨m, le, gt⟩ := live 0 rfl
    have zero : (states unfair m).regs 1 = 0 := by
      clear gt le
      induction m with
      | zero => rfl
      | succ _ ih => exact ih
    exact Nat.not_lt_of_ge (Nat.le_of_eq zero) gt

open Lean in
run_meta do
  for n in #[``Observer.progress, ``component_progress, ``compatible, ``runs,
             ``both_grow, ``starvation] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5: {n}: {axs}"

end FormLang.Architecture.ProgressRegression
