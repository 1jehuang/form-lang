import Lean
import FormLang.Architecture.BootProgress

namespace FormLang.Architecture.BootProgress.Regression
open Isa Sys Concurrent BootPair BootDispatch

def event (n : Nat) : Bool × Bool := (decide (n ≠ 0), false)

def args (i : Bool) : Nat → Nat :=
  fun r => if r = 0 then slot i else if r = 1 then slot (!i)
    else if r = 2 then 0 else if r = 3 then result else 0

def memory : Nat → Nat :=
  fun j => if j = slot false then token false else if j = slot true then token true else 0

def evaluate (s : MSt) := (Isa.exec 5 (gen dispatch) s).getD (s, 0)

def inputs : Nat → MSt
  | 0 => ⟨args false, memory⟩
  | n+1 => ⟨args (event (n+1)).1, (evaluate (inputs n)).1.mem⟩

def outputs (n : Nat) := (evaluate (inputs n)).1

def execution : Execution 2 where
  input := inputs
  output := outputs
  event := event
  cost n := (evaluate (inputs n)).2
  initial := by intro i; cases i <;> rfl
  enabled n hn := by
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  call n hn := by
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl <;>
      exact compile_run (exec_sound 5 _ _ _ _ rfl)
  setup _ _ _ := rfl
  dispatch n hn := by
    have : n = 0 := by omega
    subst n
    rfl

example : (execution.event 1).1 = true :=
  execution.peer_selected 0 (by decide) true (by rfl) (by decide)

example : ∃ i, Live (execution.input 0) i ∧ (execution.event 0).1 ≠ i ∧
    (execution.event 1).1 = i :=
  (execution.tight_wait 0 (by decide) (by intro i; cases i <;> rfl)).2

example : ∀ i, (execution.output 1).mem (slot i) = 0 :=
  (execution.terminal 1 (by decide)).mp rfl

/-- A dispatcher that selected false again would contradict its returned token. -/
example : (execution.output 0).mem result ≠ token false := by decide

open Lean in
run_meta do
  for n in #[``Execution.safe_input, ``Execution.safe_output, ``Execution.peer_selected,
             ``Execution.bounded_wait, ``Execution.single_choice_misses,
             ``Execution.tight_wait, ``Execution.terminal, ``execution] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 finite retirement: {n}: {axs}"

end FormLang.Architecture.BootProgress.Regression
