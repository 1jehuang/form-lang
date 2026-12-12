import Lean
import FormLang.Architecture.BootExecution

namespace FormLang.Architecture.BootExecution.Regression
open Isa Sys Concurrent BootPair BootDispatch

/-- Deliberately nontrivial registers and unrelated memory, both retained
through setup except for the four argument registers. -/
def initial : MSt :=
  ⟨fun r => 37 + r, fun j => if j = slot false then token false
    else if j = slot true then token true else 91 + j⟩

def keep (n : Nat) : Bool := decide (n = 0 ∨ n = 2)

theorem initialized : Init system initial := by intro i; cases i <;> rfl

theorem active : Active initial keep 4 := by
  intro n hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

def history : BootProgress.Execution 4 := execution initial keep 4 initialized active

/-- Selection is not a hard-coded alternation: the last two calls go to the
same job because its peer has already retired. -/
example : (List.range 4).map (fun n => (history.event n).1) =
    [false, true, false, false] := by decide

example : (List.range 4).map (fun n => (history.output n).mem result) =
    [token true, token false, token false, 0] := by decide

example : ∀ n, n < 4 →
    Steps (compile (gen dispatch)) 0 (history.input n)
      (compile (gen dispatch)).length (history.output n) (history.cost n) := by
  intro n _
  exact evaluate_compiled _

example : ∀ n, n < 4 → Safe system (history.output n) := history.safe_output

example : (history.input 2).mem (slot true) = 0 := by decide

/-- A foreign call preserves an already retired peer. -/
example : (history.output 2).mem (slot true) = (history.input 2).mem (slot true) :=
  peer_preserved initial keep 4 initialized active 2 (by decide)

example : (history.output 3).mem result = 0 := by decide

example : (history.input 3).mem (slot true) = 0 :=
  retired_stays_retired initial keep 4 initialized active true
    (n := 2) (m := 3) (by decide) (by decide) (by decide)

example {t : MSt} {c : Cost Res}
    (run : Steps (compile (gen dispatch)) 0 (history.input 2)
      (compile (gen dispatch)).length t c) :
    t = history.output 2 ∧ c = history.cost 2 := compiled_agrees run

example : ∀ i, (history.output 3).mem (slot i) = 0 :=
  (history.terminal 3 (by decide)).mp (by decide)

example : (history.output 0).mem result ≠ token false := by decide

/-- Taking a fifth call after zero is not an active prefix. -/
example : ¬ Active initial keep 5 := by
  intro h
  exact h 3 (by decide) (by decide)

example (n j : Nat) : (input initial keep (n+1)).mem j =
    (output initial keep n).mem j := setup_memory initial keep n j

example : (history.input 0).regs 8 = initial.regs 8 := rfl

example : (history.output 2).mem 42 = initial.mem 42 := by decide

open Lean in
run_meta do
  for n in #[``evaluate_sound, ``evaluate_compiled, ``compiled_agrees,
      ``setup_abi, ``setup_memory, ``execution, ``peer_preserved,
      ``retired_stays_retired, ``history] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 executable history: {n}: {axs}"

end FormLang.Architecture.BootExecution.Regression
