import Lean
import FormLang.Architecture.BootNativeStop

namespace FormLang.Architecture.BootNativeExecution.Regression
open Isa Sys Concurrent BootPair BootDispatch
open Backend.X64 Backend.X64.Dispatch

/-- Begin with Low's real cold-page-table warmup, initialize both live slots
using machine stores, then let the native driver perform all ABI setup. -/
def initial : XSt :=
  exec1 (.st 14 0)
    (((Low.ready Low.warm (token false) (token true)).set 0 (token false)).set 14 (token false))

def keep (n : Nat) : Bool := decide (n = 0 ∨ n = 2)

theorem initialized : Init system (Low.view initial) := by
  intro i
  change (Low.view initial).mem (slot i) = token i
  cases i <;> decide +kernel

private def Cached (m : X86.MSt) (a : Nat) (write : Bool) : Prop :=
  let f := (X86.look m.tlb (X86.pcid m) (X86.vpn a)).getD 0
  a < X86.KBASE ∧ X86.look m.tlb (X86.pcid m) (X86.vpn a) = some f ∧
    (!write || X86.dBit f) = true ∧
    X86.allowed m write (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f + a % 4096 = a

private theorem cached_hit {m a w} (h : Cached m a w) : Low.Hit m a w :=
  ⟨h.1, _, h.2⟩

/-- Check translation permissions once, not at every computed input. -/
theorem ready : Translation initial := by
  constructor
  · decide +kernel
  · intro i w
    cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel
  · apply cached_hit; unfold Cached; decide +kernel

def history := drive initial keep 6 initialized ready

theorem length_eq : count initial keep 6 = 4 := by decide +kernel
example : count initial keep 0 = 0 := rfl
example : count initial (fun _ => true) 3 = 3 := by decide +kernel
example : count initial (fun _ => false) 3 = 2 := by decide +kernel

example : (List.range 4).map history.caller = [false, true, false, false] := by decide +kernel
example : (List.range 4).map (fun n => (Low.view (history.output n)).mem result) =
    [token true, token false, token false, 0] := by decide +kernel
example : (List.range 4).map history.retired = [9, 9, 8, 8] := by decide +kernel
example : (List.range 4).map (fun n => (history.cost n).get .instr) = [5, 5, 4, 4] := by
  decide +kernel
example (n : Nat) (hn : n < 4) : history.retired n = (history.cost n).get .instr + 4 :=
  history.cost_mapping n (by rw [length_eq]; exact hn)

example : history.caller 0 = true ∨ history.caller 1 = true :=
  history.bounded_wait 0 (by rw [length_eq]; decide) true (by unfold Live; decide +kernel)

example : (Low.view (history.output 0)).mem result ≠ token false := by decide +kernel

example : ∀ n, n < 4 →
    (Low.view (history.output n)).mem = (BootExecution.evaluate (Low.view (history.input n))).1.mem :=
  fun n hn => history.output_memory n (by rw [length_eq]; exact hn)

example : (Low.view (history.output 2)).mem (slot true) =
    (Low.view (history.input 2)).mem (slot true) := by
  have caller : history.caller 2 = false := by decide +kernel
  simpa only [caller, Bool.not_false] using history.peer_preserved 2 (by rw [length_eq]; decide)

example : (Low.view (history.input 3)).mem (slot true) = 0 :=
  history.retired_stays_retired true (n := 2) (m := 3)
    (by decide) (by rw [length_eq]; decide) (by decide +kernel)

example : ∀ i, (Low.view (history.output 3)).mem (slot i) = 0 :=
  (history.terminal 3 (by rw [length_eq]; decide)).mp (by decide +kernel)

example : (Low.view (history.output 1)).mem result = token (history.caller 2) :=
  history.returned_token 1 (by rw [length_eq]; decide)

example : ¬ Active initial keep 5 := by
  intro h
  exact h 3 (by decide) (by decide +kernel)

example : (Low.view (history.output 2)).mem 42 = (Low.view initial).mem 42 := by decide +kernel

example {t v : XSt} {n : Nat} (entry : Low.Entry t) (run : XSteps body 0 t 11 v n) :
    n = ticks ((Low.view t).mem ((Low.view t).regs 1)) := (call_agrees entry run).2.1

open Lean in
run_meta do
  for n in #[``call_agrees, ``count_mapping, ``setup_abi, ``setup_memory, ``evaluate_sound,
      ``evaluate_agrees, ``execution,
      ``History.execution, ``History.output_memory, ``History.native_count, ``History.cost_mapping,
      ``History.returned_token, ``History.peer_preserved, ``History.bounded_wait,
      ``History.terminal, ``History.retired_stays_retired, ``initialized, ``ready,
      ``input_entry, ``count_spec, ``History.two_retirements, ``History.zero_requires_two,
      ``drive, ``stopped, ``length_eq, ``history] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 native execution: {n}: {axs}"

end FormLang.Architecture.BootNativeExecution.Regression
