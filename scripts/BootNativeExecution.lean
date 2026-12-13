import Lean
import FormLang.Architecture.BootImageEntry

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

/-- Warm both job stack pages by real low-address loads before entering the
call-boundary protocol. Deliberately start with a nonzero GP in each wrapper. -/
def warmStack (s : XSt) (i : Bool) := exec1 (.ld 0 13) (s.set 13 (BootWrapped.stack i))
def stacked := warmStack (warmStack initial false) true

theorem stacked_init : Init system (Low.view stacked) := by
  intro i
  change (Low.view stacked).mem (slot i) = token i
  cases i <;> decide +kernel

theorem stacked_ready : Translation stacked := by
  constructor
  · decide +kernel
  · intro i w
    cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel
  · apply cached_hit; unfold Cached; decide +kernel

theorem pages : ∀ i w, Low.Hit stacked.m (BootWrapped.stack i) w := by
  intro i w
  cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel

theorem wrapped_trace : ∃ h : BootWrapped.Calls (count stacked keep 6),
    (List.range 4).map h.caller = [false,true,false,false] ∧
    (List.range 4).map h.retired = [22,22,21,21] ∧
    ∀ i, (Low.view (h.after 3)).mem (slot i) = 0 := by
  obtain ⟨h,callers,_,_,post⟩ := BootWrapped.realize stacked_init stacked_ready
    (by decide +kernel) pages keep 6 (fun n => n+1) (fun _ => 0x100000)
  have len : count stacked keep 6 = 4 := by decide +kernel
  refine ⟨h,?_,?_,?_⟩
  · rw [callers]; decide +kernel
  · have ticks (n : Nat) (hn : n < 4) := (post n (by omega)).1
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp only [List.map_cons, List.map_nil, ticks 0 (by decide), ticks 1 (by decide),
      ticks 2 (by decide), ticks 3 (by decide)]
    decide +kernel
  · apply (h.terminal 3 (by omega)).mp
    rw [(post 3 (by omega)).2]; decide +kernel

open Lean in
run_meta do
  for n in #[``call_agrees, ``count_mapping, ``setup_abi, ``setup_memory, ``evaluate_sound,
      ``evaluate_agrees, ``execution,
      ``History.execution, ``History.output_memory, ``History.native_count, ``History.cost_mapping,
      ``History.returned_token, ``History.peer_preserved, ``History.bounded_wait,
      ``History.terminal, ``History.retired_stays_retired, ``initialized, ``ready,
      ``input_entry, ``count_spec, ``History.two_retirements, ``History.zero_requires_two,
      ``drive, ``stopped, ``length_eq, ``history, ``Low.wrapped, ``BootWrapped.realize,
      ``BootWrapped.Calls.refines, ``BootWrapped.Calls.terminal, ``BootWrapped.Calls.bounded_wait,
      ``BootWrapped.Calls.retired_stays_retired, ``wrapped_trace,
      ``BootCallSite.linked, ``BootCallSite.prepare, ``BootCallSite.execute,
      ``BootImageEntry.admitted, ``BootImageEntry.histories] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 native execution: {n}: {axs}"

end FormLang.Architecture.BootNativeExecution.Regression

open FormLang.Architecture in
open FormLang.Backend.X64.Dispatch in
def main (args : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile (args.headD ".lake/serverless/paired.elf")
  unless PairedImage.accept b do
    IO.eprintln "FAIL: dispatch image admission"
    return 1
  let s := BootImageEntry.prepare b
  let keep := BootNativeExecution.Regression.keep
  let calls := BootNativeExecution.count s keep 6
  let result := fun n => (Low.view (BootNativeExecution.output s keep n)).mem BootPair.result
  if calls != 4 || (List.range calls).map result !=
      [BootPair.token true, BootPair.token false, BootPair.token false, 0] then
    IO.eprintln "FAIL: image-derived supervisor dispatch history"
    return 1
  IO.println "PASS: admitted ELF, five supervisor translations, four calls and exact terminal return"
  return 0
