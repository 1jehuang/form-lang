import FormLang.Architecture.BootExecution
import FormLang.Backend.X64DispatchLow

/-! Native low-VA dispatcher body runs refine executable boot histories.
The boundary models register setup and returned-token decoding, not boot.S. -/
namespace FormLang.Architecture.BootNativeExecution
open Isa Sys Concurrent BootPair BootDispatch
open Backend.X64 Backend.X64.Dispatch

private theorem stopped_det {P : List XInstr} {a b : Int} {x y z : XSt} {n m : Nat}
    (stop : fetchX P b = none) (h : XSteps P a x b y n) (g : XSteps P a x b z m) :
    y = z ∧ n = m := by
  induction h generalizing m with
  | refl =>
    cases g with
    | refl => exact ⟨rfl, rfl⟩
    | step hf _ _ => rw [stop] at hf; cases hf
  | step hf hn _ ih =>
    cases g with
    | refl => rw [stop] at hf; cases hf
    | step hf' hn' tail =>
      rw [hf] at hf'; cases hf'
      rw [hn] at hn'; cases hn'
      obtain ⟨rfl, rfl⟩ := ih stop tail
      exact ⟨rfl, rfl⟩

/-- All completed native body runs, not just the existential execution witness,
have the evaluator's memory. The abstract cost is deliberately not the native
retired count: the source counts 4/5 abstract operations, native 8/9 instructions. -/
theorem call_agrees {t v : XSt} {n : Nat} (entry : Low.Entry t)
    (run : XSteps body 0 t 11 v n) :
    (Low.view v).mem = (BootExecution.evaluate (Low.view t)).1.mem ∧
      n = ticks ((Low.view t).mem ((Low.view t).regs 1)) ∧
      (BootExecution.evaluate (Low.view t)).2 =
        price selected (decide ((Low.view t).mem ((Low.view t).regs 1) = 0)) := by
  obtain ⟨w, native, _, foot, _⟩ := Low.execute entry
  obtain ⟨rfl, rfl⟩ := stopped_det (by rfl) run native
  have sep : separated (Low.view t) := entry.sep
  obtain ⟨s, source, footprint⟩ := dispatch_exact (Low.view t) sep
  obtain ⟨rfl, cost⟩ := BootExecution.compiled_agrees source
  exact ⟨foot.trans footprint.symm, rfl, cost.symm⟩

/-- Native body instruction count is the evaluator's abstract instruction
component plus four address/test instructions, not the abstract resource vector. -/
theorem count_mapping {t v : XSt} {n : Nat} (entry : Low.Entry t)
    (run : XSteps body 0 t 11 v n) :
    n = (BootExecution.evaluate (Low.view t)).2.get .instr + 4 := by
  obtain ⟨_, count, cost⟩ := call_agrees entry run
  rw [count, cost]
  unfold ticks
  split <;> rename_i h <;> simp only [h, decide_true, decide_false] <;> rfl

/-- Native ABI setup changes only argument registers. It works for both caller
slots, including when the peer has already retired. -/
def setup (t : XSt) (i keep : Bool) : XSt :=
  (((t.set 7 (slot i)).set 6 (slot (!i))).set 2 (resume i keep)).set 1 result

theorem setup_abi (t : XSt) (i keep : Bool) : abi (Low.view (setup t i keep)) i keep := by
  simp [abi, Low.view, homeO, setup]

theorem setup_memory (t : XSt) (i keep : Bool) :
    (Low.view (setup t i keep)).mem = (Low.view t).mem := rfl

private def prefixState (t : XSt) :=
  exec1 (.test 0) (exec1 (.ld 0 14) (exec1 (.leaS 14 15 6)
    (exec1 (.st 14 2) (exec1 (.leaS 14 15 7) t))))

/-- Executable native body, including the actual load/test branch decision. -/
@[irreducible] def evaluate (t : XSt) : XSt × Nat :=
  let b := prefixState t
  if b.zf then (exec1 (.st 14 2) (exec1 (.leaS 14 15 1) b), 8)
  else (exec1 (.jmp 3) (exec1 (.st 14 0) (exec1 (.leaS 14 15 1) b)), 9)

theorem evaluate_sound (t : XSt) :
    XSteps body 0 t 11 (evaluate t).1 (evaluate t).2 := by
  have first : XSteps body 0 t 5 (prefixState t) 5 :=
    .step (i := .leaS 14 15 7) rfl rfl
      (.step (i := .st 14 2) rfl rfl
        (.step (i := .leaS 14 15 6) rfl rfl
          (.step (i := .ld 0 14) rfl rfl (.step (i := .test 0) rfl rfl .refl))))
  unfold evaluate
  dsimp only []
  split <;> rename_i h
  · have tail : XSteps body 5 (prefixState t) 11 _ 3 :=
      .step (i := .jz 4) (pc' := 9) rfl (by simp [next, h])
        (.step (i := .leaS 14 15 1) rfl rfl (.step (i := .st 14 2) rfl rfl .refl))
    exact first.trans tail
  · have tail : XSteps body 5 (prefixState t) 11 _ 4 :=
      .step (i := .jz 4) (pc' := 6) rfl (by simp [next, h])
        (.step (i := .leaS 14 15 1) rfl rfl
          (.step (i := .st 14 0) rfl rfl (.step (i := .jmp 3) rfl rfl .refl)))
    exact first.trans tail

/-- Every supplied completed body run has the native driver's actual complete
machine state and retired count, independently of translation admissibility. -/
theorem evaluate_agrees {t v : XSt} {n : Nat}
    (run : XSteps body 0 t 11 v n) : v = (evaluate t).1 ∧ n = (evaluate t).2 :=
  stopped_det (by rfl) run (evaluate_sound t)

/-- Native operational call-boundary driver follows the native result word. -/
def frame (initial : XSt) (keep : Nat → Bool) : Nat → Bool × XSt
  | 0 => (false, setup initial false (keep 0))
  | n+1 =>
    let out := (evaluate (frame initial keep n).2).1
    let i := BootExecution.decode ((Low.view out).mem result)
    (i, setup out i (keep (n+1)))

def input (initial : XSt) (keep : Nat → Bool) (n : Nat) := (frame initial keep n).2
def output (initial : XSt) (keep : Nat → Bool) (n : Nat) :=
  (evaluate (input initial keep n)).1

def Active (initial : XSt) (keep : Nat → Bool) (length : Nat) :=
  ∀ n, n+1 < length → (Low.view (output initial keep n)).mem result ≠ 0

/-- Supplied *native* runs with an executable call-boundary protocol. Entry is
an explicit paging/TLB obligation on each call. Neither abstract calls, caller
liveness, nor safe output states are assumed. `active` forbids calling after
zero but permits the last native call to return zero. -/
structure History (length : Nat) where
  input : Nat → XSt
  output : Nat → XSt
  retired : Nat → Nat
  keep : Nat → Bool
  caller : Nat → Bool
  initial : Init system (Low.view (input 0))
  first : caller 0 = false
  args : ∀ n, n < length → abi (Low.view (input n)) (caller n) (keep n)
  entry : ∀ n, n < length → Low.Entry (input n)
  call : ∀ n, n < length → XSteps body 0 (input n) 11 (output n) (retired n)
  setup : ∀ n, n+1 < length →
    (Low.view (input (n+1))).mem = (Low.view (output n)).mem
  dispatch : ∀ n, n+1 < length →
    caller (n+1) = BootExecution.decode ((Low.view (output n)).mem result)
  active : ∀ n, n+1 < length → (Low.view (output n)).mem result ≠ 0

namespace History
variable {length : Nat} (h : History length)

def sourceInput (n : Nat) := Low.view (h.input n)
def sourceOutput (n : Nat) := (BootExecution.evaluate (h.sourceInput n)).1
def event (n : Nat) := (h.caller n, h.keep n)
def cost (n : Nat) := (BootExecution.evaluate (h.sourceInput n)).2

theorem output_memory (n : Nat) (hn : n < length) :
    (Low.view (h.output n)).mem = (h.sourceOutput n).mem :=
  (call_agrees (h.entry n hn) (h.call n hn)).1

theorem native_count (n : Nat) (hn : n < length) :
    h.retired n = ticks ((h.sourceInput n).mem (slot (!(h.caller n)))) := by
  have eq := (call_agrees (h.entry n hn) (h.call n hn)).2.1
  change h.retired n = ticks ((h.sourceInput n).mem ((h.sourceInput n).regs 1)) at eq
  have arg : (h.sourceInput n).regs 1 = slot (!(h.caller n)) := (h.args n hn).2.1
  rw [arg] at eq
  exact eq

theorem cost_mapping (n : Nat) (hn : n < length) :
    h.retired n = (h.cost n).get .instr + 4 :=
  count_mapping (h.entry n hn) (h.call n hn)

private theorem checked (n : Nat) (hn : n < length) :
    Safe system (h.sourceInput n) ∧ Enabled system (h.sourceInput n) (h.event n) := by
  induction n with
  | zero => exact ⟨fun i => .inl (h.initial i), h.initial _, h.args 0 hn⟩
  | succ n ih =>
    obtain ⟨safe, enabled⟩ := ih (by omega)
    have run : Step system (h.sourceInput n) (h.event n) (h.sourceOutput n) (h.cost n) :=
      BootExecution.evaluate_compiled _
    have post := (linked.checked.refines safe enabled run).2
    have mem : (h.sourceInput (n+1)).mem = (h.sourceOutput n).mem :=
      (h.setup n hn).trans (h.output_memory n (by omega))
    have active : (h.sourceOutput n).mem result ≠ 0 := by
      rw [← h.output_memory n (by omega)]; exact h.active n hn
    obtain ⟨i, live, chosen⟩ := (decision safe enabled run).2 active
    have caller : h.caller (n+1) = i := by
      rw [h.dispatch n hn, h.output_memory n (by omega), chosen, BootExecution.decode_token]
    refine ⟨?_, ?_, h.args (n+1) hn⟩
    · intro i
      change (h.sourceInput (n+1)).mem (slot i) = token i ∨
        (h.sourceInput (n+1)).mem (slot i) = 0
      rw [mem]
      exact post i
    · change Live (h.sourceInput (n+1)) (h.caller (n+1))
      unfold Live at live ⊢
      rw [mem, caller]
      exact live

/-- Abstract costs and register scratch values come from the actual evaluator.
Every memory observation comes from the supplied native runs via `output_memory`.
No `Isa.Step` premise is required. -/
def execution : BootProgress.Execution length where
  input := h.sourceInput
  output := h.sourceOutput
  event := h.event
  cost := h.cost
  initial := h.initial
  enabled n hn := (h.checked n hn).2
  call n _ := BootExecution.evaluate_compiled _
  setup n hn i := congrFun ((h.setup n hn).trans (h.output_memory n (by omega))) (slot i)
  dispatch n hn := by
    obtain ⟨i, _, chosen⟩ := (decision (h.checked n (by omega)).1
      (h.checked n (by omega)).2 (BootExecution.evaluate_compiled (h.sourceInput n))).2
      (by change (h.sourceOutput n).mem result ≠ 0
          rw [← h.output_memory n (by omega)]; exact h.active n hn)
    change (h.sourceOutput n).mem result = token i at chosen
    change (h.sourceOutput n).mem result = token (h.caller (n+1))
    rw [h.dispatch n hn, h.output_memory n (by omega), chosen, BootExecution.decode_token]

theorem peer_preserved (n : Nat) (hn : n < length) :
    (Low.view (h.output n)).mem (slot (!(h.caller n))) =
      (Low.view (h.input n)).mem (slot (!(h.caller n))) := by
  rw [h.output_memory n hn]
  exact ((system (h.caller n)).impl.checked.refines
    ((h.checked n hn).1 _) (h.checked n hn).2
    (BootExecution.evaluate_compiled (h.sourceInput n))).1.2.1

/-- The actual native result is a safe token for the next caller. -/
theorem returned_token (n : Nat) (hn : n+1 < length) :
    (Low.view (h.output n)).mem result = token (h.caller (n+1)) := by
  rw [h.output_memory n (by omega)]
  exact h.execution.dispatch n hn

theorem bounded_wait (n : Nat) (hn : n+1 < length) (i : Bool)
    (live : Live (Low.view (h.input n)) i) :
    h.caller n = i ∨ h.caller (n+1) = i :=
  h.execution.bounded_wait n hn i live

/-- Terminal equivalence reads the actual native result and native slots. -/
theorem terminal (n : Nat) (hn : n < length) :
    (Low.view (h.output n)).mem result = 0 ↔
      ∀ i, (Low.view (h.output n)).mem (slot i) = 0 := by
  rw [h.output_memory n hn]
  exact h.execution.terminal n hn

theorem retired_stays_retired (i : Bool) {n m : Nat} (le : n ≤ m) (hm : m < length)
    (dead : (Low.view (h.input n)).mem (slot i) = 0) :
    (Low.view (h.input m)).mem (slot i) = 0 := by
  apply no_resurrection i h.sourceInput h.event le dead
  intro k _ hkm
  exact ⟨h.sourceOutput k, h.cost k, (h.checked k (by omega)).2,
    BootExecution.evaluate_compiled _, h.execution.setup k (by omega) i⟩

end History

/-- Only initialization, per-call low-address translation admissibility, and
stopping after zero remain. ABI setup, native calls and dispatch are computed. -/
def execution (initial : XSt) (keep : Nat → Bool) (length : Nat)
    (start : Init system (Low.view initial))
    (entry : ∀ n, n < length → Low.Entry (input initial keep n))
    (active : Active initial keep length) : History length where
  input := input initial keep
  output := output initial keep
  retired n := (evaluate (input initial keep n)).2
  keep := keep
  caller n := (frame initial keep n).1
  initial := start
  first := rfl
  args n _ := by cases n <;> exact setup_abi _ _ _
  entry := entry
  call n _ := evaluate_sound _
  setup n _ := rfl
  dispatch n _ := rfl
  active := active

end FormLang.Architecture.BootNativeExecution
