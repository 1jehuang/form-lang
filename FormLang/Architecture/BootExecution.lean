import FormLang.Architecture.BootProgress

/-! An executable call-boundary driver for the selected compiled dispatcher.
The driver performs ABI setup and decodes the actual result word. It does not
model boot.S, interrupt entry, paging, or instruction-fetch decoding. -/
namespace FormLang.Architecture.BootExecution
open Isa Sys Concurrent BootPair BootDispatch

/-- Only registers change at the ABI boundary. -/
def setup (s : MSt) (i keep : Bool) : MSt :=
  ⟨fun r => if r = 0 then slot i else if r = 1 then slot (!i)
    else if r = 2 then resume i keep else if r = 3 then result else s.regs r, s.mem⟩

theorem setup_abi (s : MSt) (i keep : Bool) : abi (setup s i keep) i keep := by
  simp [abi, setup]

/-- A failed interpreter would use the default, but `evaluate_sound` proves
that the selected dispatcher always returns with this fixed fuel. -/
def evaluate (s : MSt) := (Isa.exec 5 (gen dispatch) s).getD (s, 0)

theorem evaluate_sound (s : MSt) :
    Eval (gen dispatch) s (evaluate s).1 (evaluate s).2 := by
  apply exec_sound 5
  unfold evaluate
  have code : gen dispatch = .seq (.seq (.basic (.st 0 2)) (.basic (.ld 16 1)))
      (.ifz 16 (.basic (.st 3 2)) (.basic (.st 3 16))) := rfl
  simp only [code, Isa.exec, Option.bind_some, Option.map_some]
  split <;> rfl

theorem evaluate_compiled (s : MSt) :
    Steps (compile (gen dispatch)) 0 s (compile (gen dispatch)).length
      (evaluate s).1 (evaluate s).2 :=
  compile_run (evaluate_sound s)

/-- Every completed run of the selected compiled code has this computed state
and cost. Thus the driver is linked to supplied runs, not merely to a separately
chosen abstract post-state. -/
theorem compiled_agrees {s t : MSt} {c : Cost Res}
    (run : Steps (compile (gen dispatch)) 0 s (compile (gen dispatch)).length t c) :
    t = (evaluate s).1 ∧ c = (evaluate s).2 :=
  Steps.det (fetch_end _) run (evaluate_compiled s)

/-- This decoder is used only for nonzero, safe dispatcher results. -/
def decode (value : Nat) : Bool := decide (value = token true)

theorem decode_token (i : Bool) : decode (token i) = i := by cases i <;> decide

/-- A total operational history. At zero result the driver can still be
computed, but only its active prefix is certified as a boot execution. -/
def frame (initial : MSt) (keep : Nat → Bool) : Nat → Bool × MSt
  | 0 => (false, setup initial false (keep 0))
  | n+1 =>
    let out := (evaluate (frame initial keep n).2).1
    let i := decode (out.mem result)
    (i, setup out i (keep (n+1)))

def input (initial : MSt) (keep : Nat → Bool) (n : Nat) := (frame initial keep n).2

def output (initial : MSt) (keep : Nat → Bool) (n : Nat) :=
  (evaluate (input initial keep n)).1

def event (initial : MSt) (keep : Nat → Bool) (n : Nat) :=
  ((frame initial keep n).1, keep n)

def cost (initial : MSt) (keep : Nat → Bool) (n : Nat) :=
  (evaluate (input initial keep n)).2

theorem input_abi (initial : MSt) (keep : Nat → Bool) (n : Nat) :
    abi (input initial keep n) (event initial keep n).1 (event initial keep n).2 := by
  cases n <;> exact setup_abi _ _ _

theorem setup_memory (initial : MSt) (keep : Nat → Bool) (n j : Nat) :
    (input initial keep (n+1)).mem j = (output initial keep n).mem j := rfl

theorem next_event (initial : MSt) (keep : Nat → Bool) (n : Nat) :
    (event initial keep (n+1)).1 = decode ((output initial keep n).mem result) := rfl

theorem call (initial : MSt) (keep : Nat → Bool) (n : Nat) :
    Step system (input initial keep n) (event initial keep n)
      (output initial keep n) (cost initial keep n) :=
  evaluate_compiled _

/-- The only progress premise is that we do not call again after termination.
In particular caller liveness, ABI arguments, memory preservation and following
the returned token are not assumed. -/
def Active (initial : MSt) (keep : Nat → Bool) (length : Nat) :=
  ∀ n, n+1 < length → (output initial keep n).mem result ≠ 0

private theorem input_checked (initial : MSt) (keep : Nat → Bool) (length : Nat)
    (start : Init system initial) (active : Active initial keep length)
    (n : Nat) (hn : n < length) :
    Safe system (input initial keep n) ∧
      Enabled system (input initial keep n) (event initial keep n) := by
  induction n with
  | zero =>
    exact ⟨fun i => .inl (start i), start false, input_abi _ _ _⟩
  | succ n ih =>
    obtain ⟨safe, enabled⟩ := ih (by omega)
    have run := call initial keep n
    have post := (linked.checked.refines safe enabled run).2
    obtain ⟨i, live, chosen⟩ := (decision safe enabled run).2 (active n hn)
    have caller : (event initial keep (n+1)).1 = i := by
      rw [next_event, chosen, decode_token]
    refine ⟨?_, ?_, input_abi _ _ _⟩
    · intro i
      change Live (input initial keep (n+1)) i ∨ _
      unfold Live
      rw [setup_memory]
      exact post i
    · rw [caller]
      exact live

/-- Construct the finite history from actual compiled executions. No setup,
dispatch, caller-enabledness, or per-call execution premises remain. -/
def execution (initial : MSt) (keep : Nat → Bool) (length : Nat)
    (start : Init system initial) (active : Active initial keep length) :
    BootProgress.Execution length where
  input := input initial keep
  output := output initial keep
  event := event initial keep
  cost := cost initial keep
  initial := start
  enabled n hn := (input_checked initial keep length start active n hn).2
  call n _ := call initial keep n
  setup n _ i := setup_memory initial keep n (slot i)
  dispatch n hn := by
    have checked := input_checked initial keep length start active n (by omega)
    obtain ⟨i, _, chosen⟩ := (decision checked.1 checked.2 (call initial keep n)).2
      (active n hn)
    rw [next_event, chosen, decode_token]

/-- The noncaller slot is preserved whether live or already retired. -/
theorem peer_preserved (initial : MSt) (keep : Nat → Bool) (length : Nat)
    (start : Init system initial) (active : Active initial keep length)
    (n : Nat) (hn : n < length) :
    (output initial keep n).mem (slot (!(event initial keep n).1)) =
      (input initial keep n).mem (slot (!(event initial keep n).1)) := by
  have checked := input_checked initial keep length start active n hn
  exact ((system (event initial keep n).1).impl.checked.refines
    (checked.1 _) checked.2 (call initial keep n)).1.2.1

/-- Once retired, a job stays retired through every later call boundary in
this finite history, including calls made while its peer is the sole survivor. -/
theorem retired_stays_retired (initial : MSt) (keep : Nat → Bool) (length : Nat)
    (start : Init system initial) (active : Active initial keep length)
    (i : Bool) {n m : Nat} (le : n ≤ m) (hm : m < length)
    (dead : (input initial keep n).mem (slot i) = 0) :
    (input initial keep m).mem (slot i) = 0 := by
  apply no_resurrection i (input initial keep) (event initial keep) le dead
  intro k _ hkm
  exact ⟨output initial keep k, cost initial keep k,
    (input_checked initial keep length start active k (by omega)).2,
    call initial keep k, setup_memory initial keep k (slot i)⟩

end FormLang.Architecture.BootExecution
