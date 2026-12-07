import FormLang.Experiments.X86Tso

/-! Aligned, non-overlapping abstract word indices and ordinary shared memory,
with the same CPU buffers as `X86Tso`. A locked CMPXCHG retires in one atomic
step only after the issuer's earlier stores have drained by existing FIFO
flush steps. Other CPUs may still have buffered stores. The result models the
observed word and ZF, not bus transactions, other flags, faults or timing. -/
namespace FormLang.Experiments.X86Locked
open X86Tso

structure Result where
  state : State
  observed : Nat
  success : Bool

def cmpxchg (s : State) (cpu addr expected desired : Nat) : Option Result :=
  if s.buf cpu = [] then
    let old := s.mem addr
    if old = expected then
      some ⟨{ s with mem := fun a => if a = addr then desired else s.mem a }, old, true⟩
    else some ⟨s, old, false⟩
  else none

theorem blocked_iff (s : State) (c a e d : Nat) :
    cmpxchg s c a e d = none ↔ ¬ fenceReady s c := by
  by_cases h : s.buf c = [] <;> simp [cmpxchg, fenceReady, h] <;> split <;> simp

theorem mismatch (s : State) (c a e d : Nat) (ready : fenceReady s c)
    (miss : s.mem a ≠ e) : cmpxchg s c a e d = some ⟨s, s.mem a, false⟩ := by
  simp [cmpxchg, show s.buf c = [] from ready, miss]

/-- The compared word is replaced immediately; every buffer and every other
word is unchanged, even if another CPU has a pending store to this address. -/
theorem match_effect (s : State) (c a d : Nat) (ready : fenceReady s c) :
    ∃ r, cmpxchg s c a (s.mem a) d = some r ∧ r.observed = s.mem a ∧
      r.success = true ∧ r.state.buf = s.buf ∧ r.state.mem a = d ∧
      ∀ b, b ≠ a → r.state.mem b = s.mem b := by
  simp [cmpxchg, show s.buf c = [] from ready]
  intro b ne eq
  exact (ne eq).elim

/-- CPU 0 flushes its older store before succeeding. CPU 1's pending store
cannot affect the comparison and still forwards to CPU 1 afterward. -/
theorem drain_then_succeed : let s := store (store initial 0 4 7) 1 4 9
    (cmpxchg s 0 4 7 8).isNone = true ∧
    ((flush s 0 >>= fun t => cmpxchg t 0 4 7 8).map fun r =>
      (r.success, r.observed, load r.state 0 4, load r.state 1 4)) = some (true, 7, 8, 9) := by decide

/-- Two atomic attempts expecting the initial value cannot both win when
serialized with no intervening write: the loser observes the winner's word. -/
theorem second_attempt_fails :
    ((cmpxchg initial 0 4 0 8 >>= fun r => cmpxchg r.state 1 4 0 9).map fun r =>
      (r.success, r.observed, r.state.mem 4)) = some (false, 8, 8) := by decide

end FormLang.Experiments.X86Locked
