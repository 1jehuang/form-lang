import FormLang.Architecture.BootNativeEntry

/-! Truncate the native driver at the first zero result, inclusive. A fuel
limit is not a liveness assumption: an exhausted prefix may still be active. -/
namespace FormLang.Architecture.BootNativeExecution
open Isa Sys Concurrent BootPair BootDispatch
open Backend.X64 Backend.X64.Dispatch

variable (initial : XSt) (keep : Nat → Bool)

def count : Nat → Nat
  | 0 => 0
  | n+1 => if count n = n ∧ (n = 0 ∨ (Low.view (output initial keep (n-1))).mem result ≠ 0)
           then n+1 else count n

theorem count_spec (fuel : Nat) :
    count initial keep fuel ≤ fuel ∧ Active initial keep (count initial keep fuel) ∧
    (count initial keep fuel < fuel → ∃ n, count initial keep fuel = n+1 ∧
      (Low.view (output initial keep n)).mem result = 0) := by
  induction fuel with
  | zero => simp [count, Active]
  | succ n ih =>
    obtain ⟨le, active, stop⟩ := ih
    rw [count]
    split
    · rename_i h
      refine ⟨Nat.le_refl _, ?_, fun h => by omega⟩
      intro m hm
      by_cases eq : n = m+1
      · subst n; exact h.2.resolve_left (by omega)
      exact active m (by omega)
    · rename_i h
      refine ⟨by omega, active, fun _ => ?_⟩
      by_cases eq : count initial keep n = n
      · cases n with
        | zero => exact False.elim (h ⟨eq,.inl rfl⟩)
        | succ n => exact ⟨n,eq, Classical.byContradiction fun nz => h ⟨eq,.inr nz⟩⟩
      exact stop (by omega)

namespace History
variable {length : Nat} (h : History length)

theorem retires {n : Nat} (hn : n < length) (off : h.keep n = false) :
    (Low.view (h.output n)).mem (slot (h.caller n)) = 0 := by
  rw [h.output_memory n hn]
  have post := ((system (h.caller n)).impl.checked.refines
    (h.execution.safe_input n hn _) (h.execution.enabled n hn) (h.execution.call n hn)).1.1
  change (h.sourceOutput n).mem (slot (h.caller n)) = resume (h.caller n) (h.keep n) at post
  rw [off] at post
  exact post

/-- Two retirement requests, even separated by arbitrarily many yields, exhaust
both jobs. No valid native history can include a subsequent dispatch. -/
theorem two_retirements {n m : Nat} (lt : n < m) (hm : m < length)
    (firstOff : h.keep n = false) (lastOff : h.keep m = false) :
    (Low.view (h.output m)).mem result = 0 ∧ length = m+1 := by
  have dead := h.retired_stays_retired (h.caller n) (n := n+1) lt hm
    (by rw [h.setup n (by omega)]; exact h.retires (by omega) firstOff)
  have live : Live (Low.view (h.input m)) (h.caller m) := (h.execution.enabled m hm).1
  have ne : h.caller n ≠ h.caller m := by
    intro eq
    rw [eq,live] at dead
    cases e : h.caller m <;> simp [e,token] at dead
  have zero : (Low.view (h.output m)).mem result = 0 := by
    apply (h.terminal m hm).mpr
    intro i
    by_cases eq : i = h.caller m
    · rw [eq]; exact h.retires hm lastOff
    have peer : i = !(h.caller m) ∧ i = h.caller n := by
      revert eq ne
      generalize h.caller n = a, h.caller m = b
      cases i <;> cases a <;> cases b <;> decide
    rw [peer.1, h.peer_preserved m hm, ← peer.1, peer.2]
    exact dead
  have bound : ¬ m+1 < length := fun more => h.active m more zero
  exact ⟨zero, by omega⟩

private theorem kept {n : Nat} (hn : n < length) (on : h.keep n = true) :
    Live (Low.view (h.output n)) (h.caller n) := by
  unfold Live
  rw [h.output_memory n hn]
  have post := ((system (h.caller n)).impl.checked.refines
    (h.execution.safe_input n hn _) (h.execution.enabled n hn) (h.execution.call n hn)).1.1
  change (h.sourceOutput n).mem (slot (h.caller n)) = resume (h.caller n) (h.keep n) at post
  rw [on] at post
  exact post

/-- A zero result is never a spurious stop, including when every preceding
call yielded. The peer must already have retired on an earlier call. -/
theorem zero_requires_two {m : Nat} (hm : m < length)
    (zero : (Low.view (h.output m)).mem result = 0) :
    h.keep m = false ∧ ∃ n < m, h.keep n = false := by
  have dead := (h.terminal m hm).mp zero
  have nz (i : Bool) : token i ≠ 0 := by cases i <;> decide
  constructor
  · cases k : h.keep m with
    | false => rfl
    | true => exact False.elim (nz _ ((h.kept hm k).symm.trans (dead _)))
  · apply Classical.byContradiction
    intro none
    have both (n : Nat) (le : n ≤ m) (i : Bool) : Live (Low.view (h.input n)) i := by
      induction n generalizing i with
      | zero => exact h.initial i
      | succ n ih =>
        have on : h.keep n = true := by
          cases off : h.keep n with
          | false => exact False.elim (none ⟨n,le,off⟩)
          | true => rfl
        unfold Live
        rw [h.setup n (by omega)]
        by_cases eq : i = h.caller n
        · rw [eq]; exact h.kept (by omega) on
        have peer : i = !(h.caller n) := by
          revert eq; generalize h.caller n = a; cases i <;> cases a <;> decide
        rw [peer,h.peer_preserved n (by omega)]
        exact ih (by omega) _
    exact nz _ ((both m (Nat.le_refl _) _).symm.trans
      ((h.peer_preserved m hm).symm.trans (dead _)))

end History

/-- No oracle for per-call entries, activation, or the number of calls. -/
def drive (fuel : Nat) (start : Init system (Low.view initial)) (ready : Translation initial) :
    History (count initial keep fuel) :=
  execution initial keep _ start (fun n _ => input_entry ready keep n)
    (count_spec initial keep fuel).2.1

theorem stopped (fuel : Nat) (start : Init system (Low.view initial)) (ready : Translation initial) :
    count initial keep fuel < fuel ↔
      ∃ n m, n < m ∧ m+1 < fuel ∧ keep n = false ∧ keep m = false := by
  let h := drive initial keep fuel start ready
  constructor
  · intro lt
    obtain ⟨m,eq,zero⟩ := (count_spec initial keep fuel).2.2 lt
    obtain ⟨off,n,le,first⟩ := h.zero_requires_two (m := m) (by omega) zero
    exact ⟨n,m,le,by omega,first,off⟩
  · rintro ⟨n,m,le,bound,first,off⟩
    by_cases small : count initial keep fuel < fuel
    · exact small
    have := (h.two_retirements le (by omega) first off).2
    omega

end FormLang.Architecture.BootNativeExecution
