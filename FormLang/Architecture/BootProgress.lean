import FormLang.Architecture.BootPair

/-! Finite boot histories, including the final retirement. Dispatch must follow
its actual returned token. Between calls ABI setup may change registers but
must preserve both live slots. These are explicit assembly/loader obligations,
not consequences of a call-level proof or an assumption of infinite fairness. -/
namespace FormLang.Architecture.BootProgress
open Isa Concurrent BootPair

structure Execution (length : Nat) where
  input : Nat → MSt
  output : Nat → MSt
  event : Nat → Bool × Bool
  cost : Nat → Cost Res
  initial : Init system (input 0)
  enabled : ∀ n, n < length → Enabled system (input n) (event n)
  call : ∀ n, n < length → Step system (input n) (event n) (output n) (cost n)
  setup : ∀ n, n+1 < length → ∀ i,
    (input (n+1)).mem (slot i) = (output n).mem (slot i)
  dispatch : ∀ n, n+1 < length →
    (output n).mem result = token (event (n+1)).1

namespace Execution
variable {length : Nat} (run : Execution length)

theorem safe_input (n : Nat) (hn : n < length) : Safe system (run.input n) := by
  induction n with
  | zero => exact (Concurrent.composed system).initial _ run.initial
  | succ n ih =>
    have post := (linked.checked.refines (ih (by omega)) (run.enabled n (by omega))
      (run.call n (by omega))).2
    intro i
    change Live (run.input (n+1)) i ∨ (run.input (n+1)).mem (slot i) = 0
    unfold Live
    rw [run.setup n hn i]
    exact post i

theorem safe_output (n : Nat) (hn : n < length) : Safe system (run.output n) :=
  (linked.checked.refines (run.safe_input n hn) (run.enabled n hn) (run.call n hn)).2

theorem peer_selected (n : Nat) (hn : n+1 < length) (i : Bool)
    (live : Live (run.input n) i) (foreign : (run.event n).1 ≠ i) :
    (run.event (n+1)).1 = i := by
  have peer : Bool.not (run.event n).1 = i := by
    cases h : (run.event n).1 <;> cases i <;> simp_all
  have post := ((system (run.event n).1).impl.checked.refines
    (run.safe_input n (by omega) (run.event n).1) (run.enabled n (by omega))
    (run.call n (by omega))).1
  have chosen := post.2.2.1
  change (run.output n).mem result = BootDispatch.pick
    (resume (run.event n).1 (run.event n).2) ((run.input n).mem (slot (Bool.not (run.event n).1))) at chosen
  rw [peer, live] at chosen
  have nz : token i ≠ 0 := by cases i <;> decide
  have result_eq : (run.output n).mem result = token i := by
    simpa [BootDispatch.pick, nz] using chosen
  have eq := (run.dispatch n hn).symm.trans result_eq
  cases h : (run.event (n+1)).1 <;> cases i <;> simpa [h, token] using eq

/-- A live job is called now or at the next dispatch, provided the history
contains that dispatch. No weak/strong fairness premise is used. -/
theorem bounded_wait (n : Nat) (hn : n+1 < length) (i : Bool)
    (live : Live (run.input n) i) :
    (run.event n).1 = i ∨ (run.event (n+1)).1 = i := by
  by_cases h : (run.event n).1 = i
  · exact .inl h
  · exact .inr (run.peer_selected n hn i live h)

/-- Any single choice leaves a live tenant waiting when both are live,
independently of the scheduler's policy. -/
theorem single_choice_misses {s : MSt} (both : ∀ i, Live s i) (chosen : Bool) :
    ∃ i, Live s i ∧ chosen ≠ i := by
  exact ⟨!chosen, both _, by cases chosen <;> decide⟩

/-- With both tenants live and a next dispatch in the history, every tenant
is selected within one dispatch and some live tenant waits exactly one. -/
theorem tight_wait (n : Nat) (hn : n+1 < length) (both : ∀ i, Live (run.input n) i) :
    (∀ i, (run.event n).1 = i ∨ (run.event (n+1)).1 = i) ∧
    (∃ i, Live (run.input n) i ∧ (run.event n).1 ≠ i ∧ (run.event (n+1)).1 = i) := by
  have bound := fun i => run.bounded_wait n hn i (both i)
  obtain ⟨i, live, missed⟩ := single_choice_misses both (run.event n).1
  exact ⟨bound, i, live, missed, (bound i).resolve_left missed⟩

/-- Stopping with a zero result is valid exactly when both jobs have retired.
A live halted job cannot be silently omitted from the proof obligation. -/
theorem terminal (n : Nat) (hn : n < length) :
    (run.output n).mem result = 0 ↔ ∀ i, (run.output n).mem (slot i) = 0 :=
  (BootPair.decision (run.safe_input n hn) (run.enabled n hn) (run.call n hn)).1

end Execution
end FormLang.Architecture.BootProgress
