import FormLang.Architecture.BootNativeStop

/-! Paired dispatcher accounting. The native history records the keep bit, not
its cause. The environment labels continuing calls as timer or voluntary yield.
A timer that kills a job (like any other stop) is charged as a retirement, not
as a continuation. Bounds concern dispatcher bodies, not wrappers or cycles. -/
namespace FormLang.Architecture.BootNativeExecution
open Isa Sys Concurrent BootPair BootDispatch
open Backend.X64 Backend.X64.Dispatch

namespace History
variable {length : Nat} (h : History length)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def timers (isTimer : Nat → Bool) :=
  total (fun i => if h.keep i && isTimer i then 1 else 0)

def yields (isTimer : Nat → Bool) :=
  total (fun i => if h.keep i && !isTimer i then 1 else 0)

def Finished := ∃ m, length = m+1 ∧ (Low.view (h.output m)).mem result = 0 ∧
  ∀ i, (Low.view (h.output m)).mem (slot i) = 0

/-- Before the last call there can be at most one retirement. A second
retirement consumes the last call and clears both slots. -/
theorem accounting (isTimer : Nat → Bool) (n : Nat) (hn : n ≤ length) :
    let c := h.timers isTimer n + h.yields isTimer n
    n = c ∨ (n = c+1 ∧ ∃ i < n, h.keep i = false) ∨
      (n = c+2 ∧ n = length ∧ h.Finished) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    have step : h.timers isTimer (n+1) + h.yields isTimer (n+1) =
        h.timers isTimer n + h.yields isTimer n + (if h.keep n then 1 else 0) := by
      cases k : h.keep n <;> cases t : isTimer n <;>
        simp [timers, yields, total, k, t] <;> omega
    dsimp only
    rw [step]
    rcases ih (by omega) with none | ⟨one,i,lt,off⟩ | ⟨_,eq,_⟩
    · cases k : h.keep n with
      | true => exact .inl (by simp; omega)
      | false => exact .inr (.inl ⟨by simp; omega, n, by omega, k⟩)
    · cases k : h.keep n with
      | true => exact .inr (.inl ⟨by simp; omega, i, by omega, off⟩)
      | false =>
        obtain ⟨zero,eq⟩ := h.two_retirements lt hn off k
        exact .inr (.inr ⟨by simp; omega, eq.symm, n, eq, zero, (h.terminal n hn).mp zero⟩)
    · omega

/-- No bound on the number of retirement requests is assumed. -/
theorem call_bound (isTimer : Nat → Bool) {T Y : Nat}
    (t : h.timers isTimer length ≤ T) (y : h.yields isTimer length ≤ Y) :
    length ≤ T + Y + 2 ∧ (T + Y + 2 ≤ length → h.Finished) := by
  rcases h.accounting isTimer length (Nat.le_refl _) with a | ⟨a,_⟩ | ⟨a,_,done⟩
  · exact ⟨by omega, fun _ => by omega⟩
  · exact ⟨by omega, fun _ => by omega⟩
  · exact ⟨by omega, fun _ => done⟩

/-- The selected implementation takes the longer path iff the peer is live. -/
def busy (n : Nat) := if (h.sourceInput n).mem (slot (!(h.caller n))) = 0 then 0 else 1

def resources (r : Res) := total (fun n => (h.cost n).get r)

private theorem unit_price (n : Nat) (hn : n < length) :
    h.retired n = 8 + h.busy n ∧ (h.cost n).get .instr = 4 + h.busy n ∧
    (h.cost n).get .load = 1 ∧ (h.cost n).get .store = 2 ∧
    (h.cost n).get .branch = 1 + h.busy n ∧ (h.cost n).get .flush = 0 := by
  have priceEq : h.cost n = price selected
      (decide ((h.sourceInput n).mem (slot (!(h.caller n))) = 0)) :=
    ((system (h.caller n)).impl.checked.refines (h.execution.safe_input n hn _)
      (h.execution.enabled n hn) (h.execution.call n hn)).1.2.2.2.2
  rw [h.cost_mapping n hn, priceEq, busy]
  split <;> rename_i e <;> simp only [e, decide_true, decide_false] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Exact totals for any prefix, using actual XSteps retirement counts and
source evaluator resource counters. -/
theorem exact_cost (n : Nat) (hn : n ≤ length) :
    let b := total h.busy n
    b ≤ n ∧ total h.retired n = 8*n + b ∧ h.resources .instr n = 4*n + b ∧
    h.resources .load n = n ∧ h.resources .store n = 2*n ∧
    h.resources .branch n = n + b ∧ h.resources .flush n = 0 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    specialize ih (by omega)
    have bound : h.busy n ≤ 1 := by unfold busy; split <;> decide
    have unit := h.unit_price n hn
    simp only [resources, total] at ih ⊢
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- On the final retirement the peer must already be empty, saving one
native instruction, one source instruction and one branch. -/
theorem final_discount (done : h.Finished) : total h.busy length < length := by
  obtain ⟨n,eq,_,dead⟩ := done
  have hn : n < length := by omega
  have empty := (h.peer_preserved n hn).symm.trans (dead _)
  have last : h.busy n = 0 := ite_eq_left empty
  have le := (h.exact_cost n (by omega)).1
  subst length
  rw [total, last]
  omega

end History

/-- Sufficient fuel and budgets on continuing calls only. There is no
assumption that either job eventually retires, nor about the stream after
termination. The call that returns zero is included in all charges. -/
theorem paired_lifecycle (initial : XSt) (keep isTimer : Nat → Bool)
    (fuel T Y : Nat) (enough : T + Y + 2 ≤ fuel)
    (start : Init system (Low.view initial)) (ready : Translation initial)
    (t : (drive initial keep fuel start ready).timers isTimer (count initial keep fuel) ≤ T)
    (y : (drive initial keep fuel start ready).yields isTimer (count initial keep fuel) ≤ Y) :
    let n := count initial keep fuel
    let h := drive initial keep fuel start ready
    let cap := T + Y + 2
    h.Finished ∧ n ≤ cap ∧ History.total h.retired n ≤ 9*cap - 1 ∧
    h.resources .instr n ≤ 5*cap - 1 ∧ h.resources .load n ≤ cap ∧
    h.resources .store n ≤ 2*cap ∧ h.resources .branch n ≤ 2*cap - 1 ∧
    h.resources .flush n = 0 := by
  let h := drive initial keep fuel start ready
  obtain ⟨bound,full⟩ := h.call_bound isTimer t y
  have done : h.Finished := by
    by_cases short : count initial keep fuel < fuel
    · obtain ⟨m,eq,zero⟩ := (count_spec initial keep fuel).2.2 short
      exact ⟨m,eq,zero,(h.terminal m (by omega)).mp zero⟩
    exact full (by omega)
  have discount := h.final_discount done
  obtain ⟨_,native,instr,load,store,branch,flush⟩ := h.exact_cost _ (Nat.le_refl _)
  unfold h at discount native instr load store branch
  refine ⟨done,bound,?_,?_,?_,?_,?_,flush⟩
  all_goals omega

end FormLang.Architecture.BootNativeExecution
