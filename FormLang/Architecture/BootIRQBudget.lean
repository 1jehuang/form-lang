import FormLang.Architecture.BootInterrupt
import FormLang.Architecture.BootDispatchCost

/-! SERVICE timer accounting at normalized interrupt boundaries. The native
body history transports ownership slots, not the IRQ stack or private budget.
The external obligation is to supply incoming frames and preserve the charged
budget until that job next runs. No positivity after initialization, fairness,
or eventual retirement is assumed. Fuel counts dispatches, not cycles. -/
namespace FormLang.Architecture.BootIRQBudget
open Backend.X64 Backend.X64.Dispatch BootPair BootNativeExecution

variable {length : Nat} {h : History length}

/-- A ghost ledger records even a retiring job's last charge. Only a scheduled
job must expose its ledger word in memory. In particular a hook may overwrite
an already retired job's budget. -/
structure Trace (h : History length) where
  irq : Nat → XSt
  remaining : Nat → Bool → Nat
  initial : ∀ i, 0 < remaining 0 i ∧ remaining 0 i < W64
  incoming : ∀ n, n < length → BootInterrupt.Incoming (irq n) (h.caller n)
  word : ∀ n, n < length → (irq n).m.mem (token (h.caller n)+40) = remaining n (h.caller n)
  decision : ∀ n, n < length → h.keep n = BootInterrupt.decision (irq n) (h.caller n)
  step : ∀ n, n < length → ∀ i, remaining (n+1) i =
    if h.caller n = i ∧ (irq n).m.mem ((irq n).r RSP) = 32 then
      BootInterrupt.dec (remaining n i) else remaining n i

namespace Trace
variable (t : Trace h)

def timer (n : Nat) := decide ((t.irq n).m.mem ((t.irq n).r RSP) = 32)

/-- Count *all* delivered timer vectors, including the final timer. -/
def ticks (i : Bool) := History.total (fun n => if h.caller n = i ∧ t.timer n then 1 else 0)

/-- The ledger update for the active word agrees with the actual charge on
the timer path, before any end-service hook can reclaim private storage. -/
theorem charge_word {n : Nat} (hn : n < length) (tick : t.timer n = true) :
    let y := BootInterrupt.save (t.irq n)
    let a := y.set 3 (y.m.mem BootInterrupt.current)
    BootInterrupt.route a = .timer ∧
    (BootInterrupt.charge a).m.mem (token (h.caller n)+40) = t.remaining (n+1) (h.caller n) := by
  have saved := BootInterrupt.save_correct (t.incoming n hn)
  generalize BootInterrupt.save (t.irq n) = y at saved ⊢
  intro _ a
  have reg : a.r 3 = token (h.caller n) := saved.active
  have sp : a.r RSP = BootInterrupt.frame (h.caller n) := saved.sp
  have vec := of_decide_eq_true tick
  have raw : a.m.mem (a.r RSP+120) = 32 := by
    rw [sp]; exact (saved.fields 0).trans vec
  have word : a.m.mem (token (h.caller n)+40) = t.remaining n (h.caller n) :=
    saved.budget.trans (t.word n hn)
  refine ⟨ite_eq_left raw,?_⟩
  rw [BootInterrupt.charge,ite_eq_left raw,reg,word,t.step n hn,ite_eq_left ⟨rfl,vec⟩]
  exact ite_eq_left rfl

/-- There is no later dispatch of a job whose keep bit went low. -/
theorem no_retry {k n : Nat} (lt : k < n) (hn : n < length) (off : h.keep k = false) :
    h.caller k ≠ h.caller n := by
  have dead := h.retired_stays_retired (h.caller k) (n := k+1) lt hn
    (by rw [h.setup k (by omega)]; exact h.retires (by omega) off)
  have live : Live (Low.view (h.input n)) (h.caller n) := (h.execution.enabled n hn).1
  intro eq
  rw [eq,live] at dead
  cases e : h.caller n <;> simp [e,token] at dead

private theorem transition {n : Nat} (hn : n < length) (tick : t.timer n = true)
    (pos : 0 < t.remaining n (h.caller n)) (small : t.remaining n (h.caller n) < W64) :
    BootInterrupt.dec (t.remaining n (h.caller n)) = t.remaining n (h.caller n) - 1 ∧
    (t.remaining n (h.caller n) = 1 → h.keep n = false) := by
  have vec := of_decide_eq_true tick
  refine ⟨(BootInterrupt.timer pos small true).1,fun last => ?_⟩
  rw [t.decision n hn,BootInterrupt.decision,vec,t.word n hn,(BootInterrupt.timer pos small _).2,last]
  rfl

/-- Exact conservation for every prefix. Modular DEC can never wrap: the
interrupt that consumes the last unit also removes the caller permanently. -/
theorem conservation (i : Bool) (n : Nat) (hn : n ≤ length) :
    t.ticks i n + t.remaining n i = t.remaining 0 i ∧
    (t.remaining n i = 0 → ∃ k < n, h.caller k = i ∧ h.keep k = false) := by
  induction n with
  | zero => exact ⟨Nat.zero_add _,fun zero => False.elim (Nat.ne_of_gt (t.initial i).1 zero)⟩
  | succ n ih =>
    obtain ⟨eq,dead⟩ := ih (by omega)
    have step := t.step n hn i
    simp only [ticks,History.total,timer,decide_eq_true_eq] at eq ⊢
    rw [step]
    by_cases charged : h.caller n = i ∧ (t.irq n).m.mem ((t.irq n).r RSP) = 32
    · obtain ⟨rfl,vec⟩ := charged
      have pos : 0 < t.remaining n (h.caller n) := by
        apply Nat.pos_of_ne_zero; intro zero
        obtain ⟨k,lt,same,off⟩ := dead zero
        exact no_retry lt hn off same
      have small := (t.initial (h.caller n)).2
      obtain ⟨dec,off⟩ := t.transition hn (decide_eq_true vec) pos (by omega)
      simp only [vec, and_self, ↓reduceIte,dec]
      exact ⟨by omega, fun zero => ⟨n,Nat.lt_succ_self n,rfl,off (by omega)⟩⟩
    · simp only [ite_eq_right charged,Nat.add_zero]
      refine ⟨eq,fun zero => ?_⟩
      obtain ⟨k,lt,rest⟩ := dead zero
      exact ⟨k,by omega,rest⟩

/-- A scheduled job always starts with a nonzero word, even after arbitrary
interleavings of synchronous traps and timers. -/
theorem positive {n : Nat} (hn : n < length) : 0 < t.remaining n (h.caller n) := by
  apply Nat.pos_of_ne_zero
  intro zero
  obtain ⟨k,lt,same,off⟩ := (t.conservation (h.caller n) n (by omega)).2 zero
  exact no_retry lt hn off same

/-- The normalized interrupt reaches the matching SERVICE call. At one unit
a timer necessarily issues a retirement request, even for valid continuations. -/
theorem last_timer {n : Nat} (hn : n < length) (tick : t.timer n = true)
    (last : t.remaining n (h.caller n) = 1) (trace service : BootInterrupt.Hook) :
    (∃ u, BootInterrupt.handler trace service (t.irq n) = some u ∧
      BootCallSite.Ready u (h.caller n) false) ∧
    (Low.view (h.output n)).mem (slot (h.caller n)) = 0 ∧
    ∀ m, n < m → m < length → h.caller n ≠ h.caller m := by
  have bound := (t.initial (h.caller n)).2
  have eq := (t.conservation (h.caller n) n (by omega)).1
  have off := (t.transition hn tick (t.positive hn) (by omega)).2 last
  obtain ⟨u,call,args,_⟩ := BootInterrupt.to_call (t.incoming n hn) trace service
  rw [← t.decision n hn,off] at args
  exact ⟨⟨u,call,args⟩,h.retires hn off,fun _ lt hm => no_retry lt hm off⟩

private def kept (i : Bool) :=
  History.total (fun n => if h.caller n = i ∧ (h.keep n && t.timer n) then 1 else 0)

private theorem kept_bound (i : Bool) (n : Nat) (hn : n ≤ length) :
    t.kept i n ≤ t.ticks i n ∧ t.kept i n < t.remaining 0 i := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,(t.initial i).1⟩
  | succ n ih =>
    obtain ⟨le,lt⟩ := ih (by omega)
    rw [kept,History.total,ticks,History.total]
    change t.kept i n + _ ≤ t.ticks i n + _ ∧ t.kept i n + _ < _
    split
    · rename_i charged
      obtain ⟨rfl,ok⟩ := charged
      obtain ⟨on,tick⟩ := Bool.and_eq_true_iff.mp ok
      have eq := (t.conservation (h.caller n) n (by omega)).1
      have pos := t.positive hn
      have small := (t.initial (h.caller n)).2
      have off := (t.transition hn tick pos (by omega)).2
      rw [on] at off
      have ne : t.remaining n (h.caller n) ≠ 1 := fun one => Bool.noConfusion (off one)
      simp only [tick,and_self,↓reduceIte]
      omega
    · exact ⟨by omega,by omega⟩

/-- The scheduler counts continuing timers only. The last unit of each job
cannot contribute to that counter. -/
theorem timer_bound (n : Nat) (hn : n ≤ length) :
    h.timers t.timer n ≤ t.remaining 0 false - 1 + (t.remaining 0 true - 1) := by
  have split_count (k : Nat) : h.timers t.timer k = t.kept false k + t.kept true k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [History.timers,kept,History.total] at ih ⊢
      cases h.caller k <;> simp at ih ⊢ <;> omega
  rw [split_count]
  have a := (t.kept_bound false n hn).2
  have b := (t.kept_bound true n hn).2
  omega

def validFrame (n : Nat) :=
  let x := t.irq n
  BootInterrupt.valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16))

/-- With a valid continuation, a timer retires the job exactly on
the delivery that exhausts its initial budget. -/
theorem timer_retirement {n : Nat} (hn : n < length) (tick : t.timer n = true)
    (valid : t.validFrame n = true) :
    h.keep n = false ↔ t.ticks (h.caller n) (n+1) = t.remaining 0 (h.caller n) := by
  have eq := (t.conservation (h.caller n) n (by omega)).1
  have pos := t.positive hn
  have small := (t.initial (h.caller n)).2
  have vec := of_decide_eq_true tick
  rw [t.decision n hn,BootInterrupt.decision,vec,t.word n hn,
    (BootInterrupt.timer pos (by omega) _).2]
  unfold validFrame at valid
  simp only [ticks,History.total,tick,and_self,↓reduceIte,valid,Bool.and_true,
    decide_eq_false_iff_not] at eq ⊢
  omega

/-- If every retirement was caused by a valid timer, a completed run has
consumed exactly both initial budgets. Yields may intervene arbitrarily. -/
theorem exact_timers (done : h.Finished)
    (normal : ∀ n, n < length → h.keep n = false → t.timer n = true ∧ t.validFrame n = true)
    (i : Bool) : t.ticks i length = t.remaining 0 i := by
  obtain ⟨m,eq,zero,_⟩ := done
  have hm : m < length := by omega
  obtain ⟨off,k,lt,first⟩ := h.zero_requires_two hm zero
  have ne := no_retry lt hm first
  have pair : i = h.caller k ∨ i = h.caller m := by
    revert ne
    generalize h.caller k = a, h.caller m = b
    cases i <;> cases a <;> cases b <;> decide
  have exhausted (n : Nat) (hn : n < length) (stop : h.keep n = false) :
      t.ticks (h.caller n) length = t.remaining 0 (h.caller n) := by
    obtain ⟨tick,valid⟩ := normal n hn stop
    have last := (t.timer_retirement hn tick valid).mp stop
    have same (p : Nat) (hp : n < p) (endp : p ≤ length) :
        t.ticks (h.caller n) p = t.remaining 0 (h.caller n) := by
      induction p with
      | zero => omega
      | succ p ih =>
        by_cases e : n = p
        · subst p; exact last
        have later := Ne.symm (no_retry (show n < p by omega) endp stop)
        rw [ticks,History.total,ite_eq_right (fun h => later h.1),Nat.add_zero]
        exact ih (by omega) (by omega)
    exact same length hn (Nat.le_refl _)
  rcases pair with rfl | rfl
  · exact exhausted k (by omega) first
  · exact exhausted m hm off

end Trace

/-- Supplying enough driver fuel and bounding only continuing voluntary
yields suffices. A malformed trap or early exit may shorten this bound.
There is no assumption that a timer arrives by a wall-clock deadline. -/
theorem retirement (initial : XSt) (keep : Nat → Bool) (fuel Y : Nat)
    (start : Concurrent.Init system (Low.view initial)) (ready : Translation initial)
    (t : Trace (drive initial keep fuel start ready))
    (enough : t.remaining 0 false + t.remaining 0 true + Y ≤ fuel)
    (y : (drive initial keep fuel start ready).yields t.timer (count initial keep fuel) ≤ Y) :
    let cap := t.remaining 0 false + t.remaining 0 true + Y
    let run := drive initial keep fuel start ready
    run.Finished ∧ count initial keep fuel ≤ cap ∧
      History.total run.retired (count initial keep fuel) ≤ 9*cap - 1 := by
  have a := (t.initial false).1
  have b := (t.initial true).1
  have bound := t.timer_bound _ (Nat.le_refl _)
  obtain ⟨done,calls,cost,_⟩ := paired_lifecycle initial keep t.timer fuel _ Y
    (by omega) start ready bound y
  exact ⟨done,by omega,by omega⟩

end FormLang.Architecture.BootIRQBudget
