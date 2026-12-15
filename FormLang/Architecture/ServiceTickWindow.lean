import FormLang.Hardware.ServiceIrq
import FormLang.Architecture.BootIRQBudget

/-! Vector 32 delivery windows measured in observations, not cycles. The
controller model alone does not guarantee dispatch of a delivered interrupt. -/
namespace FormLang.Architecture.ServiceTickWindow
open BootNativeExecution Hardware.ServiceIrq

variable {len window P D : Nat} {h : History len} {tr : BootIRQBudget.Trace h}
  {t : Hardware.ServiceIrq.Trace}

/-- Calls attributed to observation `n` occupy a disjoint half-open interval.
Extra calls (including yields) are allowed. -/
structure Accounting (t : Hardware.ServiceIrq.Trace) (tr : BootIRQBudget.Trace h)
    (window : Nat) where
  served : Nat → Nat
  bounded : ∀ n, n ≤ window → served n ≤ len
  ordered : ∀ n, n < window → served n ≤ served (n+1)
  charge : ∀ n, n < window → t.event n = some 32 →
    ∃ k, served n ≤ k ∧ k < served (n+1) ∧ tr.timer k = true

private def charges (tr : BootIRQBudget.Trace h) (n : Nat) :=
  tr.ticks false n + tr.ticks true n

private theorem next (tr : BootIRQBudget.Trace h) (n : Nat) :
    charges tr (n+1) = charges tr n + if tr.timer n then 1 else 0 := by
  unfold charges BootIRQBudget.Trace.ticks
  rw [History.total, History.total]
  cases h.caller n <;> cases tr.timer n <;> simp <;> omega

private theorem mono (tr : BootIRQBudget.Trace h) {a b : Nat} (le : a ≤ b) :
    charges tr a ≤ charges tr b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [next]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem Accounting.ticks_le (a : Accounting t tr window) :
    ticks t 32 window ≤ tr.ticks false len + tr.ticks true len := by
  have countAt (n : Nat) (hn : n ≤ window) : ticks t 32 n ≤ charges tr (a.served n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have prev := ih (by omega)
      rw [ticks]
      split
      · rename_i hit
        obtain ⟨k,lo,hi,timer⟩ := a.charge n hn hit
        have before := mono tr lo
        have after := mono tr (Nat.succ_le_of_lt hi)
        rw [next, ite_eq_left timer] at after
        omega
      · exact Nat.le_trans prev (mono tr (a.ordered n hn))
  exact Nat.le_trans (countAt window (Nat.le_refl _)) (mono tr (a.bounded window (Nat.le_refl _)))

private theorem finish {n m : Nat} (lt : n < m) (hm : m < len)
    (first : h.keep n = false) (last : h.keep m = false) : h.Finished := by
  obtain ⟨zero,eq⟩ := h.two_retirements lt hm first last
  exact ⟨m,eq,zero,(h.terminal m hm).mp zero⟩

/-- A window covering both initial budgets exhausts both ledgers. The two
retirement witnesses cannot coincide because their callers differ. -/
theorem Accounting.retirement (a : Accounting t tr window)
    (enough : tr.remaining 0 false + tr.remaining 0 true ≤ ticks t 32 window) :
    h.Finished := by
  have paid := Nat.le_trans enough a.ticks_le
  obtain ⟨left,deadL⟩ := tr.conservation false len (Nat.le_refl _)
  obtain ⟨right,deadR⟩ := tr.conservation true len (Nat.le_refl _)
  obtain ⟨n,hn,cn,offN⟩ := deadL (by omega)
  obtain ⟨m,hm,cm,offM⟩ := deadR (by omega)
  rcases Nat.lt_trichotomy n m with lt | rfl | gt
  · exact finish lt hm offN offM
  · exact Bool.noConfusion (cn.symm.trans cm)
  · exact finish gt hn offM offN

/-- For the paired three-unit budgets (or any split totaling at most six),
an unfinished history must service deliveries throughout the observation
window. No correspondence after early termination is required. -/
theorem six_tick_retirement (inputs : Inputs t 32 P) (fair : Fair t 32 D)
    (budget : tr.remaining 0 false + tr.remaining 0 true ≤ 6)
    (service : ¬ h.Finished → Nonempty (Accounting t tr (6*(P+D)))) : h.Finished := by
  apply Classical.byContradiction
  intro unfinished
  obtain ⟨a⟩ := service unfinished
  exact unfinished (a.retirement (Nat.le_trans budget (count_bound inputs fair 6)))

end FormLang.Architecture.ServiceTickWindow
