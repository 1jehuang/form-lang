import FormLang.Hardware.DeviceBoundary

/-! Conditional deadlines in interrupt observations, not cycles or wall time.
Each slot samples the device before and after one delivery decision. Between
slots the environment may raise interrupts and change other state. We count
deliveries of one vector, not physical edges (a pending bit can coalesce
edges). No particular timer or controller is assumed to meet these premises. -/
namespace FormLang.Hardware.ServiceIrq
open DeviceBoundary

structure Trace where
  pre : Nat → Irq
  post : Nat → Irq
  event : Nat → Option (Fin 256)

/-- Every `P` consecutive observations include a pending timer. While pending
it is enabled, and a latch still set after a decision survives to the next
sample. Only `Delivery` governs the decision itself. -/
structure Inputs (t : Trace) (v : Fin 256) (P : Nat) : Prop where
  step : ∀ n, Delivery (t.pre n) (t.event n) (t.post n)
  pending : ∀ start, ∃ n, start ≤ n ∧ n < start + P ∧ (t.pre n).pending v = true
  enabled : ∀ n, (t.pre n).pending v = true → (t.pre n).enabled = true
  retains : ∀ n, (t.post n).pending v = true → (t.pre (n+1)).pending v = true

/-- No `D+1` consecutive bypasses of an eligible vector. Both waiting and
delivering a competing vector count as a bypass. -/
def Fair (t : Trace) (v : Fin 256) (D : Nat) : Prop :=
  ∀ start, ¬ ∀ j, j ≤ D → (t.pre (start+j)).pending v = true ∧
    (t.pre (start+j)).enabled = true ∧ t.event (start+j) ≠ some v

/-- Number of timer deliveries strictly before observation `n`. -/
def ticks (t : Trace) (v : Fin 256) : Nat → Nat
  | 0 => 0
  | n+1 => ticks t v n + if t.event n = some v then 1 else 0

variable {t : Trace} {v : Fin 256} {P D : Nat}

private theorem pending_of_bypass {s u : Irq} {e : Option (Fin 256)}
    (step : Delivery s e u) (pending : s.pending v = true) (other : e ≠ some v) :
    u.pending v = true := by
  cases step with
  | wait => exact pending
  | take w _ _ =>
    have ne : v ≠ w := fun eq => other (congrArg some eq.symm)
    simp [ne, pending]

theorem ticks_mono {a b : Nat} (le : a ≤ b) : ticks t v a ≤ ticks t v b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- An arbitrary window of `P+D` slots contains a delivery. Without one,
`Delivery` and retention force uninterrupted eligibility from the first
pending sample through the next `D` decisions, contradicting fairness. -/
theorem progress (h : Inputs t v P) (fair : Fair t v D) (start : Nat) :
    ticks t v start < ticks t v (start + (P+D)) := by
  apply Nat.lt_of_not_ge
  intro stuck
  have bypass (n : Nat) (lo : start ≤ n) (hi : n < start + (P+D)) : t.event n ≠ some v := by
    intro hit
    have before := ticks_mono (t := t) (v := v) lo
    have after := ticks_mono (t := t) (v := v) (Nat.succ_le_of_lt hi)
    rw [ticks, ite_eq_left hit] at after
    omega
  obtain ⟨s, lo, hi, pending⟩ := h.pending start
  apply fair s
  intro j hj
  have live : (t.pre (s+j)).pending v = true := by
    induction j with
    | zero => exact pending
    | succ j ih =>
      exact h.retains (s+j) (pending_of_bypass (h.step _) (ih (by omega))
        (bypass (s+j) (by omega) (by omega)))
  exact ⟨live, h.enabled _ live, bypass _ (by omega) (by omega)⟩

theorem count_bound (h : Inputs t v P) (fair : Fair t v D) (k : Nat) :
    k ≤ ticks t v (k*(P+D)) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt ih (progress h fair _)

private theorem tick_index {k m : Nat} (gt : k < ticks t v m) :
    ∃ n, n < m ∧ ticks t v n = k ∧ t.event n = some v := by
  induction m with
  | zero => simp [ticks] at gt
  | succ m ih =>
    by_cases prev : k < ticks t v m
    · obtain ⟨n, lt, hit⟩ := ih prev
      exact ⟨n, Nat.lt_succ_of_lt lt, hit⟩
    rw [ticks] at gt
    split at gt
    · next hit => exact ⟨m, Nat.lt_succ_self _, by omega, hit⟩
    · omega

/-- The zero-based `k`-th timer decision occurs within the first
`(k+1)*(P+D)` observations, with exactly `k` earlier timer deliveries. -/
theorem bound (h : Inputs t v P) (fair : Fair t v D) (k : Nat) :
    ∃ n, n < (k+1)*(P+D) ∧ ticks t v n = k ∧ t.event n = some v :=
  tick_index (count_bound h fair (k+1))

private def ready (v : Fin 256) : Irq := ⟨true, fun i => decide (i = v)⟩

private theorem repeat_step (pos : 0 < P) {e u} (step : Delivery (ready v) e u) :
    Inputs ⟨fun _ => ready v, fun _ => u, fun _ => e⟩ v P where
  step _ := step
  pending n := ⟨n, Nat.le_refl _, by omega, by simp [ready]⟩
  enabled _ _ := rfl
  retains _ _ := by simp [ready]

/-- Even a continuously eligible timer can wait forever under `Delivery`. -/
theorem starvation (v : Fin 256) (pos : 0 < P) :
    ∃ t, Inputs t v P ∧ (∀ D, ¬ Fair t v D) ∧ ∀ n, ticks t v n = 0 := by
  refine ⟨_, repeat_step pos (.wait (ready v)), ?_, ?_⟩
  · intro D fair
    exact fair 0 (fun _ _ => ⟨by simp [ready], rfl, nofun⟩)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ticks, ih]

/-- Reasserting the timer between slots permits immediate delivery every time. -/
theorem fair_witness (v : Fin 256) (pos : 0 < P) :
    ∃ t, Inputs t v P ∧ ∀ D, Fair t v D := by
  refine ⟨_, repeat_step pos (.take (ready v) v rfl (by simp [ready])), ?_⟩
  intro D start missed
  exact (missed 0 (Nat.zero_le D)).2.2 rfl

end FormLang.Hardware.ServiceIrq
