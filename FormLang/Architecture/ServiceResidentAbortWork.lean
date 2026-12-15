import FormLang.Architecture.ServiceResidentAbortCause
import FormLang.Architecture.ServiceResidentTraffic

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic
open ServicePilotWirePoll (Status)

/-- Charge every completed poll, including the failing one, to exactly one
counter. `window` takes the fixed contribution first and the idle one second. -/
inductive Split (s : Status) : Nat → List Op → Nat → Bool → List Op → Nat → Nat → Prop where
  | done (i : Nat) : Split s i [] i true [] 0 0
  | move {i j k op ops pass xs idle fixed} (good : Poll s i op j true)
      (tail : Split s j ops k pass xs idle fixed) :
      Split s i (op::ops) k pass (op::xs)
        (window 0 (j-i) op + idle) (window (j-i) 0 op + fixed)
  | stop {i j op ops} (bad : Poll s i op j false) :
      Split s i (op::ops) j false [] (window 0 (j-i) op) (window (j-i) 0 op)

private theorem charge {s i op j pass} (p : Poll s i op j pass) :
    i < j ∧ j = i + window 0 (j-i) op + window (j-i) 0 op ∧
    window (j-i) 0 op ≤ window 1000000 0 op := by
  cases h : op.waits with
  | false =>
    have := bounds h p
    simp [window, h] <;> omega
  | true =>
    rw [Poll, ite_eq_left h] at p
    obtain ⟨n, rfl, _⟩ := p
    simp [window, h] <;> omega

theorem cost {s : Status} {i ops j pass xs} (a : Walk s i ops j pass xs) :
    ∃ idleReads fixedReads, Split s i ops j pass xs idleReads fixedReads ∧
      j = i+idleReads+fixedReads ∧ fixedReads ≤ (ops.length-idles ops)*1000000 ∧
      i + xs.length + (if pass then 0 else 1) ≤ j := by
  rw [← show budget 1000000 0 ops = (ops.length-idles ops)*1000000 by simp [budget_eq]]
  induction a with
  | done i => exact ⟨_, _, .done i, rfl, Nat.zero_le _, by simp⟩
  | stop p =>
    obtain ⟨lt, eq, le⟩ := charge p
    exact ⟨_, _, .stop p, eq, Nat.le_trans le (Nat.le_add_right _ _), lt⟩
  | move p _ ih =>
    obtain ⟨idle, fixed, tail, eq, le, low⟩ := ih
    obtain ⟨lt, step, cap⟩ := charge p
    exact ⟨_, _, .move p tail, by omega, Nat.add_le_add cap le, by rw [List.length_cons]; omega⟩

theorem session_cost {input output h bs es u s j pass xs}
    (wire : Sys.KResident.Session input output h bs es u)
    (a : Walk s 0 (schedule h bs) j pass xs) :
    ∃ idleReads fixedReads, Split s 0 (schedule h bs) j pass xs idleReads fixedReads ∧
      j = idleReads+fixedReads ∧ fixedReads ≤ (299 + 5165*bs.length)*1000000 := by
  obtain ⟨idle, fixed, split, eq, le, _⟩ := cost a
  have bytes := (session_exact wire).limit
  have order := ordered wire
  rw [order.data, order.idle] at le
  exact ⟨idle, fixed, split, by simpa using eq, Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))⟩

#print axioms cost
#print axioms session_cost

end FormLang.Architecture.ServiceResident.Abort
