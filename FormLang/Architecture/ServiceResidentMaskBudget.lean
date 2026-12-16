import FormLang.Architecture.ServiceResidentMaskPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {s : S} {x : XSt} {f : Supply}

/-- Successful projected steps, including the first delay on either byte. -/
theorem charge {lo hi : Nat} (l : 0 < lo) (h : 0 < hi) (cap : hi ≤ 1000000) :
    36 ≤ acceptedCost lo hi ∧ (acceptedCost lo hi = 36 ↔ lo = 1 ∧ hi = 1) ∧
    acceptedCost lo hi ≤ 8*(lo+hi)+27 ∧ acceptedCost lo hi ≤ 8*lo+8000027 := by
  unfold acceptedCost lowCost pollCost
  split <;> split <;> omega

/-- First timer delivery under explicit trace premises, in observation slots, not cycles. -/
theorem supplied {t : Hardware.ServiceIrq.Trace} {P D : Nat}
    (inputs : Hardware.ServiceIrq.Inputs t 32 P) (fair : Hardware.ServiceIrq.Fair t 32 D)
    (only : ServiceResidentIdle.TimerOnly t) :
    ∃ n, n < P+D ∧ (∀ j, j < n → t.event j = none) ∧ t.event n = some 32 ∧
      (t.pre n).enabled ∧ (t.pre n).pending 32 ∧ (t.post n).pending 32 = false := by
  obtain ⟨n, lt, zero, hit⟩ := Hardware.ServiceIrq.bound inputs fair 0
  have step := inputs.step n
  rw [hit] at step
  refine ⟨n, by simpa using lt, ?_, hit, Hardware.DeviceBoundary.delivered_only_if step⟩
  intro j hj
  cases ev : t.event j with
  | none => rfl
  | some v =>
    have eq := only j v ev
    subst v
    have early := Hardware.ServiceIrq.ticks_mono (t := t) (v := 32) (Nat.succ_le_of_lt hj)
    rw [Hardware.ServiceIrq.ticks, ite_eq_left ev, zero] at early
    omega

#print axioms charge
#print axioms supplied

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
