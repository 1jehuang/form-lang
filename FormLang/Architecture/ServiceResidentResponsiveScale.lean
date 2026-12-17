import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)

theorem uniform {m : Nat} (cap : Nat) (n : m < 2^64) : sessionLimit cap m ≤ limit cap := by
  have h : m ≤ 2^64-1 := Nat.le_sub_one_of_lt n
  unfold limit sessionLimit
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ h))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))) (Nat.le_refl _)

theorem earlier (cap : Nat) : initialLimit cap ≤ limit cap := by
  apply Nat.le_trans _ (uniform (m := 0) cap (by decide))
  simp only [initialLimit, sessionLimit, Nat.mul_zero, Nat.one_mul, Nat.zero_add]
  omega

theorem scales (cap m : Nat) : sessionLimit (cap+1) m = sessionLimit cap m + 8*(m+1) := by
  have step : pickLimit (cap+1) = pickLimit cap + 8 := by unfold pickLimit; omega
  unfold sessionLimit
  rw [step, Nat.mul_add, Nat.mul_comm (m+1) 8]
  omega

#print axioms uniform
#print axioms earlier
#print axioms scales

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
