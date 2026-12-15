import FormLang.Architecture.ServicePlatformSerialBudget
import FormLang.Architecture.ServicePlatformTerminalRun

namespace FormLang.Architecture.ServicePlatformSerialCharge
open ServicePlatformConsole (bounds)

variable {lsr : Nat → Nat} {j n l i : Nat}

/-- Modeled instruction subtotal through debug OUT, not elapsed time. -/
theorem price (c : ServicePlatformSerialBudget.Costs lsr j n l i) (k : Nat) :
    ServicePlatformFinal.total k n l + i = k + 24460 + 3*j := by
  obtain ⟨_,a,d,_,hd,hj,rfl,rfl,rfl⟩ := c
  have ad : a ≤ d := Nat.le_trans (Nat.le_add_right _ _) (bounds hd).1
  have dj : d ≤ j := Nat.le_trans (Nat.le_add_right _ _) (bounds hj).1
  unfold ServicePlatformFinal.total ServicePlatformExitOutcome.subtotal
  omega

theorem lower (c : ServicePlatformSerialBudget.Costs lsr j n l i) :
    871 ≤ n ∧ 872 ≤ l ∧ 218 ≤ i ∧ 119 ≤ j := by
  obtain ⟨_,a,d,ha,hd,hj,rfl,rfl,rfl⟩ := c
  have first : 0 + 52 ≤ a := (bounds ha).1
  have second : a + 52 ≤ d := (bounds hd).1
  have done : d + 15 ≤ j := (bounds hj).1
  omega

#print axioms price
#print axioms lower
end FormLang.Architecture.ServicePlatformSerialCharge
