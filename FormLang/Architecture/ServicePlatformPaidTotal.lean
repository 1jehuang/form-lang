import FormLang.Architecture.ServicePlatformSerialBudget
import FormLang.Architecture.ServicePlatformSerialCharge

namespace FormLang.Architecture.ServicePlatformPaidTotal

variable {lsr : Nat → Nat} {j n l i : Nat}

/-- Modeled instructions for exactly two paid exit handlers plus DONE through debug OUT. -/
theorem price (c : ServicePlatformSerialBudget.Costs lsr j n l i) :
    (12627+n) + (12627+l) + i = 26858 + 3*j := by
  have charge := ServicePlatformSerialCharge.price c 0
  unfold ServicePlatformFinal.total ServicePlatformExitOutcome.subtotal at charge
  omega

theorem lower (c : ServicePlatformSerialBudget.Costs lsr j n l i) :
    27215 ≤ (12627+n) + (12627+l) + i := by
  rw [price c]
  have reads := (ServicePlatformSerialCharge.lower c).2.2.2
  omega

#print axioms price
#print axioms lower
end FormLang.Architecture.ServicePlatformPaidTotal
