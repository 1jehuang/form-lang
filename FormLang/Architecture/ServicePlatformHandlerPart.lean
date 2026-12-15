import FormLang.Architecture.ServicePlatformHandlerStep

/-! PC guards select the existing instruction semantics, without a trusted
    segment tag. These lifts cover arbitrary prefixes, not just the success case. -/
namespace FormLang.Architecture.ServicePlatformHandlerPart
open ServicePlatformHandlerStep

variable {m s t n}

theorem front (lsr : Nat → Nat) (p : ServicePlatformFrontStep.Path m s t n) :
    run lsr m n s = some t := by
  refine ServicePlatformHandlerRun.lift p ?_
  intro v op len f
  have bound := ServicePlatformHandlerRange.front f
  simp only [step, ite_eq_left bound, decode, f, Option.map_some]

theorem guardPC (lsr : Nat → Nat) (p : ServicePlatformRouteStep.Path m s t n) :
    run lsr m n s = some t := by
  refine ServicePlatformHandlerRun.lift p ?_
  intro v op len f
  have bound := ServicePlatformHandlerRange.guardPC f
  unfold step
  rw [ite_eq_right (by omega), ite_eq_left bound, decode, f]
  rfl

theorem setup (lsr : Nat → Nat) (p : ServicePlatformResetStep.Path m s t n) :
    run lsr m n s = some t := by
  refine ServicePlatformHandlerRun.lift p ?_
  intro v op len f
  have bound := ServicePlatformResetRange.valid f
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left bound, decode, f]
  rfl

#print axioms front
#print axioms guardPC
#print axioms setup
end FormLang.Architecture.ServicePlatformHandlerPart
