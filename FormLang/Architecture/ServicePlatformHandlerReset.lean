import FormLang.Architecture.ServicePlatformHandlerStep
import FormLang.Architecture.ServicePlatformHandlerBody

namespace FormLang.Architecture.ServicePlatformHandlerReset
open ServicePlatformHandlerStep
open BootSerialReturn (S)

private theorem single {pc x q y} (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (t : S)
    (guard : 0x100cb0 ≤ pc ∧ pc < 0x100d14)
    (next : ServicePlatformStep.step pc x = some (q,y)) :
    step lsr m {t with x, pc} = some {t with x := y, pc := q} := by
  simp only [step]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left guard, next]
  rfl

private theorem lift {pc x r z n} (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (t : S)
    (path : ServicePlatformStep.Steps (fun p _ => 0x100cb0 ≤ p ∧ p < 0x100d14) pc x r z n) :
    run lsr m n {t with x, pc} = some {t with x := z, pc := r} := by
  induction path with
  | refl => rfl
  | cons guard next _ ih =>
    rw [run, ServicePlatformHandlerRun.run, single lsr m t guard next]
    exact ih

theorem reset {i m irq u y} (h : ServicePlatformExitCuts.Input i m irq u y)
    (lsr : Nat → Nat) (t : S) :
    run lsr m 11284 {t with x := u, pc := 0x100cb0} =
      some {t with x := ServicePlatformInitABI.back y, pc := 0x100521} :=
  lift lsr m t (ServicePlatformHandlerBody.reset h)

#print axioms reset
end FormLang.Architecture.ServicePlatformHandlerReset
