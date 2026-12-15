import FormLang.Architecture.ServicePlatformVoluntaryStep
import FormLang.Architecture.ServicePlatformSettleDispatchRun

namespace FormLang.Architecture.ServicePlatformVoluntaryRange
open ServicePlatformVoluntaryDecode

/-- Even in the shared window, the reset decoder rejects each saved-frame prefix. -/
private theorem disjoint {bs op n} (h : decode bs = some (op,n)) :
    ServicePlatformResetDecode.decode bs = none := by
  unfold decode at h
  split at h <;> first | rfl | contradiction

/-- Neither reset nor serial can claim a decoded saved-frame instruction. -/
theorem free {lsr m} {s : BootSerialReturn.S} {op n}
    (f : fetch m s.pc = some (op,n)) : ServicePlatformSettleDispatchRun.step lsr m s = none := by
  have pc := ServicePlatformVoluntaryStep.range f
  have reset : 0x100295 ≤ s.pc ∧ s.pc < 0x100310 := by omega
  have miss : ServicePlatformResetDecode.fetch m s.pc = none := by
    rw [fetch, ite_eq_left pc] at f
    rw [ServicePlatformResetDecode.fetch, ite_eq_left reset]
    exact disjoint f
  have serial : ServicePlatformExitSerial.code m s.pc = none := by
    cases h : ServicePlatformExitSerial.code m s.pc with
    | none => rfl
    | some p =>
      obtain ⟨op,len⟩ := p
      have := ServicePlatformHandlerRange.serial h
      omega
  have handler : ServicePlatformHandlerStep.step lsr m s = none := by
    simp only [ServicePlatformHandlerStep.step, ServicePlatformHandlerStep.decode,
      miss, serial, Option.map_none]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    split
    · rfl
    exact ite_eq_right (by omega)
  simp only [ServicePlatformSettleDispatchRun.step, ServicePlatformSettleRun.step, handler]
  rw [ite_eq_right (by omega),
    ServicePlatformHandlerStep.decode, ServicePlatformSettleDecode.fetch, ite_eq_right (by omega),
    ite_eq_right (by omega), ServicePlatformHandlerStep.decode,
    ServicePlatformSettleDispatchDecode.fetch, ite_eq_right (by omega)]
  rfl

#print axioms free
end FormLang.Architecture.ServicePlatformVoluntaryRange
