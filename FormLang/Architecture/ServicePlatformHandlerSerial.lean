import FormLang.Architecture.ServicePlatformHandlerStep

namespace FormLang.Architecture.ServicePlatformHandlerSerial
open ServicePlatformHandlerStep

theorem next {lsr m} (s : BootSerialReturn.S)
    (pc : (0x1003cc ≤ s.pc ∧ s.pc < 0x1003ee) ∨ (0x101010 ≤ s.pc ∧ s.pc < 0x101044)) :
    step lsr m s = decode (ServicePlatformExitSerial.code m) (BootSerialReturn.exec lsr) s := by
  unfold step
  repeat' first | split | omega | rfl

/-- Replay every serial instruction with the same read cursor and output log. -/
theorem serial {m lsr s t n}
    (p : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) s t n) :
    run lsr m n s = some t := by
  unfold run
  induction p with
  | refl => rfl
  | step f _ ih =>
    rw [ServicePlatformHandlerRun.run, next _ (ServicePlatformHandlerRange.serial f), decode, f]
    exact ih

#print axioms next
#print axioms serial
end FormLang.Architecture.ServicePlatformHandlerSerial
