import FormLang.Architecture.ServicePlatformHandlerRange
import FormLang.Architecture.ServicePlatformHandlerRun
import FormLang.Architecture.ServicePlatformResetStep
import FormLang.Architecture.ServicePlatformStep

/-! One instruction at the current handler PC. There is no segment index,
seeded register, read-counter reset, or jump over a return. The projected
kernel text is the delivery snapshot. Reset fetch uses the current words. -/
namespace FormLang.Architecture.ServicePlatformHandlerStep
open BootSerialReturn (S)

def decode {α : Type} (fetch : Nat → Option (α × Nat))
    (act : α → Nat → S → S) (s : S) :=
  (fetch s.pc).map fun (op,n) => act op n s

def step (lsr : Nat → Nat) (m : BootByteWalk.Bytes) : S → Option S :=
  let serial := ServicePlatformExitSerial.code m
  fun s =>
    if 0x100239 ≤ s.pc ∧ s.pc ≤ 0x100290 then
      decode (ServicePlatformFrontDecode.fetch m) ServicePlatformFrontStep.act s
    else if 0x100383 ≤ s.pc ∧ s.pc < 0x1003cc then
      decode (ServicePlatformRouteDecode.fetch m) ServicePlatformRouteStep.act s
    else if (0x100295 ≤ s.pc ∧ s.pc < 0x100310) ∨ (0x10050b ≤ s.pc ∧ s.pc < 0x100521) then
      decode (ServicePlatformResetDecode.fetch m) ServicePlatformResetStep.act s
    else if 0x100cb0 ≤ s.pc ∧ s.pc < 0x100d14 then
      (ServicePlatformStep.step s.pc s.x).map fun (pc,x) => {s with pc,x}
    else decode serial (BootSerialReturn.exec lsr) s

abbrev run (lsr : Nat → Nat) (m : BootByteWalk.Bytes) := ServicePlatformHandlerRun.run (step lsr m)

end FormLang.Architecture.ServicePlatformHandlerStep
