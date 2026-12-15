import FormLang.Architecture.ServiceModeSwitch
import FormLang.Architecture.BootInterrupt

/-! Two independent successful-path projections in flat 64-bit CPL0 mode.
Assume uninterrupted execution, legal segment loads and successful instruction,
descriptor and stack accesses. Addresses use nonwrapping Nat arithmetic. No
claim about branch reachability between windows, the CALL push or return. -/
namespace FormLang.Architecture.ServicePlatformLanding
open Backend.X64ShippedAccept

structure Output where
  ds : Nat
  es : Nat
  ss : Nat
  sp : Nat
  next : Nat
  deriving DecidableEq

/-- MOV AX, imm16; load DS, ES and SS from AX; MOV ESP, imm32 zero-extends. -/
def run (b : ByteArray) (ip : Nat) : Option Output := do
  guard (b.size == 15)
  guard ((b.extract 0 2).data == #[0x66, 0xb8])
  let ax := Sys.KBootPages.le b 2 2
  guard ((b.extract 4 11).data == #[0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0, 0xbc])
  return ⟨ax, ax, ax, Sys.KBootPages.le b 11 4, ip + 15⟩

/-- As in `BootCallSite.decode`, accept only nonnegative signed rel32.
Return the target and return address for one exact E8 instruction. -/
def decodeCall (b : ByteArray) (ip : Nat) : Option (Nat × Nat) := do
  guard (b.size == 5 && b[0]? == some 0xe8)
  let rel := Sys.KBootPages.le b 1 4
  guard (rel < 2^31)
  let ra := ip + 5
  return (ra + rel, ra)

theorem landing {b : ByteArray} {t : ServiceModeSwitch.Output}
    (e : ServiceModeSwitch.Effects t)
    (eq : b.extract 0x1049 0x1058 = staged.extract 0x1049 0x1058) :
    run (b.extract 0x1049 0x1058) t.ip =
      some ⟨16, 16, 16, BootInterrupt.frame false, 0x100058⟩ := by
  rw [eq, e.ip, stagedView.extract]
  decide +kernel

theorem call {b : ByteArray}
    (eq : b.extract 0x1116 0x111b = staged.extract 0x1116 0x111b) :
    decodeCall (b.extract 0x1116 0x111b) 0x100116 = some (0x10040d, 0x10011b) := by
  rw [eq, stagedView.extract]
  decide +kernel

end FormLang.Architecture.ServicePlatformLanding
