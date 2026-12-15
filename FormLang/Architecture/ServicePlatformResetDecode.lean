import FormLang.Architecture.ServicePlatformExitLink
import FormLang.Architecture.ServicePlatformYieldText

namespace FormLang.Architecture.ServicePlatformResetDecode
open Backend.X64ShippedAccept BootByteWalk

inductive Op where
  | job | peer | zero | cmp (n : Nat) | je (d : Int) | jne (d : Int)
  | test | call (d : Int) | sub | load | shr | count
  deriving DecidableEq

/-- Pinned encodings on the returned row path. Displacements are relative to next RIP. -/
def decode : List Nat → Option (Op × Nat)
  | 0x48::0x89::0xdf::_ => some (.job, 3)
  | 0x48::0x8b::0x73::0x10::_ => some (.peer, 4)
  | 0x31::0xd2::_ => some (.zero, 2)
  | 0x48::0x81::0x7c::0x24::0x78::0x80::0x00::0x00::0x00::_ => some (.cmp 128, 9)
  | 0x74::0x0e::_ => some (.je 14, 2)
  | 0x48::0x83::0x7c::0x24::0x78::0x20::_ => some (.cmp 32, 6)
  | 0x75::0x4c::_ => some (.jne 76, 2)
  | 0x48::0x85::0xd2::_ => some (.test, 3)
  | 0x75::0x0e::_ => some (.jne 14, 2)
  | 0xe8::0x04::0x02::0x00::0x00::_ => some (.call 516, 5)
  | 0x48::0x83::0xec::0x08::_ => some (.sub, 4)
  | 0x48::0x8b::0x7b::0x18::_ => some (.load, 4)
  | 0x48::0xc1::0xef::0x03::_ => some (.shr, 4)
  | 0xbe::0x00::0x04::0x00::0x00::_ => some (.count, 5)
  | 0xe8::0x8f::0x07::0x00::0x00::_ => some (.call 1935, 5)
  | _ => none

def fetch (m : Bytes) (pc : Nat) :=
  if 0x100295 ≤ pc ∧ pc < 0x100310 then
    decode (((ServiceLoader.block m 0x100223 237).drop (pc-0x100223)).map UInt8.toNat)
  else if 0x10050b ≤ pc ∧ pc < 0x100521 then
    decode (((ServiceLoader.block m 0x10050b 22).drop (pc-0x10050b)).map UInt8.toNat)
  else none

set_option maxRecDepth 4096

theorem classify {m} (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x100295 = some (.job, 3) ∧
    fetch m 0x100298 = some (.peer, 4) ∧
    fetch m 0x10029c = some (.zero, 2) ∧
    fetch m 0x10029e = some (.cmp 128, 9) ∧
    fetch m 0x1002a7 = some (.je 14, 2) ∧
    fetch m 0x1002a9 = some (.cmp 32, 6) ∧
    fetch m 0x1002af = some (.jne 76, 2) := by
  simp (config := { decide := true }) only [fetch, txt.interrupt, ↓reduceIte]

theorem service {m} (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x1002fd = some (.test, 3) ∧
    fetch m 0x100300 = some (.jne 14, 2) ∧
    fetch m 0x100302 = some (.call 516, 5) := by
  simp (config := { decide := true }) only [fetch, txt.interrupt, ↓reduceIte]

theorem setup {m} (code : ServiceLoader.block m 0x10050b 22 = BootSerialAccess.span staged 0x150b 22) :
    fetch m 0x10050b = some (.sub, 4) ∧
    fetch m 0x10050f = some (.load, 4) ∧
    fetch m 0x100513 = some (.shr, 4) ∧
    fetch m 0x100517 = some (.count, 5) ∧
    fetch m 0x10051c = some (.call 1935, 5) := by
  have bytes := ServicePlatformExitLink.setup
  unfold BootExitToReset.SetupBytes at bytes
  simp (config := { decide := true }) only [fetch, code, bytes, ↓reduceIte]

#print axioms classify
#print axioms service
#print axioms setup
end FormLang.Architecture.ServicePlatformResetDecode
