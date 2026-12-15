import FormLang.Architecture.ServicePlatformYieldText

namespace FormLang.Architecture.ServicePlatformVoluntaryDecode
open BootByteWalk

inductive Op where
  | cmp (d n : Nat)
  | jne (d : Int) | jb (d : Int) | ja (d : Int) | jae (d : Int)
  | keep
  deriving DecidableEq

/-- Pinned saved-frame checks. Compare offsets are from RSP, branches from next RIP. -/
def decode : List Nat → Option (Op × Nat)
  | 0x48::0x83::0xbc::0x24::0xa8::0x00::0x00::0x00::0x1b::_ => some (.cmp 168 27, 9)
  | 0x75::0x3b::_ => some (.jne 59, 2)
  | 0x48::0x81::0xbc::0x24::0xa0::0x00::0x00::0x00::0x00::0x40::0x20::0x00::_ => some (.cmp 160 0x204000, 12)
  | 0x72::0x2d::_ => some (.jb 45, 2)
  | 0x48::0x81::0xbc::0x24::0xa0::0x00::0x00::0x00::0x00::0x50::0x20::0x00::_ => some (.cmp 160 0x205000, 12)
  | 0x77::0x1f::_ => some (.ja 31, 2)
  | 0x48::0x81::0xbc::0x24::0x88::0x00::0x00::0x00::0x00::0x00::0x20::0x00::_ => some (.cmp 136 0x200000, 12)
  | 0x72::0x11::_ => some (.jb 17, 2)
  | 0x48::0x81::0xbc::0x24::0x88::0x00::0x00::0x00::0x00::0x10::0x20::0x00::_ => some (.cmp 136 0x201000, 12)
  | 0x73::0x03::_ => some (.jae 3, 2)
  | 0x48::0x89::0xda::_ => some (.keep, 3)
  | _ => none

def fetch (m : Bytes) (pc : Nat) :=
  if 0x1002b7 ≤ pc ∧ pc < 0x1002fd then
    decode (((ServiceLoader.block m 0x100223 237).drop (pc-0x100223)).map UInt8.toNat)
  else none

set_option maxRecDepth 4096 in
theorem sites {m} (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x1002b7 = some (.cmp 168 27, 9) ∧
    fetch m 0x1002c0 = some (.jne 59, 2) ∧
    fetch m 0x1002c2 = some (.cmp 160 0x204000, 12) ∧
    fetch m 0x1002ce = some (.jb 45, 2) ∧
    fetch m 0x1002d0 = some (.cmp 160 0x205000, 12) ∧
    fetch m 0x1002dc = some (.ja 31, 2) ∧
    fetch m 0x1002de = some (.cmp 136 0x200000, 12) ∧
    fetch m 0x1002ea = some (.jb 17, 2) ∧
    fetch m 0x1002ec = some (.cmp 136 0x201000, 12) ∧
    fetch m 0x1002f8 = some (.jae 3, 2) ∧
    fetch m 0x1002fa = some (.keep, 3) := by
  simp (config := { decide := true }) only [fetch, txt.interrupt, ↓reduceIte]

#print axioms sites
end FormLang.Architecture.ServicePlatformVoluntaryDecode
