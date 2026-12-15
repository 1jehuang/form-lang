import FormLang.Architecture.ServicePlatformYieldText

namespace FormLang.Architecture.ServicePlatformFrontDecode
open BootByteWalk

inductive Op where
  | cld | cmpCS | jne (d : Int) | push (reg : Nat)
  | current | lea | cmpStack | root | cmpRoot | cmpVec | call (d : Int)
  deriving DecidableEq, Repr

/-- Exact encodings on the non-timer path. Branch operands are relative to the next PC. -/
def decode : List Nat → Option (Op × Nat)
  | 0xfc :: _ => some (.cld, 1)
  | 0x48 :: 0x83 :: 0x7c :: 0x24 :: 0x18 :: 0x23 :: _ => some (.cmpCS, 6)
  | 0x0f :: 0x85 :: 0x0a :: 0x0e :: 0x00 :: 0x00 :: _ => some (.jne 0xe0a, 6)
  | 0x50 :: _ => some (.push 0, 1)
  | 0x53 :: _ => some (.push 3, 1)
  | 0x51 :: _ => some (.push 1, 1)
  | 0x52 :: _ => some (.push 2, 1)
  | 0x56 :: _ => some (.push 6, 1)
  | 0x57 :: _ => some (.push 7, 1)
  | 0x55 :: _ => some (.push 5, 1)
  | 0x41 :: 0x50 :: _ => some (.push 8, 2)
  | 0x41 :: 0x51 :: _ => some (.push 9, 2)
  | 0x41 :: 0x52 :: _ => some (.push 10, 2)
  | 0x41 :: 0x53 :: _ => some (.push 11, 2)
  | 0x41 :: 0x54 :: _ => some (.push 12, 2)
  | 0x41 :: 0x55 :: _ => some (.push 13, 2)
  | 0x41 :: 0x56 :: _ => some (.push 14, 2)
  | 0x41 :: 0x57 :: _ => some (.push 15, 2)
  | 0x48 :: 0x8b :: 0x1c :: 0x25 :: 0x28 :: 0x11 :: 0x10 :: 0x00 :: _ => some (.current, 8)
  | 0x48 :: 0x8d :: 0x83 :: 0x50 :: 0x3f :: 0x00 :: 0x00 :: _ => some (.lea, 7)
  | 0x48 :: 0x39 :: 0xc4 :: _ => some (.cmpStack, 3)
  | 0x0f :: 0x85 :: 0xdb :: 0x0d :: 0x00 :: 0x00 :: _ => some (.jne 0xddb, 6)
  | 0x0f :: 0x20 :: 0xd8 :: _ => some (.root, 3)
  | 0x48 :: 0x3b :: 0x43 :: 0x08 :: _ => some (.cmpRoot, 4)
  | 0x0f :: 0x85 :: 0xce :: 0x0d :: 0x00 :: 0x00 :: _ => some (.jne 0xdce, 6)
  | 0x48 :: 0x83 :: 0x7c :: 0x24 :: 0x78 :: 0x20 :: _ => some (.cmpVec, 6)
  | 0x75 :: 0x06 :: _ => some (.jne 6, 2)
  | 0xe8 :: 0xee :: 0x00 :: 0x00 :: 0x00 :: _ => some (.call 0xee, 5)
  | _ => none

def fetch (m : Bytes) (pc : Nat) : Option (Op × Nat) :=
  if 0x100239 ≤ pc ∧ pc ≤ 0x100290 then
    decode ((BootSerialReturn.nats (ServiceLoader.block m 0x100223 237)).drop (pc - 0x100223))
  else none

set_option maxRecDepth 4096

theorem head {m : Bytes} (h : ServicePlatformYieldText.Text m) :
    fetch m 0x100239 = some (.cld, 1) ∧
    fetch m 0x10023a = some (.cmpCS, 6) ∧
    fetch m 0x100240 = some (.jne 0xe0a, 6) := by
  unfold fetch
  rw [h.interrupt]
  decide +kernel

theorem saves {m : Bytes} (h : ServicePlatformYieldText.Text m) :
    fetch m 0x100246 = some (.push 0, 1) ∧
    fetch m 0x100247 = some (.push 3, 1) ∧
    fetch m 0x100248 = some (.push 1, 1) ∧
    fetch m 0x100249 = some (.push 2, 1) ∧
    fetch m 0x10024a = some (.push 6, 1) ∧
    fetch m 0x10024b = some (.push 7, 1) ∧
    fetch m 0x10024c = some (.push 5, 1) ∧
    fetch m 0x10024d = some (.push 8, 2) ∧
    fetch m 0x10024f = some (.push 9, 2) ∧
    fetch m 0x100251 = some (.push 10, 2) ∧
    fetch m 0x100253 = some (.push 11, 2) ∧
    fetch m 0x100255 = some (.push 12, 2) ∧
    fetch m 0x100257 = some (.push 13, 2) ∧
    fetch m 0x100259 = some (.push 14, 2) ∧
    fetch m 0x10025b = some (.push 15, 2) := by
  unfold fetch
  rw [h.interrupt]
  decide +kernel

theorem tail {m : Bytes} (h : ServicePlatformYieldText.Text m) :
    fetch m 0x10025d = some (.current, 8) ∧
    fetch m 0x100265 = some (.lea, 7) ∧
    fetch m 0x10026c = some (.cmpStack, 3) ∧
    fetch m 0x10026f = some (.jne 0xddb, 6) ∧
    fetch m 0x100275 = some (.root, 3) ∧
    fetch m 0x100278 = some (.cmpRoot, 4) ∧
    fetch m 0x10027c = some (.jne 0xdce, 6) ∧
    fetch m 0x100282 = some (.cmpVec, 6) ∧
    fetch m 0x100288 = some (.jne 6, 2) ∧
    fetch m 0x100290 = some (.call 0xee, 5) := by
  unfold fetch
  rw [h.interrupt]
  decide +kernel

end FormLang.Architecture.ServicePlatformFrontDecode
