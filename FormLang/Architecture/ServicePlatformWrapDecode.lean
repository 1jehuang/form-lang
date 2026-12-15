import FormLang.Architecture.ServicePlatformInitCode

/-! Prefix decoder for the x86-64 instructions in start_service. -/
namespace FormLang.Architecture.ServicePlatformWrapDecode

/-- Registers use x86 encoding numbers. Deltas start at the following PC. -/
inductive Op where
  | subSP | addSP | mov (r v : Nat) | call (delta : Nat)
  | load (r a : Nat) | store (a v : Nat) | save (a : Nat)
  | cmp (n : Nat) | ja (delta : Nat) | jne (delta : Nat)
  | inc | clear | ret
  deriving DecidableEq, Repr

private def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

private def positive (n : Nat) : Bool := 0 < n && n < 0x80000000

/-- Decode one instruction and its byte count. Sign-extended fields are
restricted to positive values. MOV to a 32-bit register instead zero-extends. -/
def decode : List UInt8 → Option (Op × Nat)
  | 0xc3 :: _ => some (.ret, 1)
  | 0x31 :: 0xff :: _ => some (.clear, 2)
  | 0x48 :: 0xff :: 0xc0 :: _ => some (.inc, 3)
  | 0x48 :: 0x83 :: 0xec :: 8 :: _ => some (.subSP, 4)
  | 0x48 :: 0x83 :: 0xc4 :: 8 :: _ => some (.addSP, 4)
  | 0x48 :: 0x83 :: 0xf8 :: n :: _ =>
    if 0 < n && n < 128 then some (.cmp n.toNat, 4) else none
  | 0xbf :: a :: b :: c :: d :: _ => some (.mov 7 (word a b c d), 5)
  | 0xbe :: a :: b :: c :: d :: _ => some (.mov 6 (word a b c d), 5)
  | 0xba :: a :: b :: c :: d :: _ => some (.mov 2 (word a b c d), 5)
  | 0xe8 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.call n, 5) else none
  | 0x0f :: 0x87 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.ja n, 6) else none
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.jne n, 6) else none
  | 0x48 :: 0x3d :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.cmp n, 6) else none
  | 0x48 :: 0x8b :: 0x04 :: 0x25 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.load 0 n, 8) else none
  | 0x48 :: 0x8b :: 0x34 :: 0x25 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.load 6 n, 8) else none
  | 0x48 :: 0x89 :: 0x04 :: 0x25 :: a :: b :: c :: d :: _ =>
    let n := word a b c d
    if positive n then some (.save n, 8) else none
  | 0x48 :: 0xc7 :: 4 :: 0x25 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
    let addr := word a b c d
    let imm := word e f g h
    if positive addr && positive imm then some (.store addr imm, 12) else none
  | _ => none

end FormLang.Architecture.ServicePlatformWrapDecode
