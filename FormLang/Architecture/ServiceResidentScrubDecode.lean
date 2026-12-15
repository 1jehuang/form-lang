import FormLang.Architecture.ServiceResidentWipeCode

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

/-- Terminal forms only. Branch operands are positive byte displacements
from the next instruction. Registers use hardware numbers. -/
inductive Op where
  | cmp (imm : Nat)
  | jne (d : Nat)
  | jmp (d : Nat)
  | mov (reg imm : Nat)
  | cli | cld
  | zero (reg : Nat)
  | store (addr : Nat)
  | stos | scas | copy
  | out (port : Nat)
  | hlt
  deriving Repr, DecidableEq

private abbrev Width := { n : Nat // 1 ≤ n ∧ n ≤ 12 }
private abbrev Instruction := Op × Width

private def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

private def positive (v bound : Nat) (op : Nat → Op) (w : Width) : Option Instruction :=
  if 0 < v ∧ v < bound then some (op v, w) else none

private def selfXor (m : UInt8) (base : Nat) (w : Width) : Option Instruction :=
  let r := m.toNat % 8
  if m.toNat = 0xc0 + 9 * r then some (.zero (base + r), w) else none

private def project : List UInt8 → Option Instruction
  | 0x83 :: 0xf8 :: i :: _ => positive i.toNat 128 .cmp ⟨3, by decide⟩
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ =>
    positive (word a b c d) 0x80000000 .jne ⟨6, by decide⟩
  | 0x75 :: i :: _ => positive i.toNat 128 .jne ⟨2, by decide⟩
  | 0xe9 :: a :: b :: c :: d :: _ => positive (word a b c d) 0x80000000 .jmp ⟨5, by decide⟩
  | 0xeb :: i :: _ => positive i.toNat 128 .jmp ⟨2, by decide⟩
  | 0xb9 :: a :: b :: c :: d :: _ => some (.mov 1 (word a b c d), ⟨5, by decide⟩)
  | 0xbb :: a :: b :: c :: d :: _ => some (.mov 3 (word a b c d), ⟨5, by decide⟩)
  | 0xbc :: a :: b :: c :: d :: _ => some (.mov 4 (word a b c d), ⟨5, by decide⟩)
  | 0xbf :: a :: b :: c :: d :: _ => some (.mov 7 (word a b c d), ⟨5, by decide⟩)
  | 0xfa :: _ => some (.cli, ⟨1, by decide⟩)
  | 0xfc :: _ => some (.cld, ⟨1, by decide⟩)
  | 0x31 :: m :: _ => selfXor m 0 ⟨2, by decide⟩
  | 0x45 :: 0x31 :: m :: _ => selfXor m 8 ⟨3, by decide⟩
  | 0x48 :: 0xc7 :: 4 :: 0x25 :: a :: b :: c :: d :: 0 :: 0 :: 0 :: 0 :: _ =>
    positive (word a b c d) 0x80000000 .store ⟨12, by decide⟩
  | 0xf3 :: 0x48 :: 0xab :: _ => some (.stos, ⟨3, by decide⟩)
  | 0xf3 :: 0x48 :: 0xaf :: _ => some (.scas, ⟨3, by decide⟩)
  | 0x89 :: 0xd8 :: _ => some (.copy, ⟨2, by decide⟩)
  | 0xe7 :: 0xf4 :: _ => some (.out 0xf4, ⟨2, by decide⟩)
  | 0xf4 :: _ => some (.hlt, ⟨1, by decide⟩)
  | _ => none

def decode (xs : List UInt8) : Option (Op × Nat) :=
  (project xs).map fun i => (i.1, i.2.val)

theorem decode_width {xs : List UInt8} {op : Op} {n : Nat}
    (h : decode xs = some (op,n)) : 1 ≤ n ∧ n ≤ 12 := by
  unfold decode at h
  generalize project xs = p at h
  cases p with
  | none => contradiction
  | some i =>
    have e : i.2.val = n := congrArg Prod.snd (Option.some.inj h)
    exact e ▸ i.2.property

example (t : List UInt8) : decode (0x0f :: 0x85 :: 0x46 :: 2 :: 0 :: 0 :: t) =
    some (.jne 0x246, 6) := rfl
example (t : List UInt8) : decode (0x45 :: 0x31 :: 0xff :: t) = some (.zero 15, 3) := rfl
example (t : List UInt8) : decode (0x48 :: 0xc7 :: 4 :: 0x25 :: 0x28 :: 0x11 :: 0x10 ::
    0 :: 0 :: 0 :: 0 :: 0 :: t) = some (.store 0x101128, 12) := rfl
example (t : List UInt8) : decode (0xeb :: 0xfd :: t) = none := rfl
example (t : List UInt8) : decode (0x31 :: 0xc1 :: t) = none := rfl

end FormLang.Architecture.ServiceResidentWipe.Scrub
