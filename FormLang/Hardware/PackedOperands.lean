import FormLang.Hardware.RegisterFile

/-! Whole-instruction decoding in 64-bit mode, following Intel SDM Vol. 2,
`PADDQ/VPADDQ`. Legacy 66 0F D4 without REX names low registers only.
Two-byte VEX C5 encodes inverted R and vvvv, L, and pp=01; r/m stays low.
No REX, VEX3, EVEX, memory, redundant prefixes, or stream framing. Execution
assumes enabled ISA/OS state and normal completion, not feature detection. -/
namespace FormLang.Hardware.PackedOperands
open RegisterFile

abbrev Low := Fin 8

def widen (r : Low) : Reg := r.castLE (by decide)

inductive Op where
  | legacy (d b : Low)
  | vex (wide : Bool) (d a : Reg) (b : Low)
  deriving DecidableEq, Repr

private def modByte (d b : Low) : UInt8 := (192 + 8*d.val + b.val).toUInt8
private def low (n : Nat) : Low := ⟨n%8, Nat.mod_lt _ (by decide)⟩
private def reg (n : Nat) : Reg := ⟨n%16, Nat.mod_lt _ (by decide)⟩
private def vexByte (w : Bool) (d a : Reg) : UInt8 :=
  ((if d.val < 8 then 128 else 0) + 8*(15-a.val) + (if w then 4 else 0) + 1).toUInt8

def encode : Op → List UInt8
  | .legacy d b => [0x66,0x0f,0xd4,modByte d b]
  | .vex w d a b => [0xc5,vexByte w d a,0xd4,modByte (low d.val) b]

private def fields (m : UInt8) := (low (m.toNat/8), low m.toNat)
private def vexFields (p : UInt8) (lo : Low) :=
  (p.toNat / 4 % 2 == 1, reg (lo.val + (if p.toNat < 128 then 8 else 0)), reg (15 - p.toNat / 8 % 16))

def decode : List UInt8 → Option Op
  | [0x66,0x0f,0xd4,m] => if m.toNat < 192 then none else some (.legacy (fields m).1 (fields m).2)
  | [0xc5,p,0xd4,m] => if m.toNat < 192 ∨ p.toNat % 4 ≠ 1 then none else
      let (w,d,a) := vexFields p (fields m).1
      some (.vex w d a (fields m).2)
  | _ => none

private theorem mod_ok : ∀ d b : Low, ¬ (modByte d b).toNat < 192 ∧ fields (modByte d b) = (d,b) := by decide +kernel
private theorem vex_ok : ∀ w d a, (vexByte w d a).toNat % 4 = 1 ∧ vexFields (vexByte w d a) (low d.val) = (w,d,a) := by decide +kernel

theorem roundtrip (op : Op) : decode (encode op) = some op := by
  cases op with
  | legacy d b => simp [encode, decode, (mod_ok d b).1, (mod_ok d b).2]
  | vex w d a b => simp [encode, decode, (mod_ok (low d.val) b).1, (mod_ok (low d.val) b).2, (vex_ok w d a).1, (vex_ok w d a).2]

theorem legacy_memory (m : UInt8) (h : m.toNat < 192) : decode [0x66,0x0f,0xd4,m] = none := by simp [decode,h]
theorem vex_excluded (p m : UInt8) (h : m.toNat < 192 ∨ p.toNat % 4 ≠ 1) : decode [0xc5,p,0xd4,m] = none := by simp [decode,h]

def effect (s : Vectors) : Op → Vectors
  | .legacy d b => paddq s (widen d) (widen b)
  | .vex false d a b => vpaddq128 s d a (widen b)
  | .vex true d a b => vpaddq256 s d a (widen b)

theorem execute_encoded (s : Vectors) (op : Op) : (decode (encode op)).map (effect s) = some (effect s op) := by simp [roundtrip]

example : decode [0xc5,0x09,0xd4,0xff] = some (.vex false 15 14 7) := by decide
end FormLang.Hardware.PackedOperands
