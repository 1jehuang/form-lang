import FormLang.Hardware.RegisterFile
import FormLang.Hardware.PackedDecode

/-! Single register-only VEX.256.66.0F.WIG logical instructions in 64-bit mode.
Reference: Intel SDM order 325383, Vol. 2 (VEX encoding, PAND, PANDN, POR,
PXOR) and Vol. 1 §14.3. Assume ordinary user-mode execution at an instruction
boundary, enabled legacy SSE state and normal completion. CPUID and XCR0 are
inputs, not inferred from the bytes. Only the RegisterFile YMM projection is
modeled, not faults, ZMM upper bits, memory, flags, timing or stream framing. -/
namespace FormLang.Hardware.Avx2Logic
open RegisterFile

inductive Gate | band | andNot | bor | bxor deriving DecidableEq, Repr

structure Op where
  gate : Gate
  dst : Reg
  a : Reg
  b : Reg
  deriving DecidableEq, Repr

def eval (g : Gate) (a b : Word) : Word :=
  match g with
  | .band => a &&& b
  | .andNot => (~~~a) &&& b
  | .bor => a ||| b
  | .bxor => a ^^^ b

def effect (s : Vectors) (o : Op) : Vectors :=
  put s o.dst (fun i => eval o.gate (s o.a i) (s o.b i))

theorem effect_lane (s : Vectors) (o : Op) (i : Fin 4) :
    effect s o o.dst i = eval o.gate (s o.a i) (s o.b i) := by simp [effect]

theorem effect_frame (s : Vectors) (o : Op) (r : Reg) (h : r ≠ o.dst) :
    effect s o r = s r := by simp [effect, h]

private def opcode : Gate → UInt8
  | .band => 0xdb
  | .andNot => 0xdf
  | .bor => 0xeb
  | .bxor => 0xef

private def gateOf : UInt8 → Option Gate
  | 0xdb => some .band
  | 0xdf => some .andNot
  | 0xeb => some .bor
  | 0xef => some .bxor
  | _ => none

private def reg (hi : Bool) (lo : Nat) : Reg :=
  ⟨(if hi then 8 else 0) + lo % 8, by split <;> omega⟩

private def source (p : UInt8) : Reg := ⟨15 - p.toNat / 8 % 16, by omega⟩

/-- L=1, pp=01, mod=11. R and B here are already uncomplemented. -/
private def fields (r b : Bool) (p op m : UInt8) : Option Op :=
  if p.toNat % 8 = 5 ∧ 192 ≤ m.toNat then
    (gateOf op).map fun g => ⟨g, reg r (m.toNat / 8), source p, reg b m.toNat⟩
  else none

/-- In register mode X is unused. W is ignored by all four opcodes. -/
def decode : List UInt8 → Option Op
  | [0xc5,p,op,m] => fields (p.toNat < 128) false p op m
  | [0xc4,e,p,op,m] => if e.toNat % 32 = 1 then
      fields (e.toNat < 128) (e.toNat / 32 % 2 == 0) p op m else none
  | _ => none

private def high (r : Reg) : Bool := decide (8 ≤ r.val)

private def payload (top : Bool) (a : Reg) : UInt8 :=
  ((if top then 128 else 0) + 8 * (15 - a.val) + 5).toUInt8

private def modRM (d b : Reg) : UInt8 :=
  (192 + 8 * (d.val % 8) + b.val % 8).toUInt8

private def extByte (r x b : Bool) : UInt8 :=
  ((if r then 0 else 128) + (if x then 0 else 64) + (if b then 0 else 32) + 1).toUInt8

/-- VEX3 supports all operands, including a high ModR/M r/m register. -/
def encode3 (o : Op) (x w : Bool) : List UInt8 :=
  [0xc4, extByte (high o.dst) x (high o.b), payload w o.a, opcode o.gate, modRM o.dst o.b]

/-- Prefer VEX2 when the r/m register needs no extension bit. -/
def encode (o : Op) : List UInt8 :=
  if high o.b then encode3 o false false else
    [0xc5, payload (!high o.dst) o.a, opcode o.gate, modRM o.dst o.b]

private theorem opcode_ok (g : Gate) : gateOf (opcode g) = some g := by cases g <;> rfl

private theorem payload_ok : ∀ top a,
    (payload top a).toNat % 8 = 5 ∧ source (payload top a) = a ∧
    decide ((payload top a).toNat < 128) = !top := by decide +kernel

private theorem ext_ok : ∀ r x b,
    (extByte r x b).toNat % 32 = 1 ∧ decide ((extByte r x b).toNat < 128) = r ∧
    ((extByte r x b).toNat / 32 % 2 == 0) = b := by decide +kernel

private theorem modRM_ok : ∀ d b,
    192 ≤ (modRM d b).toNat ∧ reg (high d) ((modRM d b).toNat / 8) = d ∧
    reg (high b) (modRM d b).toNat = b := by decide +kernel

private theorem fields_ok (o : Op) (top : Bool) :
    fields (high o.dst) (high o.b) (payload top o.a) (opcode o.gate) (modRM o.dst o.b) = some o := by
  obtain ⟨hm, hd, hb⟩ := modRM_ok o.dst o.b
  obtain ⟨hl, ha, _⟩ := payload_ok top o.a
  simp [fields, hm, hd, hb, hl, ha, opcode_ok]

theorem roundtrip3 (o : Op) (x w : Bool) : decode (encode3 o x w) = some o := by
  obtain ⟨hm, hr, hb⟩ := ext_ok (high o.dst) x (high o.b)
  simp only [encode3, decode, hm, ite_true, hr, hb, fields_ok]

theorem roundtrip (o : Op) : decode (encode o) = some o := by
  cases h : high o.b with
  | true => simp [encode, h, roundtrip3]
  | false =>
    have hf := fields_ok o (!high o.dst)
    rw [h] at hf
    simp only [encode, h, Bool.false_eq_true, ite_false, decode,
      (payload_ok (!high o.dst) o.a).2.2, Bool.not_not, hf]

theorem vex2_excluded (p op m : UInt8) (h : p.toNat % 8 ≠ 5 ∨ m.toNat < 192) :
    decode [0xc5,p,op,m] = none := by
  have bad : ¬ (p.toNat % 8 = 5 ∧ 192 ≤ m.toNat) := by omega
  simp [decode, fields, bad]

theorem vex3_excluded (e p op m : UInt8)
    (h : e.toNat % 32 ≠ 1 ∨ p.toNat % 8 ≠ 5 ∨ m.toNat < 192) :
    decode [0xc4,e,p,op,m] = none := by
  by_cases hm : e.toNat % 32 = 1
  · have bad : ¬ (p.toNat % 8 = 5 ∧ 192 ≤ m.toNat) := by omega
    simp [decode, hm, fields, bad]
  · simp [decode, hm]

abbrev Features := PackedDecode.Features

/-- AVX, AVX2, OSXSAVE and both XCR0 XMM/YMM state bits are required. -/
def enabled (f : Features) : Bool :=
  f.avx && f.avx2 && f.osxsave && f.xmmState && f.ymmState

def execute (f : Features) (s : Vectors) (bs : List UInt8) : Option Vectors :=
  if enabled f then (decode bs).map (effect s) else none

theorem execute_iff (f : Features) (s t : Vectors) (bs : List UInt8) :
    execute f s bs = some t ↔ enabled f = true ∧ ∃ o, decode bs = some o ∧ effect s o = t := by
  cases h : enabled f <;> simp [execute, h, Option.map_eq_some_iff]

theorem execute_encoded (f : Features) (s : Vectors) (o : Op) :
    execute f s (encode o) = if enabled f then some (effect s o) else none := by
  simp [execute, roundtrip]

example : enabled ⟨true,true,true,true,true,false⟩ = false := by decide
example : enabled ⟨true,true,false,true,true,true⟩ = false := by decide
example : decode [0xc5,0xcd,0xdf,0xcb] = some ⟨.andNot,1,6,3⟩ := by decide
example : decode [0xc5,0x05,0xdb,0xff] = some ⟨.band,15,15,7⟩ := by decide
example : decode [0xc4,0x41,0x0d,0xeb,0xfd] = some ⟨.bor,15,14,13⟩ := by decide
example : decode [0xc4,0x01,0x8d,0xef,0xfd] = some ⟨.bxor,15,14,13⟩ := by decide
example : eval .andNot 0x0f 0x33 = 0x30 := by decide
example : decode [0xc5,0xcd,0xdf,0x0b] = none := by decide
example : decode [0xc5,0xc9,0xdf,0xcb] = none := by decide
example : decode [0xc4,0x42,0x0d,0xeb,0xfd] = none := by decide
example : decode [0xc5,0xcd,0xdf,0xcb,0x90] = none := by decide

end FormLang.Hardware.Avx2Logic
