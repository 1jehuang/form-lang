import FormLang.Machine.Object
import FormLang.Backend.X64Enc

namespace FormLang.Machine.ObjectFetch
open FormLang.Machine.Obj FormLang.Backend

def node : X64.XInstr → Node
  | .movI d n => .op (.imm d (UInt64.ofNat n))
  | .lea d x y => .op (.lea d x y 1)
  | .leaS d x y => .op (.lea d x y 8)
  | .ld d x => .op (.load 8 d x 0)
  | .ldz k d x => .op (.load k d x 0)
  | .st x v => .op (.store 8 x 0 v)
  | .stn k x v => .op (.store k x 0 v)
  | .movR d x => .op (.mov d x)
  | .subR d x => .op (.sub d x)
  | .cmovb d x => .op (.cmovB d x)
  | .zero d => .op (.zero d)
  | .test x => .op (.test x)
  | .push x => .op (.push x)
  | .pop d => .op (.pop d)
  | .mfence => .op .mfence
  | .ret => .ret
  | .jz d => .jz d
  | .jmp d => .jump d

def sign8 (d : Nat) : UInt64 := UInt64.ofNat d - (if d < 128 then 0 else 256)

def spill : List Nat → Option (Node × Nat)
  | 0x49 :: 0x8b :: 0x43 :: d :: _ => some (.op (.load 8 0 11 (sign8 d)),4)
  | 0x49 :: 0x8b :: 0x4b :: d :: _ => some (.op (.load 8 1 11 (sign8 d)),4)
  | 0x49 :: 0x8b :: 0x53 :: d :: _ => some (.op (.load 8 2 11 (sign8 d)),4)
  | 0x49 :: 0x89 :: 0x43 :: d :: _ => some (.op (.store 8 11 (sign8 d) 0),4)
  | 0x49 :: 0x03 :: 0x43 :: d :: _ => some (.op (.addMem 0 11 (sign8 d)),4)
  | 0x49 :: 0x2b :: 0x43 :: d :: _ => some (.op (.subMem 0 11 (sign8 d)),4)
  | 0x49 :: 0x83 :: 0x7b :: d :: 0 :: _ => some (.op (.cmpZero 11 (sign8 d)),5)
  | 0x4c :: 0x8d :: 0x5c :: 0x24 :: 104 :: _ => some (.op (.offset 11 4 104),5)
  | 0x49 :: 0x8d :: 0x63 :: 112 :: _ => some (.op (.offset 4 11 112),4)
  | 0x0f :: 0xb6 :: 0 :: _ => some (.op (.load 1 0 0 0),3)
  | 0x0f :: 0xb7 :: 0 :: _ => some (.op (.load 2 0 0 0),3)
  | 0x88 :: 8 :: _ => some (.op (.store 1 0 0 1),2)
  | _ => none

def decode (bs : List Nat) : Option (Node × Nat) :=
  match X64.dec bs with
  | some (i,n) => some (node i,n)
  | none => spill bs

/-- The longest supported instruction is MOV r64, imm64. Never pad at EOF. -/
def window (file : Array UInt8) (pc : Nat) :=
  (file.extract pc (pc + 10)).toList.map UInt8.toNat

/-- Both branch displacements are relative to the returned byte index. -/
def fetch (file : Array UInt8) (pc : Nat) : Option (Node × Nat) :=
  match decode (window file pc) with
  | none => none
  | some (i,n) => if pc < pc+n ∧ pc+n ≤ file.size then some (i,pc+n) else none

theorem bounds {file pc op q} (h : fetch file pc = some (op,q)) : pc < q ∧ q ≤ file.size := by
  unfold fetch at h
  split at h
  · contradiction
  split at h
  · cases h
    assumption
  · contradiction

theorem locality {a b : Array UInt8} {pc : Nat} (s : a.size = b.size)
    (h : a.extract pc (pc+10) = b.extract pc (pc+10)) : fetch a pc = fetch b pc := by
  unfold fetch window
  rw [s,h]

example : fetch #[0,0x49,0x8b,0x43,152] 1 = some (.op (getSlot 0 0),5) := by decide
example : fetch #[0x49,0x83,0x7b,152,1] 0 = none := by decide
example : fetch #[0x49,0x83,0x7b,152] 0 = none := by decide
example : fetch #[0x49,0x8d,4,194] 0 = some (.op (.lea 0 10 0 8),4) := by decide
example : fetch #[0x49,0x8d,4,2] 0 = some (.op (.lea 0 10 0 1),4) := by decide
example : fetch #[15,132,250,255,255,255] 0 = some (.jz (-6),6) := by decide
example : fetch #[233,0,0,0] 0 = none := by decide
example : fetch #[0x48,0xb8,0,0,0,0,0,0,0] 0 = none := by decide

example : fetch #[0x48,0xb8,255,255,255,255,255,255,255,255] 0 = some (.op (.imm 0 18446744073709551615),10) := by decide
example : fetch #[0x49,0x83,0x7b,104,0] 0 = some (.op (.cmpZero 11 104),5) := by decide
example : fetch #[0x4c,0x8d,0x5c,0x24,104] 0 = some (.op (.offset 11 4 104),5) := by decide
example : fetch #[0x49,0x8d,0x63,112] 0 = some (.op (.offset 4 11 112),4) := by decide
example : fetch #[15,182,0] 0 = some (.op (.load 1 0 0 0),3) := by decide
example : fetch #[136,8] 0 = some (.op (.store 1 0 0 1),2) := by decide
example : fetch #[233,251,255,255,255] 0 = some (.jump (-5),5) := by decide

end FormLang.Machine.ObjectFetch
