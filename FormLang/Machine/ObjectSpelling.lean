import FormLang.Machine.ObjectEncoder
import FormLang.Machine.ObjectAudit

/-! The concrete instructions selected for a scalar object. The ordinary
encoder is shared with the register backend. The spill backend addresses
slots relative to R11 with signed disp8 and omits redundant REX prefixes
when accessing the arena through RAX. Sizes and decodability are proved
for operations selected by the compiler, not arbitrary tuples of Uop. -/
namespace FormLang.Machine.ObjectSpelling
open Obj Backend

abbrev Octets := List UInt8

def Reads (b : Octets) (n : Node) : Prop :=
  0 < b.length ∧ b.length ≤ 10 ∧ ∀ rest : List Nat,
    ObjectFetch.decode (b.map UInt8.toNat ++ rest) = some (n, b.length)

def standard (d : Int) (i : X64.XInstr) := (X64.enc d i).toOption.getD []

theorem regular {i : X64.XInstr} {d : Int} (hi : X64.XOk i) (hd : X64.fits32 d = true) :
    Reads (standard d i) (ObjectFetch.node (X64.withRel d i)) := by
  obtain ⟨b,e,lo,hi'⟩ := ObjectEncoder.encodes hi hd
  rw [standard, e]
  refine ⟨lo,hi',?_⟩
  intro rest
  change ObjectFetch.decode (b.map UInt8.toNat ++ rest) = _
  rw [ObjectFetch.decode, X64.enc_dec hi e]
  rfl

def op : Uop → Octets
  | .imm d v => standard 0 (.movI d v.toNat)
  | .mov d x => standard 0 (.movR d x)
  | .lea d x y w => standard 0 (if w = 8 then .leaS d x y else .lea d x y)
  | .offset 11 4 _ => [0x4c,0x8d,0x5c,0x24,104]
  | .offset _ _ _ => [0x49,0x8d,0x63,112]
  | .load n d x v =>
    if x = 11 then [0x49,0x8b,(0x43 + 8*d).toUInt8,v.toUInt8]
    else if n = 8 then standard 0 (.ld d x)
    else if x = 0 then match n with
      | 1 => [0x0f,0xb6,0]
      | 2 => [0x0f,0xb7,0]
      | _ => [0x8b,0]
    else standard 0 (.ldz n d x)
  | .store n x v d =>
    if x = 11 then [0x49,0x89,0x43,v.toUInt8]
    else if n = 8 then standard 0 (.st x d)
    else if x = 0 then match n with
      | 1 => [0x88,8]
      | 2 => [0x66,0x89,8]
      | _ => [0x89,8]
    else standard 0 (.stn n x d)
  | .zero d => standard 0 (.zero d)
  | .sub d x => standard 0 (.subR d x)
  | .addMem _ _ v => [0x49,0x03,0x43,v.toUInt8]
  | .subMem _ _ v => [0x49,0x2b,0x43,v.toUInt8]
  | .cmovB d x => standard 0 (.cmovb d x)
  | .test x => standard 0 (.test x)
  | .cmpZero _ v => [0x49,0x83,0x7b,v.toUInt8,0]
  | .push x => standard 0 (.push x)
  | .pop x => standard 0 (.pop x)
  | .mfence => standard 0 .mfence

def Encoded (i : Uop) := Reads (op i) (.op i)
def Good (xs : List Uop) : Prop := ∀ i ∈ xs, Encoded i

theorem immediate {d : Nat} (hd : d < 16) (v : UInt64) : Encoded (.imm d v) := by
  have h := regular (i := .movI d v.toNat) (d := 0) ⟨hd, v.toNat_lt⟩ rfl
  simpa only [Encoded, op, X64.withRel, ObjectFetch.node, UInt64.ofNat_toNat] using h

end FormLang.Machine.ObjectSpelling
