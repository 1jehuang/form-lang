import FormLang.Stage2.LinuxSeed

/-! Instruction fetch for the scalar guest part of `bootstrap/linux.form`.
This is a decoder for the *individual* long-mode encodings encountered here,
not a slot recognizer. Offsets are file bytes: RIP = imageBase + ip. Fetch
assumes the RX mapping presents exactly these immutable bytes. Unsupported
encodings are outside this model, not necessarily invalid on a processor. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open Backend.X64 (le leN leN_le le_len)

/-- Intel SDM 253665-086US, Vol. 2. Fixed ModR/M and SIB operands are named
in the constructors. Immediate and displacement fields retain their bits. -/
inductive Op where
  | nop | mfence
  | movabs (n : UInt64)                         -- RAX, imm64
  | loadA (d : UInt8) | loadD (d : UInt8)        -- RAX or RDX, [RBP+disp8]
  | saveA (d : UInt8)                            -- [RBP+disp8], RAX
  | addAD | subAD | sbbDD | notD | andAD
  | cmpALimit | testA                            -- RAX, R14 or RAX, RAX
  | loadAt | storeAt                             -- RAX from / RDX to [R15+8*RAX]
  | jb (d : UInt8) | jmp8 (d : UInt8)
  | jz (d : UInt32) | jmp (d : UInt32)
  | movEdi (n : UInt32) | movEax (n : UInt32)
  | ret | syscall
  | cmpEax (v : UInt32) | jne (d : UInt8)        -- host store trailer
  deriving DecidableEq, Repr

private def imm32 : List Nat → Option UInt32
  | a :: b :: c :: d :: _ => some (UInt32.ofNat (leN [a,b,c,d]))
  | _ => none

/-- Inspect the opcode and all operands. Do not consult a source program,
slot boundary, expected instruction, or inverse of the Linux emitter. -/
def decodeOp : List Nat → Option Op
  | 0x90 :: _ => some .nop
  | 0x0f :: 0xae :: 0xf0 :: _ => some .mfence
  | 0x48 :: 0xb8 :: t => (Backend.X64.imm8 t).map fun n => .movabs (UInt64.ofNat n)
  | 0x48 :: 0x8b :: 0x45 :: d :: _ => some (.loadA d.toUInt8)
  | 0x48 :: 0x8b :: 0x55 :: d :: _ => some (.loadD d.toUInt8)
  | 0x48 :: 0x89 :: 0x45 :: d :: _ => some (.saveA d.toUInt8)
  | 0x48 :: 0x01 :: 0xd0 :: _ => some .addAD
  | 0x48 :: 0x29 :: 0xd0 :: _ => some .subAD
  | 0x48 :: 0x19 :: 0xd2 :: _ => some .sbbDD
  | 0x48 :: 0xf7 :: 0xd2 :: _ => some .notD
  | 0x48 :: 0x21 :: 0xd0 :: _ => some .andAD
  | 0x4c :: 0x39 :: 0xf0 :: _ => some .cmpALimit
  | 0x48 :: 0x85 :: 0xc0 :: _ => some .testA
  | 0x49 :: 0x8b :: 0x04 :: 0xc7 :: _ => some .loadAt
  | 0x49 :: 0x89 :: 0x14 :: 0xc7 :: _ => some .storeAt
  | 0x3d :: t => (imm32 t).map .cmpEax
  | 0x75 :: d :: _ => some (.jne d.toUInt8)
  | 0x72 :: d :: _ => some (.jb d.toUInt8)
  | 0xeb :: d :: _ => some (.jmp8 d.toUInt8)
  | 0x0f :: 0x84 :: t => (imm32 t).map .jz
  | 0xe9 :: t => (imm32 t).map .jmp
  | 0xbf :: t => (imm32 t).map .movEdi
  | 0xb8 :: t => (imm32 t).map .movEax
  | 0xc3 :: _ => some .ret
  | 0x0f :: 0x05 :: _ => some .syscall
  | _ => none

def fetch (bs : Bytes) (ip : Nat) := decodeOp (((bs.drop ip).take 10).map UInt8.toNat)

def Op.len : Op → Nat
  | .nop | .ret => 1
  | .jb _ | .jne _ | .jmp8 _ | .syscall => 2
  | .loadA _ | .loadD _ | .saveA _ | .loadAt | .storeAt => 4
  | .jmp _ | .movEdi _ | .movEax _ | .cmpEax _ => 5
  | .jz _ => 6
  | .movabs _ => 10
  | _ => 3

/-- A convenient witness for successful fetches. These bytes have to be
proved equal to the emitter's packed decimal constants separately. -/
def digits (v n : Nat) := (le v n).map UInt8.toNat

def Op.enc : Op → List Nat
  | .nop => [0x90]
  | .mfence => [0x0f,0xae,0xf0]
  | .movabs n => 0x48 :: 0xb8 :: digits n.toNat 8
  | .loadA d => [0x48,0x8b,0x45,d.toNat]
  | .loadD d => [0x48,0x8b,0x55,d.toNat]
  | .saveA d => [0x48,0x89,0x45,d.toNat]
  | .addAD => [0x48,0x01,0xd0]
  | .subAD => [0x48,0x29,0xd0]
  | .sbbDD => [0x48,0x19,0xd2]
  | .notD => [0x48,0xf7,0xd2]
  | .andAD => [0x48,0x21,0xd0]
  | .cmpALimit => [0x4c,0x39,0xf0]
  | .testA => [0x48,0x85,0xc0]
  | .loadAt => [0x49,0x8b,0x04,0xc7]
  | .storeAt => [0x49,0x89,0x14,0xc7]
  | .cmpEax v => 0x3d :: digits v.toNat 4
  | .jne d => [0x75,d.toNat]
  | .jb d => [0x72,d.toNat]
  | .jmp8 d => [0xeb,d.toNat]
  | .jz d => 0x0f :: 0x84 :: digits d.toNat 4
  | .jmp d => 0xe9 :: digits d.toNat 4
  | .movEdi n => 0xbf :: digits n.toNat 4
  | .movEax n => 0xb8 :: digits n.toNat 4
  | .ret => [0xc3]
  | .syscall => [0x0f,0x05]

theorem Op.enc_length (op : Op) : op.enc.length = op.len := by cases op <;> rfl

private theorem dword (d : UInt32) : UInt32.ofNat (leN (digits d.toNat 4)) = d := by
  rw [digits, leN_le, Nat.mod_eq_of_lt d.toNat_lt, UInt32.ofNat_toNat]

theorem Op.decoded (op : Op) (tail : List Nat) :
    decodeOp ((op.enc ++ tail).take 10) = some op := by
  cases op with
  | movabs n =>
    change some (Op.movabs (UInt64.ofNat (leN (digits n.toNat 8)))) = _
    rw [digits, leN_le, Nat.mod_eq_of_lt n.toNat_lt, UInt64.ofNat_toNat]
  | jz d => exact congrArg (some ∘ Op.jz) (dword d)
  | jmp d => exact congrArg (some ∘ Op.jmp) (dword d)
  | movEdi n => exact congrArg (some ∘ Op.movEdi) (dword n)
  | movEax n => exact congrArg (some ∘ Op.movEax) (dword n)
  | loadA d => exact congrArg (some ∘ Op.loadA) (@UInt8.ofNat_toNat d)
  | loadD d => exact congrArg (some ∘ Op.loadD) (@UInt8.ofNat_toNat d)
  | saveA d => exact congrArg (some ∘ Op.saveA) (@UInt8.ofNat_toNat d)
  | cmpEax v => exact congrArg (some ∘ Op.cmpEax) (dword v)
  | jne d => exact congrArg (some ∘ Op.jne) (@UInt8.ofNat_toNat d)
  | jb d => exact congrArg (some ∘ Op.jb) (@UInt8.ofNat_toNat d)
  | jmp8 d => exact congrArg (some ∘ Op.jmp8) (@UInt8.ofNat_toNat d)
  | _ => rfl

/-- Bytes at the given offset, allowing arbitrary suffix and padding. -/
def Block (bs : Bytes) (ip : Nat) (ops : List Op) : Prop :=
  ∃ tail, (bs.drop ip).map UInt8.toNat = ops.flatMap Op.enc ++ tail

namespace Block
variable {bs : Bytes} {ip : Nat} {op : Op} {ops rest : List Op}

theorem of_slice {n : Nat} {data : Bytes} (h : LinuxSeed.slice bs ip n = data)
    (wire : ∃ pad, data.map UInt8.toNat = ops.flatMap Op.enc ++ pad) : Block bs ip ops := by
  obtain ⟨pad, eq⟩ := wire
  refine ⟨pad ++ ((bs.drop ip).drop n).map UInt8.toNat, ?_⟩
  rw [← List.append_assoc, ← eq, ← h, LinuxSeed.slice, ← List.map_append, List.take_append_drop]

theorem head (h : Block bs ip (op :: ops)) : fetch bs ip = some op := by
  obtain ⟨tail, eq⟩ := h
  rw [fetch, List.map_take, eq, List.flatMap_cons, List.append_assoc, op.decoded]

theorem tail (h : Block bs ip (op :: ops)) : Block bs (ip+op.len) ops := by
  obtain ⟨tail, eq⟩ := h
  refine ⟨tail, ?_⟩
  rw [← List.drop_drop, List.map_drop, eq, List.flatMap_cons, List.append_assoc,
    List.drop_left' op.enc_length]

theorem left (h : Block bs ip (ops ++ rest)) : Block bs ip ops := by
  obtain ⟨tail, eq⟩ := h
  exact ⟨rest.flatMap Op.enc ++ tail, by rw [eq, List.flatMap_append, List.append_assoc]⟩

theorem right (h : Block bs ip (ops ++ rest)) :
    Block bs (ip + (ops.flatMap Op.enc).length) rest := by
  obtain ⟨tail, eq⟩ := h
  refine ⟨tail, ?_⟩
  rw [← List.drop_drop, List.map_drop, eq, List.flatMap_append, List.append_assoc,
    List.drop_left]

end Block
end FormLang.Stage2.LinuxExec
