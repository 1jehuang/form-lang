import FormLang.Stage2.LinuxExecBytes

/-! Relate little-endian file slices to individual instruction encodings,
including bytes skipped by control transfer. No execution premises here. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed Isa

def bankDisp (r : Nat) := (disp r).toUInt8

def badDisp (ip : Nat) := UInt32.ofNat (4294967296 + 365 - ip - 20)

def branchDisp (d : Int) := UInt32.ofNat (relative d)

def guardOps (ip : Nat) : List Op := [.cmpALimit, .jb 7, .nop, .nop, .jmp (badDisp ip)]

def ops (ip : Nat) : Instr → List Op
  | .basic (.li a v) => List.replicate 6 .nop ++ [.movabs (UInt64.ofNat v)] ++
      List.replicate 4 .nop ++ [.saveA (bankDisp a), .jmp8 14]
  | .basic (.add a b c) => [.loadA (bankDisp b), .loadD (bankDisp c), .addAD, .nop,
      .saveA (bankDisp a), .jmp8 22]
  | .basic (.sub a b c) => [.loadA (bankDisp b), .loadD (bankDisp c), .subAD, .sbbDD,
      .notD, .andAD, .saveA (bankDisp a), .jmp8 14]
  | .basic (.ld a b) => [.loadA (bankDisp b), .nop, .nop, .nop, .nop] ++ guardOps ip ++
      [.loadAt, .saveA (bankDisp a), .jmp8 10]
  | .basic (.st a b) => [.loadA (bankDisp a), .loadD (bankDisp b)] ++ guardOps ip ++
      [.storeAt, .jmp8 14]
  | .basic .fence => [.mfence, .jmp8 35]
  | .bz a d => [.loadA (bankDisp a), .testA] ++ List.replicate 7 .nop ++
      [.jz (branchDisp d), .jmp8 18]
  | .jmp d => List.replicate 15 .nop ++ [.jmp (branchDisp d), .jmp8 18]
  | _ => []

private theorem joinDigits {l n} (small : l < 256^n) (h m : Nat) :
    digits (l + 256^n*h) (n+m) = digits l n ++ digits h m := by
  induction n generalizing l with
  | zero => simp at small; simp [small, digits, Backend.X64.le]
  | succ n ih =>
    have step (v k) : digits v (k+1) = v % 256 :: digits (v/256) k := by
      simp [digits, Backend.X64.le_succ]
    rw [Nat.succ_add, step, step l, Nat.pow_succ', Nat.mul_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih]
    · rfl
    rw [Nat.pow_succ'] at small
    omega

theorem bankDisp_nat (a : Nat) : (bankDisp a).toNat = disp a := by
  simp [bankDisp, disp]

private theorem digit (a : Nat) : digits (disp a) 1 = [(bankDisp a).toNat] := by
  rw [bankDisp_nat, digits, Backend.X64.le_succ]
  simp [Backend.X64.le, disp]

private theorem hi {l : Nat} (bound : l < 256^7) (a : Nat) :
    digits (l + disp a * 2^56) 8 = digits l 7 ++ [(bankDisp a).toNat] := by
  rw [Nat.mul_comm (disp a), ← digit]; exact joinDigits bound _ 1

private theorem mid {l : Nat} (bound : l < 256^3) (h a m : Nat) :
    digits (l + 256^4*h + disp a * 2^24) (4+m) =
      (digits l 3 ++ [(bankDisp a).toNat]) ++ digits h m := by
  have size : disp a < 256 := Nat.mod_lt _ (by decide)
  rw [show l + 256^4*h + disp a * 2^24 = (l + 256^3*disp a) + 256^4*h by omega,
    joinDigits (n := 4) (by omega), ← digit, ← joinDigits bound (disp a) 1]

private theorem pair (a b : Nat) :
    digits (24078514378869576 + disp a * 2^24 + disp b * 2^56) 8 =
    [0x48,0x8b,0x45,(bankDisp a).toNat,0x48,0x8b,0x55,(bankDisp b).toNat] := by
  have size : disp a < 256 := Nat.mod_lt _ (by decide)
  rw [hi (by omega)]
  exact congrArg (· ++ [(bankDisp b).toNat]) (mid (l := 0x458b48) (by decide) 0x558b48 a 3)

private theorem rel {d : Nat} (small : d < 2^32) (h : Nat) :
    digits (256^4*h + d) 8 = digits (UInt32.ofNat d).toNat 4 ++ digits h 4 := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt small, Nat.add_comm]
  exact joinDigits (n := 4) small h 4

private theorem wire (s : Slot) : (bytes s.words).map UInt8.toNat =
    digits s.x 8 ++ (digits s.y 8 ++ (digits s.z 8 ++ (digits s.u 8 ++ digits s.v 8))) := by
  simp [Slot.words, bytes, digits]

private def pad (n m : Nat) := List.replicate n 0x90 ++ List.replicate m 0

private theorem load_bytes {ip : Nat} (lo : 2560 ≤ ip) (a b : Nat) :
    let i := Instr.basic (.ld a b)
    (bytes (slot false ip i).words).map UInt8.toNat =
      (ops ip i).flatMap Op.enc ++ pad 2 8 := by
  have small : 4294967296 + 365 - ip - 20 < 2^32 := by omega
  simp only [wire, slot]
  erw [mid (l := 0x458b48) (by decide) 0x90909090 b 4,
    rel small 0xc7048b49, mid (l := 0x458948) (by decide) 0x90900aeb a 4]
  rfl

private theorem store_bytes {ip : Nat} (lo : 2560 ≤ ip) (a b : Nat) :
    let i := Instr.basic (.st a b)
    (bytes (slot false ip i).words).map UInt8.toNat =
      (ops ip i).flatMap Op.enc ++ pad 6 8 := by
  have small : 4294967296 + 365 - ip - 20 < 2^32 := by omega
  simp only [wire, slot, Bool.false_eq_true, ite_false]
  erw [pair a b, rel small 0xc7148949]
  rfl

private theorem branch_bytes {ip : Nat} {d : Int} (ok : d.natAbs ≤ 131072) (a : Nat) :
    (bytes (slot false ip (.bz a d)).words).map UInt8.toNat =
      (ops ip (.bz a d)).flatMap Op.enc ++ pad 2 16 := by
  simp only [wire, slot]
  erw [mid (l := 0x458b48) (by decide) 0x90c08548 a 4,
    rel (relative_target ok ip).1 0x909012eb]
  rfl

/-- The opcode paths start at the *actual* file offsets. All 40 bytes
of each guest slot are covered by the equation, not just the opcodes. -/
theorem slot_bytes {ip : Nat} (lo : 2560 ≤ ip) {i : Instr} (ok : supported i = true) :
    ∃ padding, (bytes (slot false ip i).words).map UInt8.toNat =
      (ops ip i).flatMap Op.enc ++ padding := by
  cases i with
  | basic b =>
    cases b with
    | li a v =>
      simp only [supported, decide_eq_true_eq] at ok
      refine ⟨pad 6 8, ?_⟩
      simp only [wire, slot, ops, List.flatMap_append, List.flatMap_cons, Op.enc,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt ok.2]
      erw [hi (l := 19572718149079184) (by decide) a]
      rfl
    | add a b c =>
      refine ⟨pad 6 16, ?_⟩
      simp only [wire, slot]
      erw [pair b c, hi (l := 19572718153236808) (by decide) a]
      rfl
    | sub a b c =>
      refine ⟨pad 6 8, ?_⟩
      simp only [wire, slot]
      erw [pair b c, hi (l := 19572719215528146) (by decide) a]
      rfl
    | ld a b => exact ⟨_,load_bytes lo a b⟩
    | st a b => exact ⟨_,store_bytes lo a b⟩
    | fence =>
      refine ⟨pad 3 32, ?_⟩
      simp only [slot, ops]
      decide +kernel
    | ldw | stw => contradiction
  | bz a d =>
    simp only [supported, decide_eq_true_eq] at ok
    exact ⟨_,branch_bytes ok.2 a⟩
  | jmp d =>
    simp only [supported, decide_eq_true_eq] at ok
    refine ⟨pad 2 16, ?_⟩
    simp only [wire, slot]
    erw [rel (relative_target ok ip).1 0x909012eb]
    rfl

theorem block {bs ip i} (lo : 2560 ≤ ip) (ok : supported i = true)
    (h : slice bs ip 40 = bytes (slot false ip i).words) : Block bs ip (ops ip i) :=
  Block.of_slice h (slot_bytes lo ok)

theorem return_block {bs b pre m} (e : Embedded bs b pre m) :
    Block bs (offset pre + 40*m.code.length) [.ret] :=
  Block.of_slice e.ret ⟨[0,0,0,0,0,0,0],rfl⟩

theorem exit_block {bs b} (ok : LinuxSeed.decode bs = some b) :
    Block bs 0x16d [.movEdi 125, .movEax 60, .syscall] := by
  have wire : slice bs (0x100 + 109) 12 = slice (bytes launcher) 109 12 := by
    rw [← (sections ok).launcher, slice_slice _ _ _ _ _ (by decide)]
  exact Block.of_slice wire ⟨[],rfl⟩

end FormLang.Stage2.LinuxExec
