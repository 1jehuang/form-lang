import FormLang.Backend.Rv64

/-! # Arithmetic RV64 branch fields for Sys

The word builders operate on natural byte displacements in two's complement.
The correspondence is about encoding, not validation of range or alignment.
-/
namespace FormLang.Stage2.NativeBranchFormat
open Backend.Rv64

/-- B immediate fields in instruction order: 12, 10:5, 4:1, 11. -/
def bWord (i rs2 rs1 f3 : Nat) : Nat :=
  i / 4096 % 2 * 2147483648 + i / 32 % 64 * 33554432 +
    rs2 * 1048576 + rs1 * 32768 + f3 * 4096 +
    i / 2 % 16 * 256 + i / 2048 % 2 * 128 + 0x63

/-- J immediate fields in instruction order: 20, 10:1, 11, 19:12. -/
def jWord (i rd : Nat) : Nat :=
  i / 1048576 % 2 * 2147483648 + i / 2 % 1024 * 2097152 +
    i / 2048 % 2 * 1048576 + i / 4096 % 256 * 4096 + rd * 128 + 0x6f

private theorem concat (hi lo k : Nat) (h : lo < 2^k) :
    hi <<< k ||| lo = hi * 2^k + lo := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

private theorem field (i pos width : Nat) :
    (i >>> pos) &&& (2^width - 1) = i / 2^pos % 2^width := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem bType_arith (imm : Int) (rs2 rs1 f3 : Nat)
    (h2 : rs2 < 32) (h1 : rs1 < 32) (h3 : f3 < 8) :
    bType imm rs2 rs1 f3 = bWord (bits imm 13) rs2 rs1 f3 := by
  unfold bType bWord
  dsimp only
  rw [field _ 12 1, field _ 5 6, field _ 1 4, field _ 11 1]
  simp only [Nat.or_assoc, Nat.add_assoc]
  simp (disch := omega) only [concat]
  <;> rfl

theorem jType_arith (imm : Int) (rd : Nat) (hd : rd < 32) :
    jType imm rd = jWord (bits imm 21) rd := by
  unfold jType jWord
  dsimp only
  rw [field _ 20 1, field _ 1 10, field _ 11 1, field _ 12 8]
  simp only [Nat.or_assoc, Nat.add_assoc]
  simp (disch := omega) only [concat]
  <;> rfl

/- `pc` and `target` are RV instruction indices. Bias before subtracting so
   that even backwards edges use only natural arithmetic. -/
theorem bz_word (pc target r : Nat) (hr : r ≤ 26) (hb : pc ≤ target + 1024) :
    bWord (4 * ((target + 2048 - pc) % 2048)) 0 (5 + r) 0 =
      (RInstr.beq (5 + r) 0 ((target : Int) - pc)).encode := by
  rw [RInstr.encode, beq, bType_arith _ _ _ _ (by decide) (by omega) (by decide)]
  congr 1
  unfold bits
  omega

theorem jmp_word (pc target : Nat) (hb : pc ≤ target + 262144) :
    jWord (4 * ((target + 524288 - pc) % 524288)) 0 =
      (RInstr.j ((target : Int) - pc)).encode := by
  rw [RInstr.encode, jal, jType_arith _ _ (by decide)]
  congr 1
  unfold bits
  omega

end FormLang.Stage2.NativeBranchFormat
