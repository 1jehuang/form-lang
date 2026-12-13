import FormLang.Stage2.NativeEncoding

/-! # Bit-level correspondence with the production RV64 encoders -/
namespace FormLang.Stage2.NativeFormat
open Backend.Rv64

private theorem concat (hi lo k : Nat) (h : lo < 2^k) :
    hi <<< k ||| lo = hi * 2^k + lo := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

/-- Disjoint bit fields can be assembled with addition in Sys, which has no OR. -/
theorem rType_arith (f7 rs2 rs1 f3 rd op : Nat)
    (h2 : rs2 < 32) (h1 : rs1 < 32) (h3 : f3 < 8)
    (hd : rd < 32) (ho : op < 128) :
    rType f7 rs2 rs1 f3 rd op =
      f7 * 33554432 + rs2 * 1048576 + rs1 * 32768 +
        f3 * 4096 + rd * 128 + op := by
  simp only [rType, Nat.or_assoc]
  rw [concat rd op 7 ho]
  rw [concat f3 (rd * 2^7 + op) 12 (by omega)]
  rw [concat rs1 (f3 * 2^12 + (rd * 2^7 + op)) 15 (by omega)]
  rw [concat rs2 (rs1 * 2^15 + (f3 * 2^12 + (rd * 2^7 + op))) 20 (by omega)]
  rw [concat f7 (rs2 * 2^20 + (rs1 * 2^15 + (f3 * 2^12 + (rd * 2^7 + op)))) 25 (by omega)]
  omega

theorem iType_arith (imm rs1 f3 rd op : Nat)
    (hi : imm < 4096) (h1 : rs1 < 32) (h3 : f3 < 8)
    (hd : rd < 32) (ho : op < 128) :
    iType (imm : Int) rs1 f3 rd op =
      imm * 1048576 + rs1 * 32768 + f3 * 4096 + rd * 128 + op := by
  have hb : bits (imm : Int) 12 = imm := by
    simp only [bits]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  simp only [iType, hb, Nat.or_assoc]
  rw [concat rd op 7 ho]
  rw [concat f3 (rd * 2^7 + op) 12 (by omega)]
  rw [concat rs1 (f3 * 2^12 + (rd * 2^7 + op)) 15 (by omega)]
  rw [concat imm (rs1 * 2^15 + (f3 * 2^12 + (rd * 2^7 + op))) 20 (by omega)]
  omega

theorem iType_arith_int (imm : Int) (rs1 f3 rd op : Nat)
    (h0 : 0 ≤ imm) (hi : imm < 4096) (h1 : rs1 < 32) (h3 : f3 < 8)
    (hd : rd < 32) (ho : op < 128) :
    iType imm rs1 f3 rd op =
      imm.toNat * 1048576 + rs1 * 32768 + f3 * 4096 + rd * 128 + op := by
  have he : (imm.toNat : Int) = imm := by omega
  have hn : imm.toNat < 4096 := by omega
  have h := iType_arith imm.toNat rs1 f3 rd op hn h1 h3 hd ho
  rw [he] at h
  exact h

/-- Dynamic `add` lowering agrees with the existing native backend for all operands. -/
theorem add_word (rd a b : Nat) (hd : rd ≤ 26) (ha : a ≤ 26) (hb : b ≤ 26) :
    0x33 + (rd + 5) * 128 + (a + 5) * 32768 + (b + 5) * 1048576 =
      Backend.Rv64.add (5 + rd) (5 + a) (5 + b) := by
  rw [Backend.Rv64.add, rType_arith]
  all_goals omega

/-- Dynamic short-immediate lowering agrees with the native backend encoding. -/
theorem li_word (rd n : Nat) (hd : rd ≤ 26) (hn : n < 2048) :
    0x13 + (rd + 5) * 128 + n * 1048576 =
      Backend.Rv64.addi (5 + rd) 0 n := by
  rw [Backend.Rv64.addi, iType_arith]
  all_goals omega

end FormLang.Stage2.NativeFormat
