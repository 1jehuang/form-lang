import FormLang.Stage2.NativeCompiler

set_option linter.deprecated false
namespace FormLang.Stage2.NativeProof
open Isa Backend.Rv64 NativeCompiler NativeEncoding NativeFormat

/-- Native format correspondence for every supported serialized operand tuple. -/
theorem template_correct (b : Basic) (h : Supported (.basic b)) :
    (lowerB b).map (List.map RInstr.encode) =
      .ok (encoded (operands (.basic b)) (chunks (.basic b))) := by
  cases b with
  | li d n =>
    rcases h with ⟨hd, hn⟩
    have h64 : ¬ n ≥ 2^64 := by omega
    have h63 : n < 2^63 := by omega
    have hf : fits (n : Int) 12 = true := by simp [fits]; omega
    have hli : liS (5 + d) 12 (toS64 n) = [.addi (5 + d) 0 n] := by
      rw [toS64, if_pos h63, liS]
      simp only [hf, ↓reduceIte]
    simp [lowerB, bind, pure, Except.pure, Except.map, Except.bind, reg, hd, h64, hli, RInstr.encode,
      chunks, liChunks, encoded, value, operands, encode]
    have hw := li_word d n hd hn
    omega
  | add d a b =>
    rcases h with ⟨hd, ha, hb⟩
    simp [lowerB, bind, pure, Except.pure, Except.map, Except.bind, reg, hd, ha, hb, RInstr.encode,
      chunks, addChunks, encoded, value, operands, encode]
    have hw := add_word d a b hd ha hb
    omega
  | sub d a b =>
    rcases h with ⟨hd, ha, hb⟩
    simp [lowerB, bind, pure, Except.pure, Except.map, Except.bind, reg, hd, ha, hb, RInstr.encode,
      chunks, subChunks, encoded, value, operands, encode]
    simp [Backend.Rv64.sltu, Backend.Rv64.sub, Backend.Rv64.addi, Backend.Rv64.and,
      iType, bits, TP]
    refine ⟨?_, ?_, ?_⟩ <;> rw [rType_arith] <;> omega
  | ld d a =>
    rcases h with ⟨hd, ha⟩
    simp [lowerB, bind, pure, Except.pure, Except.map, Except.bind, reg, hd, ha, RInstr.encode,
      chunks, ldChunks, encoded, value, operands, encode]
    simp [Backend.Rv64.slli, Backend.Rv64.add, Backend.Rv64.ld, rType_arith, TP, GP]
    constructor
    · rw [iType_arith_int] <;> omega
    · rw [iType_arith_int] <;> omega
  | st a s =>
    rcases h with ⟨ha, hs⟩
    simp [lowerB, bind, pure, Except.pure, Except.map, Except.bind, reg, ha, hs, RInstr.encode,
      chunks, stChunks, encoded, value, operands, encode]
    simp [Backend.Rv64.slli, Backend.Rv64.add, Backend.Rv64.sd, rType_arith,
      sType, bits, TP, GP]
    constructor
    · rw [iType_arith_int] <;> omega
    · simp only [Nat.or_assoc]
      change (5+s) <<< 20 ||| 143395 = _
      rw [← Nat.shiftLeft_add_eq_or_of_lt (a := 5 + s) (i := 20) (b := 143395) (by decide)]
      simp only [Nat.shiftLeft_eq]
      omega
  | fence => rfl
  | ldw k d a => exact False.elim h
  | stw k a s => exact False.elim h

end FormLang.Stage2.NativeProof
