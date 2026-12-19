import FormLang.Machine.Lower

namespace FormLang.Machine.Proc

private theorem mask_count (b : Word) : b.toUInt8.toUInt64 &&& 63 = b &&& 63 := by
  apply UInt64.toNat_inj.mp
  have mask (n : Nat) : n &&& 63 = n % 64 := Nat.and_two_pow_sub_one_eq_mod n 6
  simp [mask] <;> omega

private theorem div_guard (b : Word) : (b == 0 || decide (0 ≥ b)) = (b == 0) := by
  apply Bool.eq_iff_iff.mpr
  have h : 0 ≥ b ↔ b = 0 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
    simp
  simp [h]

private theorem quotient (a b : Word) : UInt64.ofNat (a.toNat / b.toNat) = a / b := by
  rw [← UInt64.toNat_div, UInt64.ofNat_toNat]

private theorem remainder (a b : Word) : UInt64.ofNat (a.toNat % b.toNat) = a % b := by
  rw [← UInt64.toNat_mod, UInt64.ofNat_toNat]

theorem binary_correct (i : Nat) (op : Op) (x y : Val) :
    Implements (lower (.binary i op x y)) (.binary i op x y) := by
  intro fall t
  simp only [lower, Block.run, List.cons_append, List.nil_append, sweep, operand_exec,
    Option.bind_some, Stmt.eval]
  cases op <;> simp only [Op.code, List.cons_append, List.nil_append, sweep,
    ↓put_exec, Ins.exec, CPU.set, CPU.flags, Op.apply, Option.bind_some, eq_self, reduceCtorEq, ite_false,
    ite_true, decide_eq_true_eq, mask_count, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add,
    quotient, remainder, div_guard]
  case sub => split <;> exact .some ⟨rfl, rfl, by simp⟩
  case div | rem =>
    split
    · exact .none
    · exact .some ⟨rfl, rfl, by simp⟩
  all_goals exact .some ⟨rfl, rfl, by simp⟩

end FormLang.Machine.Proc
