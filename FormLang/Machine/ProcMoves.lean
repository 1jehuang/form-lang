import FormLang.Machine.Lower

namespace FormLang.Machine.Proc

theorem load_correct (i : Nat) (w : Width) (x : Val) (d : Word) :
    Implements (lower (.load i w x d)) (.load i w x d) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval, operand_exec, put_exec]
  constructor
  exact ⟨rfl, rfl, by simp⟩

theorem store_correct (w : Width) (a v : Val) (d : Word) :
    Implements (lower (.store w a v d)) (.store w a v d) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval, operand_exec]
  constructor
  exact ⟨rfl, rfl, by simp⟩

theorem assign_correct (i : Nat) (x : Val) :
    Implements (lower (.assign i x)) (.assign i x) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval, operand_exec, put_exec]
  constructor
  exact ⟨rfl, rfl, by simp⟩

theorem addr_correct (i a : Nat) :
    Implements (lower (.addr i a)) (.addr i a) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval, put_exec]
  constructor
  exact ⟨rfl, rfl, by simp⟩

theorem jump_correct (q : Nat) :
    Implements (lower (.jump q)) (.jump q) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval]
  constructor
  exact ⟨rfl, rfl, by simp⟩

private theorem flags_test (t : CPU) (a b : Word) (c : Test) :
    (t.flags a b).test c = c.holds a b := by
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [CPU.flags, CPU.test, Test.holds] <;> grind

theorem branch_correct (c : Test) (x y : Val) (q : Nat) :
    Implements (lower (.branch c x y q)) (.branch c x y q) := by
  intro fall t
  simp only [lower, Block.run, sweep, Stmt.eval, operand_exec]
  simp only [Option.bind, Ins.exec, Option.map_some, Ctrl.exec, flags_test]
  constructor
  exact ⟨rfl, rfl, by simp⟩

end FormLang.Machine.Proc
