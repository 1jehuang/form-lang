import FormLang.Stage2.RegisterGuestExprSpec

/-!
# Exact capacity test for the last atom

`atom` tests the row pointer before reading a token. There is no repeated
capacity test on `combine` or `close`: after the final atom a bounded tail
of arithmetic and load records can still be written. `next_line` has a
separate guard. Do not infer a fault just from a final pointer ≥ 75536.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedScalar

variable {n base dest sp pc : Nat} {b : Bool}

/-- Number of complete rows before the last `atom` guard. In a binary
expression the operator itself emits nothing until both sides are ready. -/
def exprLast {b : Bool} : Expr n b → Nat
  | .reg _ | .lit _ => 0
  | .load a => exprLast a
  | .bin x _ y => x.cost.get .instr + exprLast y

theorem expr_rows (e : Expr n b) (base dest sp : Nat) :
    (e.expand base dest sp).code.length = e.cost.get .instr := by
  induction e generalizing base dest sp with
  | reg | lit => rfl
  | load _ ih => simp only [Expr.expand, Expr.cost, List.length_append, ih, Cost.add_get]; rfl
  | bin _ _ _ l r => simp only [Expr.expand, Expr.cost, List.length_append, l, r, Cost.add_get]; rfl

/-- A right operand does not contain a top-level binary operator, so
leaves at most one local row after its last atom. -/
theorem expr_tail (e : Expr n b) : exprLast e ≤ e.cost.get .instr ∧
    e.cost.get .instr ≤ exprLast e + 2*e.depth + (if b then 2 else 1) := by
  induction e with
  | reg => change 0 ≤ 0 ∧ 0 ≤ 0 + 2*0 + _; omega
  | lit => change 0 ≤ 1 ∧ 1 ≤ 0 + 2*0 + _; split <;> omega
  | load a ih =>
    change exprLast a ≤ a.cost.get .instr + 1 ∧
      a.cost.get .instr + 1 ≤ exprLast a + 2*(a.depth+1) + _
    simp only [↓reduceIte] at ih
    split <;> omega
  | bin x _ y _ right =>
    change x.cost.get .instr + exprLast y ≤ x.cost.get .instr + y.cost.get .instr + 1 ∧
      x.cost.get .instr + y.cost.get .instr + 1 ≤
        x.cost.get .instr + exprLast y + 2*max x.depth y.depth + 2
    simp only [Bool.false_eq_true, ↓reduceIte] at right
    omega

theorem expr_last_of_total (e : Expr n b)
    (room : pc + 4*(e.expand base dest sp).code.length < 75536) : pc + 4*exprLast e < 75536 := by
  rw [expr_rows] at room
  have := (expr_tail e).1
  omega

private theorem depth_of_ok (e : Expr n b) (ok : (e.expand base dest sp).ok = true) :
    e.depth = 0 ∨ sp + e.depth ≤ 16 := by
  induction e generalizing base dest sp with
  | reg | lit => exact .inl rfl
  | load a ih =>
    simp only [Expr.expand,Bool.and_eq_true,decide_eq_true_eq] at ok
    have := ih ok.1.2
    rw [Expr.depth]; omega
  | bin _ _ _ left right =>
    simp only [Expr.expand,Bool.and_eq_true,decide_eq_true_eq] at ok
    have l := left ok.1.1
    have r := right ok.1.2
    rw [Expr.depth]; omega

/-- The stack and temporary guards, together with the last atom check,
keep even the unguarded tail well below both publication cells. -/
theorem expr_end_bound {e : Expr n b} (room : pc + 4*exprLast e < 75536)
    (ok : (e.expand base dest sp).ok = true) :
    pc + 4*(e.expand base dest sp).code.length < 75672 := by
  rw [expr_rows]
  have depth := depth_of_ok e ok
  have tail := (expr_tail e).2
  split at tail <;> omega

end FormLang.Stage2.RegisterGuest
