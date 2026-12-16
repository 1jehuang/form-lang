import FormLang.Stage2.NamedParseNames
import FormLang.Stage2.NamedScalarRun

/-!
# The scalar control records of `bootstrap/registers.form`

Work after register resolution. Labels have a separate namespace, keyed by
full byte spelling. No label addresses or branch displacements are inputs.
The two expression calls share `tmp`, just as in a scalar store. Here they
are followed by `test`, `subtract`, `equality`, `branch`, then `jump`.
This models the algorithm, not execution of the guest, its trie or buffers.
-/
namespace FormLang.Stage2.NamedControl
open Isa NamedScalar
open NamedParse (Bytes)

inductive Cmp where
  | lt | gt | ne | le | eq | ge
  deriving DecidableEq, Repr

/-- First punctuation byte plus 100 for an adjacent `=`. -/
def Cmp.tag : Cmp → Nat
  | .lt => 60 | .gt => 62 | .ne => 133
  | .le => 160 | .eq => 161 | .ge => 162

def Cmp.holds : Cmp → Nat → Nat → Bool
  | .lt, a, b => decide (a < b)
  | .gt, a, b => decide (a > b)
  | .ne, a, b => decide (a ≠ b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)
  | .ge, a, b => decide (a ≥ b)

def Cmp.both (c : Cmp) : Bool := c.tag == 133 || c.tag == 161

def Cmp.invert (c : Cmp) : Bool := decide (160 ≤ c.tag)

def Cmp.slots : Cmp → Nat
  | .eq | .ne => 2
  | _ => 1

/-- The second subtraction uses both *original* operand registers. -/
def Cmp.calc (c : Cmp) (tmp a b : Nat) : List Basic :=
  let (x, y) := if c.tag = 60 ∨ c.tag = 162 then (b, a) else (a, b)
  .sub tmp x y :: if c.both then [.sub (tmp+1) y x, .add tmp tmp (tmp+1)] else []

/-- The optional fixed +2 jump is already final, unlike the symbolic
jump that follows the gate. Both offsets are from the current row. -/
def gate (invert : Bool) (tmp : Nat) : List Instr :=
  .bz tmp 2 :: if invert then [.jmp 2] else []

theorem gate_rows (inv : Bool) (tmp : Nat) :
    assemble (gate inv tmp) = [6, tmp, 0, 2] ++ if inv then [7, 0, 2, 0] else [] := by
  cases inv <;> rfl

theorem calc_rows (c : Cmp) (tmp a b : Nat) :
    let (x, y) := if c = .lt ∨ c = .ge then (b, a) else (a, b)
    assemble ((c.calc tmp a b).map Instr.basic) = [2, tmp, x, y] ++
      if c = .eq ∨ c = .ne then [2, tmp+1, y, x, 1, tmp, tmp, tmp+1] else [] := by
  cases c <;> rfl

structure Test (n : Nat) where
  lhs : Expr n true
  cmp : Cmp
  rhs : Expr n true

/-- A label occupies no rows. A jump always occupies one row, even for
an immediately preceding definition or a label at end of input. -/
inductive Cmd (n : Nat) where
  | scalar (l : Line n)
  | label (name : Bytes)
  | jump (name : Bytes)
  | branch (test : Test n) (name : Bytes)

variable {n : Nat}

def Test.holds (a : Test n) (s : State n) : Bool := a.cmp.holds (a.lhs.eval s) (a.rhs.eval s)

def Test.left (a : Test n) : Result := a.lhs.expand n n 0

def Test.right (a : Test n) : Result := a.rhs.expand a.left.next a.left.next 0

def Test.tmp (a : Test n) : Nat := a.right.next

def Test.operands (a : Test n) : List Basic := a.left.code ++ a.right.code

def Test.arith (a : Test n) : List Basic := a.cmp.calc a.tmp a.left.src a.right.src

def Test.fixed (a : Test n) : List Instr :=
  (a.operands ++ a.arith).map Instr.basic ++ gate a.cmp.invert a.tmp

def Test.ok (a : Test n) : Bool :=
  a.left.ok && a.right.ok && a.tmp < 27 && (!a.cmp.both || a.tmp < 26)

def Test.need (a : Test n) : Nat :=
  max (max a.lhs.need (a.lhs.held + a.rhs.need)) (a.lhs.held + a.rhs.held + a.cmp.slots)

def Test.depth (a : Test n) : Nat := max a.lhs.depth a.rhs.depth

theorem Test.tmp_eq (a : Test n) : a.tmp = n + a.lhs.held + a.rhs.held := by
  simp only [tmp, right, left, Expr.next_eq]

theorem Test.ok_iff (a : Test n) (homes : n ≤ 26) :
    a.ok = true ↔ n + a.need ≤ 27 ∧ a.depth ≤ 16 := by
  have pair : (a.left.ok && a.right.ok) = true ↔
      n + max a.lhs.need (a.lhs.held + a.rhs.need) ≤ 27 ∧ a.depth ≤ 16 :=
    (Line.store a.lhs a.rhs).ok_iff homes
  have last (c : Cmp) (k : Nat) : (k < 27 ∧ (!c.both || k < 26) = true) ↔ k + c.slots ≤ 27 := by
    cases c <;> simp [Cmp.both, Cmp.tag, Cmp.slots] <;> omega
  rw [ok, Bool.and_eq_true, Bool.and_eq_true, pair, decide_eq_true_eq, and_assoc,
    last, tmp_eq, need]
  omega

/-- Rows before the possible symbolic jump. -/
def Cmd.fixed : Cmd n → List Instr
  | .scalar l => l.expand.code.map Instr.basic
  | .branch a _ => a.fixed
  | _ => []

def Cmd.binds : Cmd n → Option Bytes
  | .label x => some x
  | _ => none

def Cmd.uses : Cmd n → Option Bytes
  | .jump x | .branch _ x => some x
  | _ => none

def Cmd.width (l : Cmd n) : Nat := l.fixed.length + (if l.uses.isSome then 1 else 0)

def Cmd.ok : Cmd n → Bool
  | .scalar l => l.expand.ok
  | .branch a _ => a.ok
  | _ => true

def Cmd.need : Cmd n → Nat
  | .scalar l => l.need
  | .branch a _ => a.need
  | _ => 0

def Cmd.depth : Cmd n → Nat
  | .scalar l => l.depth
  | .branch a _ => a.depth
  | _ => 0

theorem Cmd.ok_iff (l : Cmd n) (homes : n ≤ 26) :
    l.ok = true ↔ n + l.need ≤ 27 ∧ l.depth ≤ 16 := by
  cases l with
  | scalar l => exact l.ok_iff homes
  | branch a _ => exact a.ok_iff homes
  | _ => simp [ok, need, depth]; omega

/-- Static sizes, not path lengths. In particular the optional skip jump
is present on both edges of an inclusive comparison. -/
def Cmp.rows : Cmp → Nat
  | .lt | .gt => 3
  | .le | .ge => 4
  | .ne => 5
  | .eq => 6

private theorem expr_width {b} (e : Expr n b) (base dest sp : Nat) :
    (e.expand base dest sp).code.length = e.cost.get .instr := by
  induction e generalizing base dest sp with
  | reg | lit => rfl
  | load a ih => simp [Expr.expand, Expr.cost, List.length_append, ih, Cost.add_get]; rfl
  | bin x op y ihx ihy =>
    simp [Expr.expand, Expr.cost, List.length_append, ihx, ihy, Cost.add_get]; rfl

theorem branch_width (a : Test n) (x : Bytes) :
    (Cmd.branch a x).width = a.lhs.cost.get .instr + a.rhs.cost.get .instr + a.cmp.rows := by
  have endRows (c : Cmp) (k i j : Nat) :
      (c.calc k i j).length + (gate c.invert k).length + 1 = c.rows := by cases c <;> rfl
  simp only [Cmd.width, Cmd.fixed, Cmd.uses, Option.isSome_some, ↓reduceIte, Test.fixed,
    Test.arith, Test.operands, List.length_append, List.length_map]
  have hx : a.left.code.length = a.lhs.cost.get .instr := expr_width a.lhs _ _ _
  have hy : a.right.code.length = a.rhs.cost.get .instr := expr_width a.rhs _ _ _
  have := endRows a.cmp a.tmp a.left.src a.right.src
  omega

theorem scalar_width (l : Line n) : (Cmd.scalar l).width = l.cost.get .instr := by
  simp only [Cmd.width, Cmd.fixed, Cmd.uses, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, List.length_map]
  cases l with
  | store a e =>
    simp [Line.expand, Line.cost, List.length_append, expr_width, Cost.add_get]; rfl
  | assign d e =>
    by_cases h : e.held = 0
    · obtain ⟨r, rfl⟩ := e.bare h
      rw [Line.copy]; rfl
    · rw [Line.assign_computed d e h, expr_width, Line.cost, ite_eq_right h]

def size : List (Cmd n) → Nat
  | [] => 0
  | l :: ls => l.width + size ls

theorem size_append (p q : List (Cmd n)) : size (p ++ q) = size p + size q := by
  induction p <;> simp [size, *, Nat.add_assoc]

theorem zero_size (p : List (Cmd n)) : size p = 0 ↔ ∀ l ∈ p, ∃ x, l = .label x := by
  have one (l : Cmd n) : l.width = 0 ↔ ∃ x, l = .label x := by
    cases l with
    | scalar l =>
      have pos : l.expand.code ≠ [] := by
        cases l with
        | assign d e => cases e <;> simp [Line.expand, Expr.expand]
        | store => simp [Line.expand]
      simp [Cmd.width, Cmd.fixed, pos]
    | _ => simp [Cmd.width, Cmd.fixed, Cmd.uses]
  induction p <;> simp [size, *]

end FormLang.Stage2.NamedControl
