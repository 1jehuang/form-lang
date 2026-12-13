import Std.Tactic.BVDecide

/-! Certificate for the two `c | ~(a | b)` sites in Levenshtein.stepBlock.
Each bit position is independent. Rows 0..7 encode all assignments with
index a + 2*b + 4*c. No invariants on the surrounding Myers state assumed. -/
namespace FormLang.MyersOpt

abbrev Table := BitVec 8

def gate {n} (op : BitVec 2) (x y : BitVec n) :=
  if op == 0 then x &&& y else if op == 1 then x ||| y
  else if op == 2 then x ^^^ y else ~~~x &&& y

def input (i : BitVec 3) (tmp : Table) :=
  if i == 0 then 0xaa else if i == 1 then 0xcc else if i == 2 then 0xf0
  else if i == 3 then 0xff else if i == 4 then 0 else tmp

def spec {n} (a b c : BitVec n) := c ||| ~~~(a ||| b)

/-- All straight-line programs of two gates, with both operand orders,
free constants and unrestricted reuse of the first result. OR with zero
can pad shorter programs. Failure on these eight rows excludes a solution
on arbitrary vectors (even just one fixed bit position). -/
theorem no_two (p q : BitVec 2) (i j k l : BitVec 3) :
    let t := gate p (input i 0) (input j 0)
    gate q (input k t) (input l t) ≠ spec 0xaa 0xcc (0xf0 : Table) := by
  unfold gate input spec
  bv_decide

/-- Both VPXOR x,ones and VPANDN x,ones compute NOT. In search.py
    order, the four rows below each use these two alternatives. -/
theorem witnesses (a b c : BitVec 256) (op : BitVec 2) (h : op = 2 ∨ op = 3) :
    let inv := fun x => gate op x (BitVec.allOnes 256)
    gate 1 (inv (gate 1 a b)) c = spec a b c ∧
    inv (gate 3 c (gate 1 a b)) = spec a b c ∧
    gate 1 (gate 3 b (inv a)) c = spec a b c ∧
    gate 1 (gate 3 a (inv b)) c = spec a b c := by
  unfold gate spec
  cases h <;> subst op <;> bv_decide

end FormLang.MyersOpt
