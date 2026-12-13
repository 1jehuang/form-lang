import Std.Tactic.BVDecide

/-! Single-lane instruction-count certificate for the Xh expression of
Levenshtein.stepBlock. Independent of GPU code, pruning and test widths. -/
namespace FormLang.MyersXh

abbrev Lane := BitVec 64
abbrev Op := BitVec 3
abbrev Src := BitVec 2

def xh (e p : Lane) := (((e &&& p) + p) ^^^ p) ||| e

def gate (op : Op) (a b : Lane) :=
  if op == 0 then a &&& b else if op == 1 then a ||| b else
  if op == 2 then a ^^^ b else if op == 3 then ~~~a &&& b else
  if op == 4 then a + b else a - b

def pick (e p t u : Lane) (s : Src) :=
  if s == 0 then e else if s == 1 then p else if s == 2 then t else u

/-- All earlier results reusable. Unavailable indices alias e. Shorter
programs can pad with OR of the same operand with itself. -/
def three (a b c : Op) (i j k l m n : Src) (e p : Lane) :=
  let r := pick e p e e
  let t := gate a (r i) (r j)
  let s := pick e p t e
  let u := gate b (s k) (s l)
  let v := pick e p t u
  gate c (v m) (v n)

theorem no_three (a b c : Op) (i j k l m n : Src) :
    ¬ ∀ e p, three a b c i j k l m n e p = xh e p := by
  intro h
  -- This pair alone separates the target from all shorter programs.
  have bad := congrArg (BitVec.setWidth 10) (h 305 83)
  clear h
  unfold three pick gate xh at *
  bv_decide

/-- AND, ADD, XOR, OR in the emitted operand order. -/
theorem four (e p : Lane) :
    gate 1 (gate 2 (gate 4 (gate 0 e p) p) p) e = xh e p := by rfl

end FormLang.MyersXh
