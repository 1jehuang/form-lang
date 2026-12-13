import Std.Tactic.BVDecide

namespace FormLang.MyersEncoding

/-- Unit-cost edit cell relative to its northwest corner. `v` is the top
edge difference, `h` the left edge difference, `e` equality. -/
def cell (v h : Int) (e : Bool) : Int := min (v+1) (min (h+1) (if e then 0 else 1))

-- Vertical encoding of -1,0,1 is 01,00,10. Horizontal is 11,01,00.
def vertical (x : Int) := (decide (x = -1), decide (x = 1))
def horizontal (x : Int) := (decide (x ≠ 1), decide (x = -1))

def forward (m p x : Bool) := ((!m && (p || x)), p && x)
def backward (a b x : Bool) := ((!a && x), !(!b && x) && a)

theorem transition (v h : Int) (e : Bool) (hv : -1 ≤ v ∧ v ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1) :
    let z := cell v h e
    horizontal (z-v) = forward (vertical v).1 (vertical v).2 (e || (horizontal h).2) ∧
    vertical (z-h) = backward (horizontal h).1 (horizontal h).2 (e || (vertical v).1) ∧
    (-1 ≤ z-v ∧ z-v ≤ 1) ∧ (-1 ≤ z-h ∧ z-h ≤ 1) := by
  have a : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  have b : h = -1 ∨ h = 0 ∨ h = 1 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> cases e <;> decide

/-- The register rewrite for the horizontal block complements PH, leaves
MH intact. S is arbitrary, covering every lane width and incoming carry. -/
theorem packed (p m e s : BitVec 256) :
    let x := (s ^^^ p) ||| e
    (~~~m &&& (p ||| e ||| s), (e &&& p) ||| (~~~s &&& p)) =
    (~~~(m ||| ~~~(p ||| x)), p &&& x) := by
  apply Prod.ext <;> simp only <;> bv_decide

/-- Complemented horizontal carry injection: use 0 rather than 1 in the
first block. The remaining bits are shifted independently per lane. -/
theorem inject (p c : BitVec 64) (hc : c = 0 ∨ c = 1) :
    ((~~~p + ~~~p) ||| (c ^^^ 1)) = ~~~((p+p) ||| c) := by
  bv_decide

/-- Six rows ordered by (-1,0,1) and merged match bit (0,1). Each input
column of an injective two-bit code is one of the six nonconstant subsets
of the three states. The target state indices are [2,2,2,1,1,0]. -/
abbrev T := BitVec 6

def input (i : BitVec 4) (tmp : T) : T :=
  if i == 0 then 3 else if i == 1 then 12 else if i == 2 then 48 else
  if i == 3 then 60 else if i == 4 then 51 else if i == 5 then 15 else
  if i == 6 then 42 else if i == 7 then 63 else if i == 8 then tmp else 0

def target (a : T) := a = 7 ∨ a = 56 ∨ a = 24 ∨ a = 39 ∨ a = 32 ∨ a = 31

def gate (op : BitVec 2) (a b : T) :=
  if op == 0 then a &&& b else if op == 1 then a ||| b else
  if op == 2 then a ^^^ b else ~~~a &&& b

theorem not_free (i : BitVec 4) : ¬ target (input i 0) := by
  unfold target input
  bv_decide

/-- Even with *all six* input columns free (more than the search allows),
two gates cannot produce two independent target columns. -/
theorem no_two (op q : BitVec 2) (i j k l : BitVec 4) :
    let a := gate op (input i 0) (input j 0)
    let b := gate q (input k a) (input l a)
    ¬ (target a ∧ target b ∧ a ≠ b ∧ a ≠ ~~~b) := by
  unfold gate input target
  bv_decide

end FormLang.MyersEncoding
