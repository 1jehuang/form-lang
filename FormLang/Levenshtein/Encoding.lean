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

/-- For each input column, its target is the same encoding applied to
    the new state. Index 0 denotes the singleton -1, 1 denotes 0, 2 denotes
    +1, and 3..5 their complements. -/
def sameTarget (i : BitVec 4) : T :=
  if i == 0 then 32 else if i == 1 then 24 else if i == 2 then 7 else
  if i == 3 then 31 else if i == 4 then 39 else 56

def source (i : BitVec 3) (a b u v : T) :=
  if i == 0 then a else if i == 1 then b else if i == 2 then 42 else
  if i == 3 then 63 else if i == 4 then u else if i == 5 then v else 0

/-- Reusing the same encoding costs at least four gates per transfer. -/
theorem no_symmetric_three (x y : BitVec 4) (hx : x < 6) (hy : y < 6)
    (diff : x ≠ y) (independent : input x 0 ≠ ~~~(input y 0))
    (p q r : BitVec 2) (i j k l m n : BitVec 3) :
    let f := fun i => source i (input x 0) (input y 0)
    let u := gate p (f i 0 0) (f j 0 0)
    let v := gate q (f k u 0) (f l u 0)
    let w := gate r (f m u v) (f n u v)
    let found := fun a => a = u ∨ a = v ∨ a = w
    ¬ (found (sameTarget x) ∧ found (sameTarget y)) := by
  unfold gate source input sameTarget at *
  bv_decide

/-- Truth-table witnesses: one-hot code in both directions, then the two
    directions of the asymmetric cycle. The merged bit is 0b101010. -/
theorem witnesses :
    let m : T := 3
    let p : T := 48
    let x : T := 42
    let a : T := 15
    let b : T := 3
    (gate 0 p x = 32 ∧ gate 1 m (gate 3 p (gate 2 x 63)) = 7) ∧
    (gate 3 m (gate 1 p x) = 56 ∧ gate 0 p x = 32) ∧
    (gate 3 a x = 32 ∧ gate 3 (gate 3 b x) a = 7) := by decide

/-- Horizontal zero or negative is represented by the first bit. The
    second bit implies the first; this invariant makes the final ANDNOT legal. -/
theorem verticalPacked (a b x : BitVec 256) (valid : b &&& a = b) :
    (~~~a &&& x, ~~~(~~~b &&& x) &&& a) =
    (x &&& ~~~a, ~~~(x ||| ~~~a) ||| b) := by
  apply Prod.ext <;> simp only <;> bv_decide

/-- Starting with disjoint Pv and Mv, the horizontal output encodes a
    valid delta, and the vertical update restores disjoint vertical masks. -/
theorem invariant (p m e s a b x : BitVec 256) (disjoint : p &&& m = 0)
    (valid : b &&& a = b) :
    let lo := ~~~m &&& (p ||| e ||| s)
    let hi := (e &&& p) ||| (~~~s &&& p)
    hi &&& lo = hi ∧ ((~~~a &&& x) &&& (~~~(~~~b &&& x) &&& a)) = 0 := by
  bv_decide

theorem inject32 (p c : BitVec 32) (hc : c = 0 ∨ c = 1) :
    ((~~~p + ~~~p) ||| (c ^^^ 1)) = ~~~((p+p) ||| c) := by bv_decide

theorem inject16 (p c : BitVec 16) (hc : c = 0 ∨ c = 1) :
    ((~~~p + ~~~p) ||| (c ^^^ 1)) = ~~~((p+p) ||| c) := by bv_decide

end FormLang.MyersEncoding
