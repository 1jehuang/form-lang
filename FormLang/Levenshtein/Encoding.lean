import Std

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

/-- The reverse three-gate transfer equals the standard Myers bit
    specification on exactly the three permitted horizontal encodings. -/
theorem reverse_bit (a b x : Bool) (valid : (b && a) = b) :
    backward a b x = (x && !a, !(x || !a) || b) := by
  cases a <;> cases b <;> cases x <;> first | rfl | contradiction

end FormLang.MyersEncoding
