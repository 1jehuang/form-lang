import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (reset)

/-- Number the instructions from the caller's first pointer load, not
from the backend entry. The first staging store retires at tick 20. -/
def Change (k : Nat) (x y : XSt) := ∀ i, i < 256 →
  y.m.mem (address i) = if k + 1 = 20 + 11*i then 0 else x.m.mem (address i)

/-- A backend segment with its absolute clock and the staging effect
of every retired instruction. Does not assume completion. -/
inductive Slice : Nat → Int → XSt → Int → XSt → Nat → Prop where
  | nil {k p x} : Slice k p x p x 0
  | cons {k p x i r q y n} : fetchX reset p = some i → next i p x = some r →
      Change k x (exec1 i x) → Slice (k+1) r (exec1 i x) q y n → Slice k p x q y (n+1)

variable {k n m : Nat} {p q r : Int} {x y z : XSt}

theorem quiet (same : y.m.mem = x.m.mem) (off : ∀ i, i < 256 → k+1 ≠ 20+11*i) :
    Change k x y := by
  intro i hi
  rw [same,ite_eq_right (off i hi)]

theorem Slice.join (a : Slice k p x q y n) (b : Slice (k+n) q y r z m) :
    Slice k p x r z (n+m) := by
  induction a with
  | nil => rw [Nat.zero_add]; exact b
  | @cons k p x i v q y n f go h _ ih =>
    rw [Nat.succ_add]
    exact .cons f go h (ih (by rw [show k+1+n = k+(n+1) by omega]; exact b))

/-- State at the head of iteration i. Registers are physical register
numbers in the lowered reset. The tail contains one final TEST/JZ pair. -/
structure Cursor (x : XSt) (i : Nat) : Prop where
  gp : x.r 15 = 0
  one : x.r 0 = 1
  zero : x.r 10 = 0
  ptr : x.r 3 = 0x11b900/8 + i
  left : x.r 11 = 256-i
  hot : ∀ j, j < 256 → Hit x.m (address j) true
  pop : ∀ j, j < 6 → Hit x.m (x.r RSP + 8*j) false

#print axioms quiet
#print axioms Slice.join

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
