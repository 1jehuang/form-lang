import Std.Tactic.BVDecide

/-! Nine equal-length words. One block call uses up to four patterns and
up to four text streams, charging one vector sweep per text. A pair is
covered in either orientation. Allow wasted lanes and repeated pairs. -/
namespace FormLang.MyersCover

abbrev Mask := BitVec 9

def count (x : Mask) : BitVec 4 :=
  (x.extractLsb' 0 1).zeroExtend 4 + (x.extractLsb' 1 1).zeroExtend 4 +
  (x.extractLsb' 2 1).zeroExtend 4 + (x.extractLsb' 3 1).zeroExtend 4 +
  (x.extractLsb' 4 1).zeroExtend 4 + (x.extractLsb' 5 1).zeroExtend 4 +
  (x.extractLsb' 6 1).zeroExtend 4 + (x.extractLsb' 7 1).zeroExtend 4 +
  (x.extractLsb' 8 1).zeroExtend 4

def near (i : Nat) (p t : Mask) :=
  (if p.getLsbD i then t else 0) ||| (if t.getLsbD i then p else 0)

def covers (a b c x y z : Mask) (i : Nat) :=
  (near i a x ||| near i b y ||| near i c z ||| (1 <<< i : Mask)) = 511

def complete (a b c x y z : Mask) :=
  let ok := covers a b c x y z
  ok 0 ∧ ok 1 ∧ ok 2 ∧ ok 3 ∧ ok 4 ∧ ok 5 ∧ ok 6 ∧ ok 7 ∧ ok 8

-- If any call has fewer than four texts, put that call first, exchange
-- patterns and texts in it, and extend its (now pattern) mask to three.
-- Rename its three words to 0..2. Other masks remain arbitrary.
-- The finite SAT check costs a few seconds. It ranges over 45 input bits,
-- not just the profiles selected by the C++ planner.
set_option maxHeartbeats 4000000 in
theorem no_short_call (b c x y z : Mask) (hb : count b ≤ 4) (hc : count c ≤ 4)
    (hx : count x ≤ 4) (hy : count y ≤ 4) (hz : count z ≤ 4)
    (h : complete 7 b c x y z) : False := by
  unfold complete covers near at h
  unfold count at *
  bv_decide (config := {timeout := 40})

/-- Four patterns 0..3 against 1..4 and 5..8, then 4..7 against 5..8. -/
theorem triangular : complete 15 15 240 30 480 480 := by
  unfold complete covers near
  decide

/-- Stamp the upper triangle in row-major order, ignoring diagonal entries.
The pattern offsets are logical lanes: their physical order rotates. -/
def ring (streams : Nat) : Nat × Nat := Id.run do
  let n := 8*streams + 1
  let mut seen := 0
  let mut sweeps := 0
  for step in [:n] do
    for t in [:streams] do
      let j := (step*streams + 3*streams + 1+t) % n
      sweeps := sweeps + 1
      for k in [:4] do
        let i := (step*streams + k*streams) % n
        let row := max i j
        if i != j then
          seen := seen ||| (1 <<< (row*(row-1)/2 + min i j))
  return (seen, sweeps)

/-- Each sweep can produce at most four distinct pair answers. -/
theorem capacity (pairs sweeps : Nat) (cover : pairs ≤ 4*sweeps) :
    (pairs+3)/4 ≤ sweeps := by omega

set_option maxRecDepth 8192 in
theorem ring9 : ring 1 = (2^36 - 1, 9) := by decide +kernel

set_option maxRecDepth 8192 in
theorem ring25 : ring 3 = (2^300 - 1, 75) := by decide +kernel

set_option maxRecDepth 8192 in
theorem ring33 : ring 4 = (2^528 - 1, 132) := by decide +kernel

end FormLang.MyersCover
