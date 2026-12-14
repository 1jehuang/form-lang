import FormLang.Experiments.Utf8Lane

namespace FormLang.Utf8.Lookup
open FormLang.Utf8Min

-- GF2P8AFFINEQB, immediate zero: output bit i is the parity of input
-- bits selected by matrix byte 7-i. No claim about the native decoder.
def matrix : BitVec 64 := 0x1020408000000000

def parity8 (x : BitVec 8) : BitVec 1 :=
  let y := x ^^^ (x >>> 4)
  let z := y ^^^ (y >>> 2)
  (z ^^^ (z >>> 1)).truncate 1

def row (x : BitVec 8) (i : Nat) := parity8 (x &&& matrix.extractLsb' (8*i) 8)

def high (x : BitVec 8) :=
  row x 0 ++ row x 1 ++ row x 2 ++ row x 3 ++ row x 4 ++ row x 5 ++ row x 6 ++ row x 7

theorem high_eq (x : BitVec 8) : high x = x >>> 4 := by
  unfold high row parity8 matrix
  bv_decide

-- VPAVGB(r,15) rounds upwards, so bit seven switches at exactly 240.
def average (r : BitVec 8) : BitVec 8 :=
  (((r.zeroExtend 9 + 15 + 1) >>> 1) : BitVec 9).truncate 8

theorem average_eq (q r : BitVec 8) :
    ((sat q 96 ||| average r) &&& 128) = ((sat q 96 ||| sat r 112) &&& 128) := by
  unfold sat average
  bv_decide

theorem optimized_lane (p q r c acc : BitVec 8) :
    reduce (fetch prevHi ((high p).truncate 4)) (fetch prevLo (p.truncate 4))
      (fetch currHi ((high c).truncate 4)) ((sat q 96 ||| average r) &&& 128) acc =
    acc ||| (flags p c ^^^ ((sat q 96 ||| sat r 112) &&& 128)) := by
  have nib (x : BitVec 8) : (high x).truncate 4 = x.extractLsb' 4 4 := by
    rw [high_eq]; bv_decide
  rw [nib, nib, average_eq]; rfl

end FormLang.Utf8.Lookup
