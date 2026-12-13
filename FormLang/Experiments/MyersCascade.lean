import Std.Tactic.BVDecide

namespace FormLang.MyersCascade

/-- The carry-out mask shifted within one AVX2 lane equals the carry-in
mask. Both the shift and the addition discard overflow past bit 63. -/
theorem shifted_carry (P E : BitVec 64) :
    let U := P &&& E
    let S := P + U
    ((U ||| (~~~S &&& P)) <<< 1) = (S ^^^ (P ^^^ U)) := by
  bv_decide

/-- The propagate mask can be computed independently of the sum. -/
theorem xor_mask (P E : BitVec 64) :
    let U := P &&& E
    P ^^^ U = P &&& ~~~E := by
  bv_decide

/-- Match the actual doubling instruction and argument order at every
    lane width used by the benchmark. -/
def finalMask (n : Nat) (P E : BitVec n) : Prop :=
  let U := P &&& E
  let S := P + U
  let B := U ||| (~~~S &&& P)
  B + B = (~~~E &&& P) ^^^ S

theorem final16 (P E : BitVec 16) : finalMask 16 P E := by unfold finalMask; bv_decide
theorem final32 (P E : BitVec 32) : finalMask 32 P E := by unfold finalMask; bv_decide
theorem final64 (P E : BitVec 64) : finalMask 64 P E := by unfold finalMask; bv_decide

end FormLang.MyersCascade
