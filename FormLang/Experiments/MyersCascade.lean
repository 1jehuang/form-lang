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

end FormLang.MyersCascade
