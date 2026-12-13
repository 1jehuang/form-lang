import Std.Tactic.BVDecide

namespace FormLang.MyersJoint

/-- Factor both horizontal masks around a shared sum. All four inputs are
    independent, so the Boolean step does not depend on the addition width
    or on an invariant about carry bits. -/
theorem horizontal (eq pv mv s : BitVec 256) :
    let xh := (s ^^^ pv) ||| eq
    (mv ||| ~~~(pv ||| xh), pv &&& xh) =
    (mv ||| (~~~s &&& ~~~(pv ||| eq)), (~~~s &&& pv) ||| (eq &&& pv)) := by
  apply Prod.ext <;> simp only <;> bv_decide

end FormLang.MyersJoint
