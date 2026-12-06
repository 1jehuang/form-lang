import FormLang.Surface
import FormLang.Tradeoff

namespace FormLang.Tradeoff

/-- Release the fast implementation with its exact cost and a Pareto certificate. -/
def fastNRelease (n : Nat) : Fn Store .pareto where
  toFnEvidence := {
    body := fastN n
    spec := spec n
    costFn := fun _ => nsmul n (c 1 2)
    lowerBound := fun _ => 0
    spec_ok := (fastN_pareto n).1
    cost_exact := fastN_cost n
    lb_valid := fun _ _ _ _ => Nat.zero_le _ }
  certificate := fastN_pareto n

/-- At one item the correct lean implementation uses one memory unit, not two. -/
theorem fastN_one_not_optimal : ¬ Optimal Store (spec 1) (fastN 1) := by
  intro h
  have hm : 2 ≤ 1 := h.2 (leanN 1) (leanN_pareto 1).1 0 .mem
  exact (by decide : ¬ 2 ≤ 1) hm

end FormLang.Tradeoff
