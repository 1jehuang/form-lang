import FormLang.Optimal
import FormLang.Tail

/-!
# Run the cost, not the program: trace evaluation and build cost diffs

* `traceCost`: total cost of a program over a recorded workload trace.
* `costDiff`: per-resource signed change between two builds over the same trace,
  exact and noise-free.
* An improvement below gives a diff that is never positive.
* Closed form: a body with state-independent cost `c` repeated `n` times costs
  exactly `n · c` (symbolic scaling).
-/

namespace FormLang
variable {R : Type}

def traceCost (I : Iface R) (P : Prog I.Op I.St) : List I.St → Cost R
  | [] => 0
  | s :: ss => cost I P s + traceCost I P ss

/-- Signed change on resource `r` from build `P` to build `P'`. -/
def costDiff (I : Iface R) (P P' : Prog I.Op I.St) (tr : List I.St) (r : R) : Int :=
  ((traceCost I P' tr).get r : Int) - (traceCost I P tr).get r

theorem costDiff_self (I : Iface R) (P : Prog I.Op I.St) (tr : List I.St) (r : R) :
    costDiff I P P tr r = 0 := by simp [costDiff]

theorem traceCost_mono {I : Iface R} {P P' : Prog I.Op I.St} (h : ∀ s, cost I P' s ≤ cost I P s) :
    ∀ tr, traceCost I P' tr ≤ traceCost I P tr
  | [] => Cost.le_refl _
  | s :: ss => Cost.add_le_add (h s) (traceCost_mono h ss)

/-- A build that is no worse from any state has a non-positive diff on every resource. -/
theorem costDiff_nonpos {I : Iface R} {P P' : Prog I.Op I.St} (h : ∀ s, cost I P' s ≤ cost I P s)
    (tr : List I.St) (r : R) : costDiff I P P' tr r ≤ 0 := by
  have := traceCost_mono h tr r; simp only [costDiff]; omega

/-- Improving a lower layer never increases any program's cost on any trace. -/
theorem traceCost_improves {Op St : Type} {step' step : Op → St → St × Cost R}
    (h : Improves step' step) (P : Prog Op St) :
    ∀ tr, traceCost ⟨Op, St, step'⟩ P tr ≤ traceCost ⟨Op, St, step⟩ P tr
  | [] => Cost.le_refl _
  | s :: ss => Cost.add_le_add (exec_mono h P s).2 (traceCost_improves h P ss)

/-- **Closed form.** State-independent body cost `c` gives `rep n` cost exactly `n · c`. -/
theorem cost_rep_closed {I : Iface R} {p : Prog I.Op I.St} {c : Cost R}
    (h : ∀ s, cost I p s = c) : ∀ n s, cost I (.rep n p) s = nsmul n c
  | 0, _ => Cost.ext (funext fun _ => by simp [cost, exec, iterC, nsmul])
  | n + 1, s => by
    rw [cost_rep_succ, h, cost_rep_closed h n]
    exact Cost.ext (funext fun r => by simp only [Cost.add_get, nsmul, Nat.succ_mul]; omega)

end FormLang
