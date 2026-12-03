import FormLang.Optimal

/-!
# Lower bounds and the gap to optimal

A lower bound for a specification at a layer bounds the cost of *every* program
meeting it. A program's gap is the difference between its exact cost and the
bound. Gap zero is a proof of optimality. Lower bounds proven at a cost-complete
layer remain lower bounds on the layer below, so a shared library of lower
bounds stays valid all the way down.
-/

namespace FormLang
variable {R : Type}

def LowerBound (I : Iface R) (spec : I.St → I.St → Prop) (lb : I.St → Cost R) : Prop :=
  ∀ Q, Meets I spec Q → ∀ s, lb s ≤ cost I Q s

/-- `P` is within `gap` of the bound `lb`. -/
def WithinGap (I : Iface R) (P : Prog I.Op I.St) (lb gap : I.St → Cost R) : Prop :=
  ∀ s, cost I P s ≤ lb s + gap s

/-- Gap zero against a valid lower bound is optimality. -/
theorem optimal_of_gap_zero {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    {lb : I.St → Cost R} (hlb : LowerBound I spec lb) (hP : Meets I spec P)
    (hg : WithinGap I P lb (fun _ => 0)) : Optimal I spec P := by
  refine ⟨hP, fun Q hQ s => ?_⟩
  have := hg s; rw [Cost.add_zero] at this
  exact Cost.le_trans this (hlb Q hQ s)

/-- An optimal program's cost is itself the tightest lower bound. -/
theorem lowerBound_of_optimal {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    (hP : Optimal I spec P) : LowerBound I spec (cost I P) := hP.2

/-- The true gap is never more than the measured gap against any valid bound:
for every competitor `Q`, `cost P ≤ cost Q + gap`. -/
theorem gap_vs_any {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    {lb gap : I.St → Cost R} (hlb : LowerBound I spec lb) (hg : WithinGap I P lb gap) :
    ∀ Q, Meets I spec Q → ∀ s, cost I P s ≤ cost I Q s + gap s :=
  fun Q hQ s => Cost.le_trans (hg s) (Cost.add_le_add (hlb Q hQ s) (Cost.le_refl _))

namespace Impl
variable {I L : Iface R}

/-- **Lower bounds transfer down** through a cost-complete layer. -/
theorem lowerBound_transfer (A : Impl I L) (hc : A.Complete) {spec : I.St → I.St → Prop}
    {lb : I.St → Cost R} (hlb : LowerBound I spec lb) :
    LowerBound L (A.pull spec) (fun t => lb (A.abs t)) := by
  intro Q hQ t
  obtain ⟨Q', hQ'⟩ := hc.2 Q
  have meets : Meets I spec Q' := by
    intro s
    obtain ⟨t0, rfl⟩ := hc.1 s
    have h := hQ t0
    simp only [pull] at h
    rw [(hQ' t0).1] at h
    exact h
  exact Cost.le_trans (hlb Q' meets _) (hQ' t).2

/-- Gaps transfer down unchanged: compilation adds zero overhead. -/
theorem gap_transfer (A : Impl I L) {P : Prog I.Op I.St} {lb gap : I.St → Cost R}
    (hg : WithinGap I P lb gap) :
    WithinGap L (A.compile P) (fun t => lb (A.abs t)) (fun t => gap (A.abs t)) := by
  intro t; rw [A.cost_compile]; exact hg _

end Impl
end FormLang
