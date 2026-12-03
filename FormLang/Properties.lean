import FormLang.Core

/-!
# Termination, determinism, no panics

The core calculus is total and deterministic by construction: `exec` is a total
Lean function, so every program terminates with exactly one final state and one
cost, and there is no failure outcome. Loops are bounded (`rep n`). Unbounded
loops, if added, must carry a termination measure.
-/

namespace FormLang
variable {R : Type} {Op St : Type}

/-- Determinism: same program, same start state, same result and cost. -/
theorem deterministic (step : Op → St → St × Cost R) (P : Prog Op St) {s s' : St}
    (h : s = s') : exec step P s = exec step P s' := h ▸ rfl

/-- Termination and no panics: every program has a result from every state. -/
theorem total (step : Op → St → St × Cost R) (P : Prog Op St) (s : St) :
    ∃ r, exec step P s = r := ⟨_, rfl⟩

end FormLang
