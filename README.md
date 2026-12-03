# form-lang

Lean 4 formal core of the proof language described at https://jcode.sh/proof-language.

Proven so far (no `sorry`, no custom axioms; see `Audit.lean`):

| File | Result |
|---|---|
| `Cost.lean` | Resource vectors: pointwise sum and order over any resource type |
| `Core.lean` | Core calculus with exact state-threaded cost `step : Op → St → St × Cost R`; `cost_seq`: costs compose exactly |
| `Refine.lean` | Layers (`Impl`) with exact cost refinement; `compile_sim`: compiled programs cost exactly what the upper model says; `Impl.comp`: layers stack |
| `Optimal.lean` | `Optimal`, cost-complete (ε = 0) interfaces; `optimal_transfer`, `Complete.comp`, `optimal_on_machine`; `exec_mono`, `bound_preserved`: improvements below never break bounds above |

Build: `lake build`. Audit: `lake env lean Audit.lean`.
