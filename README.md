# form-lang

Lean 4 formal core of the proof language described at https://jcode.sh/proof-language.

Proven so far (no `sorry`, no custom axioms; see `Audit.lean`):

| File | Result |
|---|---|
| `Cost.lean` | Resource vectors: pointwise sum and order over any resource type |
| `Core.lean` | Core calculus with exact state-threaded cost `step : Op → St → St × Cost R`; `cost_seq`: costs compose exactly |
| `Refine.lean` | Layers (`Impl`) with exact cost refinement; `compile_sim`: compiled programs cost exactly what the upper model says; `Impl.comp`: layers stack |
| `Optimal.lean` | `Optimal`, cost-complete (ε = 0) interfaces; `optimal_transfer`, `Complete.comp`, `optimal_on_machine`; `exec_mono`, `bound_preserved`: improvements below never break bounds above |
| `Stack.lean` | `Tower`: stacks of any depth; `Tower.optimal_on_machine`, `Tower.cost_on_machine` |
| `Gap.lean` | `LowerBound`, `WithinGap`; `optimal_of_gap_zero`; lower bounds and gaps transfer down through layers |
| `Tactics.lean` | `complete_of_ops` (per-operation ε = 0 check); `potential_bound` (generic lower-bound technique) |
| `Ledger.lean` | Assumption ledger, ledgered `Claim`s, foreign `Contract`s whose exactness is an assumption |
| `Example.lean` | Bulk copy: exact cost, lower bound over all programs, optimal at its layer and on the machine, zero assumptions |
| `Footprint.lean` | Peak and retained memory; `peak_covers`, `peak_seq_le` (budgets compose), `no_leak` |
| `Calibrate.lean` | Counts to time/energy via measured unit costs; linear, monotone, `time_compile` |
| `Online.lean` | Competitive ratios; optimal ⇒ 1-competitive; ratios transfer down layers |
| `Interference.lean` | Interference as an explicit stream; worst case over all streams; `isolated_cost` |
| `Properties.lean` | Termination, determinism, no failure outcome in the core |

Build: `lake build`. Audit: `lake env lean Audit.lean`.
