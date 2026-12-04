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
| `Pareto.lean` | Instance optimality, Pareto optimality (transfers down layers), optimality within a design class, optimality conditional on a ledgered conjecture |
| `Tail.lean` | Proven worst case per path, tail bounds over weighted distributions (a p99 is a theorem), sensitivity (no cliffs) |
| `Failure.lean` | Failures as specified outcomes; `exec_allowed`: no unspecified failure in any program; out-of-memory as an outcome, budgets never exceeded |
| `Security.lean` | `post_indep_cost`: safety never depends on the cost model; `ct_exec`: constant time; tenant work bounds; owned vs shared memory never double counted |
| `OnlineOpt.lean` | Best-possible online via adversary bounds; optimal under a recorded workload model (ledgered); ski rental: break-even is 2-competitive and no deterministic policy beats it |
| `Concurrency.lean` | Deadlock freedom, ranked progress: every schedule finishes within a bound (no livelock, starvation, unbounded waits); per-request progress for servers that run forever; two-thread lock example |
| `Diff.lean` | Cost over recorded traces, exact build cost diffs, improvements give non-positive diffs, closed-form scaling |
| `Erasure.lean` | Ghost state erased with exactly unchanged behaviour and cost; proven invariants remove runtime checks |
| `Separation.lean` | Heaps, footprints, locality; frame rule including exact cost |
| `Chain.lean` | Properties such as tenant isolation survive every refinement step down to the machine; one ledgered machine theorem |
| `Surface.lean` | `fn ... ensures ... cost` contracts with lower bound and gap, effects in signatures, enforced budgets, packages, versions checked by proof |
| `Lemmas.lean` | Generic lower-bound lemmas: zero use of a resource preserves what only that resource can change; additive resource dominance |
| `ISA.lean` | Formal RISC-V subset (li, addi, ld, sd, sfence.vma) with registers, memory, page table in memory, TLB, and per-resource costs |
| `Snapshot.lean` | The spec's `snapshot` on the ISA: meets spec, exact cost (4 insns, 1 line, 0 loads, 1 PT write, 1 flush, independent of workspace size), lower bound over all machine programs, optimal on flushes, PT writes, lines, loads; gap is 2 instructions; VM layer with exact caller costs |

| `Boundary.lean` | Boundary glue as explicit cost: `withGlue` (crossings cost exactly their declared price), `fused_exact` (fused boundaries add zero), `fused_le_called` (merging never worse); compiler passes proven no worse, `shipped_spec`/`shipped_exact`/`shipped_optimal`: shipped code costs at most (exactly, with exact passes) the stated source cost and stays optimal; call/ret example || `Tradeoff.lean` | Trade-offs across layers: a layer exposing a speed/memory knob is cost-complete and Pareto optimality transfers to the machine; hiding the knob breaks cost-completeness, the program looks optimal at its layer but provably is not on the machine, and the price of hiding is an exact gap |
| `Isa.lean` | Small ISA (registers, memory, loads, stores, branches, relative jumps) with exact per-instruction costs; linking (`Steps.shift`) and determinism (`Steps.det`) |
| `Compiler.lean` | Source language (basic ops, seq, `ifz`, `while`, `asm`) with a cost semantics that charges control flow; `compile_correct`: compiled code has the same final state and exactly the same cost vector, anywhere in any image; source determinism; separate compilation (`link`) |
| `Design.lean` | Progress (no stuck states); no free lunch; `language_complete`: every machine program is expressible at identical cost; `optimal_on_isa`: optimal in the language ⇒ optimal against all machine code; certified checkers (store-freedom); certified rewrites (dead-store elimination, congruence) |

Not in scope of a Lean formalization (tooling or hardware work): the Rust-like surface syntax and compiler, a full x86/RISC-V ISA model (the small ISA here is the stand-in; its faithfulness is a ledger entry), independent certificate re-checkers, and hardware calibration in CI.

Build: `lake build`. Audit: `lake env lean Audit.lean`.
