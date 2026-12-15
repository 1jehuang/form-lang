# Resource proofs in native Form

Run these independent proof roots from the repository root. Each invocation
checks its sibling imports and the root, not a combined source file.

```sh
for root in Footprint Calibrate Erasure Separation Tactics TacticsComplete \
            Example Tail Online Diff OnlineOpt Boundary BoundaryExample Tradeoff
do
  ./form --check "FormLang/$root.form" || exit 1
done
```

All 14 roots checked. At verification the largest individual source in these
closures was `Optimal.form` (24,060 bytes). The largest unique source closure
was `Example.form` (171,521 bytes), followed by `Boundary.form` (116,446)
and `Tradeoff.form` (113,676). The [host](FORM-HOST.md) limits are 128 KiB
per file and 768 KiB per ordinary check closure. Source size is not the only
limit: the kernel also meters normalization across the closure.

These are explicit terms checked by `./form`. The `.lean` files specify the
reference results, not imported proofs. For the shared `Core` encodings,
`Optimal`, `Complete`, `Tower` and `ObsLE`, see [FORM-MATH](FORM-MATH.md).
In particular, `Prog`, `Bool` and `Count` are folds. Structural proofs use
`Built`, `FoldRel`, `IsBool` and `IsCount` where indicated. This does not
postulate induction for arbitrary functions of those types. Observations
of a small charge carrier `C` are natural counters. `Counts`, `ReadsAdd`
and the zero law express the required representation facts. No theorem
converts a chosen observation into measured hardware behavior.

## State, meters and local reasoning

| Root | Result and hypotheses |
| --- | --- |
| `Footprint` | `peak` executes at a proposed budget. `PeakAt` says that a budget succeeds exactly when it bounds the peak. `peak_unique`, `peak_max` and `peak_seq` characterize the maximum, using the actual intermediate state. Skip and zero repetitions account for the current usage. `peak_covers` constructs a peak for every `Built` program, agrees with `exec` on the final state, and covers initial and final usage given per-op coverage. `no_leak` separately lifts preservation of usage, not a claim of zero temporary space. |
| `Calibrate` | `timeL` folds a finite resource list with natural unit prices. Duplicates contribute repeatedly. `timeL_additive`, `timeL_add`, `timeL_mono`, `time_add` and `time_mono` prove the laws for vectors and observed charges. `time_compile` uses exact compilation of each operation to preserve calibrated time. It does not fit the prices. |
| `Erasure` | `lift` makes guards read the real projection only. `erase` turns ghost operations into skip. `erase_sim` proves equality of the real post-state and raw charge using the first projection law and generated tags. `ghost_update` and `ghost_preserved` use the second projection. `remove_check` requires an invariant at entry and a state-preserving check of fixed charge `k` there. It proves `before = k + after` on charges and equal post-states, not unconditional removal. |
| `Separation` | `Local` restricts writes and requires agreement on the footprint to determine both the new footprint and the full charge. `FpBranches` checks guards structurally, including both arms. `exec_local` and `frame` lift these facts to generated programs on total heaps, preserving the outside and matching inside results and charges. |
| `Tactics`, `TacticsComplete` | `potential_charges` and `potential_bound` lift a primitive progress inequality through all constructors. `potential_lower` cancels the initial potential for a prescribed increase. `back_compile` constructs one reverse translation of a lower program. `complete_of_ops` uses both inverse equations for the state representation, order laws and per-op reverse simulation to establish completeness for an arbitrary decoded family of generated lower rivals. The matching program is chosen before its input. |

## Bulk copy: optimal at both levels

`ExampleCount` models the word/syscall machine with a state observation
`phi`, separate copy and syscall counters, and charges `(1,0)` and `(0,1)`.
`CopyUnits` states the successor and unit-vector equations. `word_copies`
and `machine_potential` derive the opcode facts. `copy_lower_bound` proves
that *any* generated rival increasing `phi` by `d` must pay at least `d`
copies. The other lower bound is zero syscalls.

`Example` reuses the option fold of `Erasure` for opcode tags. Here the extra
constructor is a block macro, not a ghost. `block_exact`, `copyBlocks_exact`,
`copyBlocks_meets` and `copyBlocks_optimal` work for any generated width `w`.
The observed increase and charges are `n*w` and `(n*w,0)` respectively.
`block8_exact` specializes to eight words. The order compares both counters
independently, not their weighted sum.

`ExampleStack` embeds a lower rival by renaming its opcodes and preserving
its guards. `bulk_complete` covers the restricted interpreter even for open
folds. `bulk_exact` and `bulk_stack` build the actual extension over the base
tower. `generated_on_machine` uses its flattened simulation. `generated_restore`
then switches both the chosen program and each rival back to the original
machine interpreter. `copyWidth_transfer` combines this construction with
`copyBlocks_optimal`. `copyBlocks_optimal_on_machine` fixes the width to eight
and instantiates `machineOps`, proving the opcode obligations from the
representation laws rather than taking a potential or an optimality premise.

`GeneratedOptimal` includes correctness on every start and a lower bound on
every start against every correct `FoldRel` rival, not just compiler outputs.
`optimal_generated_family` recovers the shared `Optimal` on any carrier of
generated programs containing the subject. The example is parametric in
representations of the state, charge and opcode types. It does not assume
that every value of the raw Church function type is syntax.

## Workloads, policies and crossing costs

| Root | Result and hypotheses |
| --- | --- |
| `Tail` | `TailScale` and `TailBounds` give pointwise scaling, common branch bounds, repeated worst-case bounds and sensitivity for a supplied distance. `TailCut` proves the strict comparison on generated counts. `TailDist` folds finite natural weights with duplicates. `mass_le`, `mass_false`, `tail_certify`, `tail_mono` and `tail_of_worst` bound **mass above** a threshold, not mass at a tie. For weights 2 and 1, `weighted_excess` collects 3 and `weighted_tie` collects 0. These are unnormalized weights. |
| `Online` | `Competitive` requires correctness plus `subject <= a * rival + b` on one named coordinate, for every correct rival and every input. `competitive_of_optimal` gives `(1,0)`. `competitive_transfer` uses completeness for rivals and simulation for the subject. `competitive_compile` derives the latter from exact opcodes. |
| `Diff` | A trace lists fresh start states. `traceCost_mono` and `traceCost_improves` compare the totals. `costDiff` represents new minus old by a signed pair with cross-addition order. `costDiff_self`, `costDiff_nonpos` and `diff_negative_one` distinguish savings from a truncated natural subtraction. `DiffScale.cost_rep_closed` gives the scaled vector for a constant-cost body. |
| `OnlineOpt` | `no_better` composes an adversary with a candidate upper bound on the witnessed trace. In ski rental the break-even policy pays at most twice `min(n,B)`. For each threshold `k` the adversary stops at `k`, giving `2 * opt <= pay + 1`, including zero cases. `breakeven_best` keeps the one-unit lower-bound slack. `OnlineOptModel` proves monotonicity of unnormalized weighted cost on recorded pairs and `optimalUnder_of_pointwise`. `modelClaim` retains the named ledger entry, not a proof about the deployment distribution. |
| `Boundary`, `BoundaryExample` | `BoundaryPrice` charges each invocation and proves the zero-price and improvement laws. `BoundaryGlue` requires entry and exit to preserve the abstraction with fixed charges. `crossing_exact` accounts for both around the actual body, using `SwapAdd`. `fused_le_called` compares abstract effects and observed charges. `BoundaryPipeline` composes finite passes. `shipped_spec`, `shipped_exact` and `shipped_optimal` distinguish improving passes, exact-cost passes and preservation of an existing optimum through a tower. The separate example proves 3 versus 1 tick for one invocation and 30 versus 10 for ten, for arbitrary tick functions. |

## Exposed and hidden store modes

`TradeoffCore` specializes the continuation semantics to natural state, time
and memory. These `Count` values live above Core's small carriers, so
repetition folds a `Day` numeral into steps. `day_count` and
`TradeoffRuns.trade_day_exists` connect generated lengths in both directions.
`TGenerated Exposed` includes both primitives, skip, sequencing, guarded
branches and repetition. `TGenerated VoidP` removes the second primitive only.
A `TGuard` selects one of the two branches on each generated start. The state
abstraction is identity and `storeCompile` swaps the two machine slots.

| Program storing `n` items | Time | Memory | Result |
| --- | ---: | ---: | --- |
| `fastN` | `n` | `2n` | Pareto at the exposed layer and on the machine |
| `leanN` | `2n` | `n` | Pareto at both levels, minimum possible machine memory |
| `fastH` | `n` | `2n` | Optimal in the hidden layer, not machine-optimal for `n > 0` |

* `TradeoffDelta.delta_measure` witnesses progress by `post = start + n`
  and relates an additive measure to that same `n`. `store_sum` fixes
  time plus memory at `3n`. `hidden_time` and `hidden_mem` fix both coordinates
  separately. `TradeoffRuns` derives the actual repetition effects and costs.
* `TradeoffPareto.store_complete` chooses a single reverse translation of
  each machine rival. `TBetter` requires a strict gain on one coordinate and
  no increase on the other. `pareto_of_sum` rules this out using `store_sum`.
  `trade_pareto_transfer` gives `fastN_pareto_machine` and
  `leanN_pareto_machine` for the actual compiled endpoints.
* `Tradeoff.hidden_exact` still holds. `hidden_not_complete` uses one lean
  machine increment, which no hidden program can cover at its memory cost.
  `hidden_optimal_at_layer` compares against every correct hidden program.
  `hidden_no_machine_bound` refutes the lower-bound component itself for
  positive lengths, and `hidden_zero_optimal` proves the zero-length tie.
* `TradeoffMemory.machine_memory_lower` charges every increment at least one
  memory unit and cancels the initial state. `machineLean_meets`,
  `lean_memory` and `lean_memory_best` show this bound is attained.
  `price_of_hiding` proves the compiled hidden program pays exactly that
  minimum plus `n` memory units on **every** start. The lean alternative
  is not a strict Pareto improvement: it uses more time for positive `n`.

## Scratch controls

Two independent sibling clients checked zero and two eight-word blocks,
both compiled Pareto endpoints at length two, the exact two-unit premium
from start three, and non-optimality at length two. For example, place this
client in a scratch copy alongside `Tradeoff.form` and its imports:

```text
import Tradeoff

def pairDays : Day := daySucc (daySucc dayZero)
theorem pair_days : IsDay pairDays by term day_succ (daySucc dayZero) (day_succ dayZero day_zero)
theorem pair_price : EqN (tMem (machineRun (storeCompile (fastH pairDays))) threeN)
    (addN (tMem (machineRun (machineLean pairDays)) threeN) twoN)
  by term price_of_hiding pairDays pair_days threeN is_three
```

For each negative check, start with fresh source and unchanged sibling
imports in scratch. Edit only the indicated theorem **statement**, leaving
its proof intact, except for the final two implementation changes. Run
`./form --check path/to/Mutant.form`. Each of the 24 checks returned status
1 with `declaration NAME failed type checking` at the named declaration.
An import or parse failure is not a successful control. Rejection shows the
supplied proof does not justify the change, not that every changed statement
is mathematically false.

| Expected declaration | Scratch change |
| --- | --- |
| `no_leak`, `time_compile` | Replace final usage equality's right side or source calibrated time with `zeroN`. |
| `remove_check`, `frame` | Drop `inv s` or `FpBranches` respectively. |
| `potential_lower`, `complete_of_ops` | Demand strict inequality or remove the concrete round-trip equation. |
| `block8_exact`, `copyBlocks_optimal_on_machine` | Claim a one-word effect or one word per block while leaving the eight-word code unchanged. |
| `weighted_tie`, `competitive_of_optimal` | Charge one unit on a tie or demand competitive factor zero. |
| `costDiff_nonpos`, `adversary` | Reverse old/new in the conclusion or drop the adversary's unit of slack. |
| `shipped_optimal`, `called_thirty` | Remove source optimality or expect ten ticks for ten calls. |
| `store_sum`, `leanN_cost`, `fastN_pareto_machine` | Use coefficient two instead of three, double lean memory, or omit the compiler from the endpoint. |
| `hidden_not_complete`, `hidden_optimal_at_layer` | Replace the hidden design class with `Exposed`. |
| `price_of_hiding`, `hidden_not_optimal_on_machine`, `hidden_zero_optimal` | Set the premium to zero, remove positivity, or use one repetition in the zero case. |
| `store_exact`, `word_copies` | In `TradeoffCore`, leave the compiler slots unswapped. In `ExampleCount`, charge `call` instead of `w` for a word. |
