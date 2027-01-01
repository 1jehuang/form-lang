# Proving costs and system properties in Form

Start with the [language](FORM-LANGUAGE.md) or the [snapshot example](#snapshot-cost).
From a trusted Linux x86-64 checkout, `./form --check FormLang/Optimal.form`
checks a single proof root and its imports. To check all the topics below,
including clients and counterexamples:

```sh
for m in KernelReset SnapshotBound SnapshotClients Chain Package FnCertificates RuleBracket Example TacticsComplete \
         Tradeoff Share Security Diff Online OnlineOpt Boundary BoundaryExample \
         StatClients DesignExamples FailureOOM FailureCopyReturn \
         ConcurrencyLocks TenancyClients; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

These are [native checks](FORM-HOST.md), not imports from the
[Lean reference](LEAN-REFERENCE.md). The results concern supplied
interpreters and costs, not measured cycles, a running OS or a shipped ELF.

## Snapshot cost

In the [README example](../README.md#what-does-a-snapshot-cost),
[Snapshot](../FormLang/Snapshot.form) loads `pt+p` and `1` into registers
1 and 2, stores the value, then fences. `snap_meets` proves RAM at `pt+p`
reads `1` and the translation cache (TLB) at `p` is empty or agrees.
`snap_exact` and `snap_cost` give **(4,1,0,1,1)** in instructions, lines
touched, loads, page-table writes and flushes.

[SnapshotBound](../FormLang/SnapshotBound.form) compares all generated
programs meeting that spec on every valid input. When the old entry differs
from `1` and the TLB caches it (`SnapNeeded`), a write must change the entry
and only a fence removes the stale hit. A store at or above `pt` costs one
write and one line touch. Thus `snap_lower` gives **(2,1,0,1,1)**. Outside
`SnapNeeded`, zero is a lower bound, not a guarantee that skip works.

The program attains all four non-instruction minima (`snap_at_pt`). A rival that
skips setup when registers are ready attains all five on those inputs
(`snap_primed`, `snap_rival_tight`), not necessarily on every input.
[Negative controls](../FormLang/SnapshotClients.form) omit the fence or
use only a fence. [Callers](../FormLang/SnapshotCaller.form) see the updated
entry: `snap_client_once` snapshots only once in two iterations.

[MemoryIsa](../FormLang/MemoryIsa.form) models sequential RAM and TLBs as in
[ISA.lean](../FormLang/ISA.lean), not `Isa.lean`. `MiPT` fixes `pt=2^20`.
`MiValid` requires unique natural reads. `MiBuilt` allows immediates,
immediate adds, loads, stores, fences and free control (skip, sequence,
decidable tests and finite repetition). `mi_sound` supplies exact execution
and preservation. This is not a concurrency guarantee.

## Reset a range of words

Run `./form --check --kind rows FormLang/KernelReset.form`. The last theorem in
[the program](../FormLang/KernelReset.form) is about `imageWords @image`,
the nine Form ISA instructions from **this build**. It does more than
check that their operands match a table.

Give r0 a starting word index `b` and r1 a count `n`. The inputs must be
unique natural-number reads. No initial contents are required for data
memory or scratch registers. A decoded execution reaches the end, and
**every** completion satisfies these conditions:

* Each word in `[b,b+n)` reads exactly zero. Every other word retains all
  and only its prior values, even if it had no value or several.
* All registers outside r16..r19 are unchanged. Those four end at
  `1`, `0`, `0` and `b+n`, respectively.
* The [five resource counts](../FormLang/ResetCost.form) are `5 + 5n`
  instructions, no data loads, `n` stores, `1 + 2n` branches and no flushes.
  Four instructions initialize the registers. Each word costs a test,
  store, increment, decrement and jump. The last test is still executed
  when `n = 0`, so an empty reset costs five instructions and writes nothing.

To follow the proof:

1. [RowSlice](../FormLang/IsaRows.form) matches a prefix and leaves a
   suffix at the next word address. [resetRowsExact](../FormLang/ResetCode.form)
   joins the setup, test, body and back edge. It proves equal length and
   equal reads in both directions, including padding and branch offsets.
2. [resetInit and resetAdvance](../FormLang/ResetRegs.form) derive the
   scratch values and store from the ISA operations. [resetLoopRun](../FormLang/ResetLoop.form)
   inducts on the remaining count. The next iteration starts at `b+1`,
   so its [outside-memory proof](../FormLang/ResetRange.form) preserves
   the zero just written at `b`. The [counted loop rules](../FormLang/ResetExec.form)
   build ordinary `Eval` derivations, not a second interpreter.
3. [resetVerified](../FormLang/ResetProof.form) covers any instruction
   memory holding the exact rows and also constructs a load over arbitrary
   old instruction memory at any natural address. `totalBinary` uses the
   compiler's forward theorem for existence and readback plus determinism
   to transfer the result to any completed [BinaryRun](../FormLang/CompilerBinary.form).

This is the sequential, non-wrapping [Form ISA](../FormLang/Isa.form),
with fixed instruction memory separate from data. It does not establish
mapped addresses, exclusive ownership, x86 lowering or hardware timing.
See [native preconditions and tests](../scripts/kscrub/README.md).

## Transfer a cost claim

1. **Choose a specification, interpreter and rivals.** [Core](../FormLang/Core.form)
   interprets `Prog O S` with `exec O S C zero add ops`. In
   [Optimal](../FormLang/Optimal.form), `Meets` requires the postcondition
   on every start. `Optimal` adds a lower bound against **every** correct
   rival on **each** start, not just other compiler outputs. State the
   program carrier explicitly.
2. **Justify the representation.** `Prog`, `Bool` and `Count` are folds.
   `Built` and `fold_rel` supply `FoldRel` for generated syntax, with
   `IsBool` for guards and `IsCount` for repetitions. Do not assume induction
   for arbitrary functions. [Properties](../FormLang/Properties.form) lifts
   operation invariants with `exec_rule`. `total_pair` needs pair-returning
   primitives to get the same state and charge for every continuation.
3. **Choose the order.** `Cost R` maps resources to natural counts. `ObsLE`
   compares every coordinate of `view : C -> Cost R`. Supply `Counts`,
   `ReadsAdd` and the zero law for additive observations. `EqCost` is
   pointwise, not function extensionality. Exact simulation preserves the
   original charge, not just one observation.
4. **Compile the subject.** In [Refine](../FormLang/Refine.form),
   `compile_sim` lifts per-operation `Exact` to `Compiles` for `FoldRel`
   programs. `Gap.gap_compile` transfers a measured gap without proving
   the target lower bound. [Package](../FormLang/Package.form) compares
   implementations at equal abstract inputs, not equal private states.
5. **Cover the rivals.** `Complete` requires a surjective abstraction
   and, for each lower program, **one** upper program matching its abstract
   effect at no greater cost on **all** starts. Choose it before the input.
   `TacticsComplete.complete_of_ops` uses both state round trips and reverse
   simulation for a generated family. With transitivity, `optimal_compile`
   transfers optimality. [Stack](../FormLang/Stack.form) composes layers
   with `tower_base` and `tower_cons`. Supply generation evidence for
   recompiled operations. Use `flatten`, `flatten_complete`, `cost_on_machine`
   and `tower_optimal_on_machine` (reflexive, transitive order).

`Pareto` excludes a strict gain on one resource without an increase elsewhere.
It is weaker than attaining all coordinate minima. `FnCertificates` keeps
correctness, exact cost, lower bounds and grades distinct. A `Claim` is
conditional on `LedgerHolds`. `Chain.machineClaim` retains assumptions.
`RuleBracket.bracket_transfer_claim` adds completeness and requires each
admission rule to admit **all** correct rivals to escape the restricted class.

## Resource bounds and tradeoffs

* **Lower bounds.** `Tactics.potential_bound` lifts a primitive bound on
  progress per charge. `potential_lower` cancels the initial potential. In
  [Example](../FormLang/Example.form), `copyBlocks_optimal_on_machine`
  uses the word/syscall unit laws: `n` eight-word blocks advance by `8n`
  for `(8n,0)` copies and syscalls. Every correct `FoldRel` rival owes at
  least that many copies. `copyWidth_transfer` handles other widths.
* **Peak vs final space.** `Footprint.peak_covers` constructs a peak for
  `Built` programs using the actual intermediate state and per-operation
  coverage. `no_leak` preserves final usage, not peak. `Share` adds owned
  counts but takes a per-region maximum for shared counts. `Calibrate.timeL`
  sums supplied unit prices, not fitted ones. Repeated list entries count
  repeatedly in both models.
* **Local changes.** `Separation.frame` needs footprint-local writes,
  results and charges plus `FpBranches` for guards. `Erasure.erase_sim`
  requires real-only guards and projection laws. `remove_check` needs an
  entry invariant and a state-preserving check costing `k` there. It proves
  `before = k + after`. `Diff.costDiff` represents new minus old by a signed
  pair, avoiding truncated subtraction on traces of fresh starts.
* **Crossings.** `BoundaryGlue.crossing_exact` uses `SwapAdd` to account for
  fixed entry and exit charges around an exact body. Both wrappers must
  preserve the abstraction.
  `BoundaryExample` compares ten calls at 30 ticks with 10 fused ticks.
  `shipped_optimal` preserves an existing optimum, not just an improvement.

[Tradeoff](../FormLang/Tradeoff.form) shows why exact compilation alone
fails. For `n` items the exposed fast and lean stores cost `(n,2n)` and
`(2n,n)` in time and memory. Both are Pareto because the sum is fixed at
`3n`. Hiding the lean operation leaves `fastH` optimal at that layer but
breaks completeness. Its exact compilation pays `n` above minimum machine
memory on every start. It ties at zero and is not machine-optimal for
positive lengths.

Copy `FormLang` to a fresh `scratch` directory, save this as
`scratch/Price.form` and run `./form --check scratch/Price.form`. Changing
`twoN` to `zeroN` should fail at `pair_price`, not at import or parsing.

```text
import Tradeoff

def pairDays : Day := daySucc (daySucc dayZero)
theorem pair_days : IsDay pairDays by term day_succ (daySucc dayZero) (day_succ dayZero day_zero)
theorem pair_price : EqN (tMem (machineRun (storeCompile (fastH pairDays))) threeN)
    (addN (tMem (machineRun (machineLean pairDays)) threeN) twoN)
  by term price_of_hiding pairDays pair_days threeN is_three
```

## Policies and finite statistics

`Online.Competitive` bounds one coordinate by `a * rival + b` for every
correct rival and input. Transfer needs completeness. In `OnlineOpt`, ski
rental at break-even pays at most `2 * min(n,B)`. The adversary for a
threshold `k` stops at `k`, proving `2 * opt <= pay + 1`, not an exact tie.
A workload-dependent `modelClaim` keeps its ledger.

For a quantile, use [StatQuantile](../FormLang/StatQuantile.form):

1. Supply generated rows and readings. `Tail` uses unnormalized natural
   weights. For probabilities require `StatLaw`, including positive total
   weight `T`. `statSum` is the numerator of a mean. Compare numerators
   directly only with a common denominator.
2. For risk `p/r` with `0 < r` and `p <= r`, use `StatTail A d f r (mulN T p) b`:
   `mass(f > b) * r <= T * p`. Ties are not exceedances. `stat_quantile`
   constructs the least generated `q` with `q <= b` iff the test passes.
   [StatClients](../FormLang/StatClients.form) uses weights 2 and 1. Readings
   0 and 4 have higher mean than constant 1, yet pass a one-third tail at
   zero where the constant fails.
3. `StatMoments` gives Markov, second-moment and exponential bounds.
   `StatRiskBounds` combines covered failures, look budgets or serial costs
   without assuming independence. `StatSelection` minimizes over nonempty
   generated pools. Prove safety separately, including off-profile inputs.
   `StatObservation` handles error envelopes and deterministic postprocessing.

[stat_admit](../FormLang/StatAdmission.form) requires an existing release,
matching context, `first <= now < endN`, live checks, ledger, scope and
evidence implying the cut inequality in **every allowed world**. It transports
release and bounds the least quantile. Samples do not authenticate evidence,
prove model fit or authorize [release](RUNTIME-RELEASE.md).

## Design checks

[DesignExamples](../FormLang/DesignExamples.form) checks a four-instruction
loop with inline assembly, zero stores and negative controls.

* `DesignProgress.progress` builds a run for `Structured` programs given
  `readyD` evidence selecting the executed arms. `no_free_lunch` proves
  positive instruction counts for `AsmFree` evaluations. `IsStmt` alone
  admits a zero-cost transformer with a real encoding (`d_fake_run`).
* `DesignStore.test_store` decides a conservative syntax test on `WireStmt`,
  including dead branches and subword stores. Rejection does not prove a
  store occurs. `machine_noStore` applies to runs of the entire clean image.
  `self_hosted_noStore` needs `CompilerSpec`, `WireStmt`, `storeFree` and
  `InputAt`. It bounds the output program's store counter, not compiler writes.
* `machine_dse` drops the first of two immediate writes to the same register,
  preserving all register and memory reads while saving one instruction.
  `dse_exact` requires the stronger, unproved `BankExt` for identical endpoints.
  `refines_seq` uses `AsmWF` and generated costs for monotone addition.

## Failure and progress

`FailureFold.execF_exists` constructs the `Built` program's observation
relation. A failed prefix keeps its charge and skips the suffix. Error
restrictions alone do not guarantee termination. `FailureOOM` charges one
per resource on success or overflow, even for size zero. `alloc_exec_exists`
constructs success or OOM for generated inputs. `alloc_exec_budget` preserves
the cap on successful runs starting within it.

`Concurrency.done_within` requires a generated rank decreasing on **every**
unfinished transition, an execution and decidable completion. Without the
decision, `done_within_nn` gives double negation. `served_within` applies to
one request. Deadlock freedom supplies a successor, not a stream or a clock
bound. `ConcurrencyLocks.locks_finishes` bounds completion by the initial
sum of the two counts on generated lock executions.

### First-fault copy

[FailureCopyReturn](../FormLang/FailureCopyReturn.form) starts at index zero
with immutable source `u`, fault mask `bad`, source and destination bases
`s,d`, original destination `b` and length `n`. Give `uc_contract` generated
`d,n` and `ProbeUC bad s` deciding faults at each generated offset:

* Full copy stops at `n` with zero remainder. `uc_total` needs only a mapped
  interval.
* First fault at `s+j` stops at `j < n` with positive remainder `r` and
  `r+j=n`. `uc_first_fault` needs only the mapped prefix and this fault.

Both give `ResultUC` for the returned memory: at each offset `i < j`,
`d+i` reads exactly `u(s+i)` (use `j=n` on success). Other reads retain
their original values. `uc_fixup` resumes at PC 4 from the load
at PC 1. `FailureFixup` separately models covered and unhandled faults.
These proofs do not simulate instruction fetch or prove a machine fuel bound.

## Isolation and tenancy

`Interference.isolated_exec` assumes equal next states **and** charges across
primitive events. [Security](../FormLang/Security.form) combines that with
public guards, baseline primitive agreement and exact compilation on each
side. `ct_isolated_compile` compares public results and charges across
private inputs and streams, not concrete states or physical timing.

[Tenancy](../FormLang/Tenancy.form) compares each owned event after a full
prefix and its owner-only purge (`TnCut`). `DataNI` compares results,
`TimeNI` every cost coordinate, `IncludedNI` both. `ProvidesBy` preserves
ownership and results with `implementation <= reference + fee` per coordinate.
The inequality transfers no timing secrecy. `ni_transfer` transfers result
security back to the source.

* `TenancyKernel` runs the same translated bodies on private copies of the
  shared initial state. With owner decisions and partition write laws,
  result isolation recovers actual results. Exact actual prices plus fee
  also need timing isolation. Quota bounds need bounded surcharges.
* `TenancyCompose` needs silent or owner-aligned routes. `TenancyShared`
  replays public events in all copies under a slot classification.
  `TenancyLink` assumes address ownership and charges two flush instructions
  plus a doubly cold access. `TenancySpec` confines one transient sample
  to the caller or ignores it behind a barrier.
* [TenancyClients](../FormLang/TenancyClients.form) tests fee and miss
  bounds. `dataK_timing_leak` separates data from timing. `TenancyToy`
  proves only the miss-coordinate minimum for its tag paths. With rank-based
  hit/miss prices, `lru_no_reset_impossible` uses a victim touch followed
  by `w` distinct foreign loads at positive width `w`, not a hardware cache
  or scheduler guarantee.
