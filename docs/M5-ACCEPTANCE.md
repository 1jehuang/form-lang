# M5 acceptance: compiled interleavings and call progress

**Partial acceptance.** Progress is checked at completed call or batch boundaries.
Instruction shuffles below use sequential consistency, not a whole native binary.

## Reproduce

```sh
lake build FormLang.Architecture.Interleave
lake env lean scripts/Interleave.lean
python3 scripts/check-proof.py FormLang/Architecture/Progress.lean scripts/ArchitectureProgress.lean
lake env lean scripts/ArchitectureProgress.lean
```

The script audits transitive dependencies of both transfer theorems, the
regression's compatibility and compiled runs, and both schedule results.
It rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`,
including `sorryAx`. These are targeted checks, not a release gate.

## What transfers

`Concurrent.Observer.progress` takes a compatible system, an initial state,
and an enabled, compiled `Step` at each global boundary. It requires:

* `LocalProgress`: every initialized infinite execution of the observer spec
  with enabled transitions satisfies the requested `leadsTo`.
* `VisibleOften`: every suffix contains a visible event. Hidden delays may
  be arbitrarily long. This is an assumption about the event stream, not
  a consequence of safety or a proof of fairness between visible actions.

The proof uses `Observer.trace` to show that hidden calls preserve the view.
It samples time zero and the state after each next visible call. The sampled
trace satisfies the local spec with the visible calls' actual costs. Every
global trigger, even inside a hidden interval, thus has a local response.
If the response already holds at the sample, it holds at the trigger itself.
Otherwise the later sample provides a global witness. There is no latency
bound or claim that hidden calls are free.

`Concurrent.component_progress` specializes this to a component whose rely
relation preserves its view, assuming its ID occurs on every suffix. A
component admitting shared updates needs a suitable observer instead.

`both_grow` checks two alternating compiled register increments: whenever
either counter equals any `v`, it later exceeds `v`. `starvation` runs only
the first counter forever. All calls are valid and the second stays enabled,
but its visibility assumption fails and it never exceeds zero.

## Instruction shuffles

`Interleave.Finish` interleaves two independent PCs over one `Isa.MSt`. Each
edge uses `fetch` and `stepI`. Memory and **all registers**, including scratch,
are shared. Both calls must reach the ends of their compiled programs.
`Movers` requires that every right-then-left instruction pair can be swapped
without changing the final machine state, either PC, or either resource cost.
`serialize` uses this local condition to construct left-then-right `Steps` runs.
It covers arbitrary finite terminating shuffles, not just straight-line code.

`observe` requires a compatible system, safety, left enabledness and preservation
of right enabledness across the left call. For a hidden left event and visible
right event it proves final safety, the visible transition and an intermediate
serialization witness with the same view as at entry. `progress` transfers a
local leads-to law over an infinite sequence of these completed batches.
It does not infer progress from a scheduler that may never finish a batch.

`search_iff` relates the existing iterative-deepening search to **all** bad
completed shuffles within the sum of both retired instruction counts. A bad
predicate tests the final state, not transient states or deadlock. The regression
checks commuting compiled register accumulators. For two compiled increments
with different temporaries it finds `L L R L R R`, proves no shorter witness,
and proves neither serial order loses an update. The counterexample refutes
`Movers` for those fragments. It does not model native TSO buffering.

## Remaining gaps

* General serializability under synchronization, interruption and native memory
  ordering still needs proofs for the deployed code. A serialized intermediate
  state need not be physically observable during a shuffle.
* `BootNativeStop.drive` computes the finite history from initial live slots,
  initial translation permissions, a keep schedule and fuel. It derives entry
  preservation and truncation after the first terminal return. `BootWrapped` now covers
  the SysV save/restore sequence and `BootCallSite` checks the linked SERVICE
  call and reload. `BootRestore` checks linked return, `Interval.retained`
  covers supported finite interference, and `BootGuestReturn` transfers live
  registers and flags through a timer pause. Deriving all their premises from
  continuous boot, interrupt and
  cross-core execution remains open. See `M5-NATIVE-EXECUTION.md`.
* Require certificate coverage in the final release path.
