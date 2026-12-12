# M5 acceptance: progress at completed calls

**Partial acceptance.** The checked result concerns infinite sequences of
completed Form ISA calls, not a whole binary or an instruction scheduler.

## Reproduce

```sh
lake build FormLang.Architecture.Progress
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

## Remaining gaps

* A `Step` runs one selected program from entry to exit. No other call
  intervenes between its instructions. To cover preemption or parallel cores,
  prove serialization or refinement from instruction interleavings, including
  the relevant memory ordering and synchronization. `Counterexample.LostUpdate`
  illustrates the distinction with an abstract load/store race. Its bounded
  atomic control is not evidence of machine atomicity.
* The finite gap now has `BootProgress.Execution` and the operational
  `BootExecution` driver, including bounded waiting, actual returned-token
  selection and halt iff both jobs retired. `BootNativeExecution.History`
  derives those facts from completed low-VA native dispatcher body runs;
  native and abstract instruction counts are mapped, not equated.
  The general native constructor still requires per-call `Low.Entry`, valid
  initialization and an active finite prefix. It does not derive interrupt,
  ABI-wrapper, assembly driver or loader behavior from whole-machine execution.
* Connect initialization, dispatch, interference and scheduling assumptions
  to the deployed machine execution and enforce certificate coverage in the
  release path. These proofs do not establish that connection.
