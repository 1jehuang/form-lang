# M4: coherent observable finite-prefix transfer

`FormLang.Sys.Tso.Prefix` strengthens the endpoint simulation in
`Backend.X64.TsoRefine` to a single coherent, chronologically sampled source
trace. Import it directly. This closes a finite observable-trace gap, **not**
the static branch/loop or intermediate-SC gap in the original milestone.

## Proved

* `NativeStep` is exactly one existing `Local` retirement or FIFO flush,
  scheduled on any valid CPU. `run_samples` records every state of any existing
  finite `TsoRefine.Run`, including its actual endpoint. No alternative native
  semantics or instruction primitive is introduced.
* `step_sim` matches one global native step by zero or one `Sys.Tso.Step`.
  `trace_sim` constructs **one** source trace for the entire native history,
  not unrelated reachability witnesses for each prefix. `Aligned` pairs all
  samples in order, with equal lengths and the full existing `Related` relation.
* `observations` equates all projected shared memory and every allocated
  source register on every CPU. Unallocated source registers observe `none`.
  The native side reads their actual register homes. Native scratch R14,
  remaining instructions and private FIFO contents are not public observations,
  although `Related` continues to constrain code phase and FIFO order.
* `observable_trace` gives exact equality of the two lists of observations.
  LEA contributes an explicit repeated source sample. MOV samples memory at
  retirement. A competitor may retire or flush between any two native steps.
  No termination, empty-buffer or final-state hypothesis is required.
* `history_transfer` transfers any predicate proved for **all stutter-sampled
  TSO histories** from the initial source state. Such a predicate can constrain
  relations between samples, not just the endpoint. It must allow the source
  stutters in `SampleStep`; a property of only unstuttered histories is not
  automatically eligible. `invariant_transfer` is the state-safety corollary:
  an observation invariant on all source-reachable states holds at every
  native sample, including partially executed loads and stores.

The hypotheses remain `Related` and `Safe` from the existing lowering proof.
For compiled entry use `Entry.toRelated`; `Entry.decode` supplies the existing
separate byte-decoding theorem. Supported bodies are successfully allocated
straight-line word loads/stores, MFENCE, immediate moves and addition.
Numeric safety is checked on every reachable source head, including absence
of address/data/arithmetic overflow as specified in `M4-X64-REFINE.md`.

## Checked controls

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Sys.TsoPrefix
scripts/check-proof.py --profile FormLang/Sys/TsoPrefix.lean scripts/TsoPrefix.lean
```

Observed 2026-12-12: both commands exited 0 using Lean 4.36.0. The new module
has no proof taking 100 ms or more in this run. The concrete entry proof was
about 120 ms; no new proof crossed the 500 ms advisory threshold.
`scripts/TsoPrefix.lean` checks:

1. Actual lowering of store-one then load from the same address.
2. Six native samples: entry, store LEA, store MOV, load LEA, flush, load MOV.
   Memory observations are `[0,0,0,0,1,1]`; the destination register observations
   are `[0,0,0,0,0,1]`. Thus visibility occurs at flush, not store issue, and the
   load register changes at MOV, not LEA.
3. A prefix ending after load LEA with a pending store, proved **not** `Done`.
4. Application of `observable_trace` to that concrete lowered execution.
5. Recording the existing two-CPU fenced SB witness, whose competing flush
   occurs between another CPU's LEA and MOV.
6. Seventeen `#print axioms` reports for all public theorem declarations in
   the new module and its concrete regression theorems. Dependencies are only
   subsets of `propext`, `Classical.choice`, `Quot.sound`. No `sorry` or new
   axioms are introduced. This is a scoped audit, not a whole-library audit.

## Exact limits

This is forward simulation to **TSO**, not intermediate-state SC equivalence.
The existing SC reduction still applies only to finished, drained results
under its discipline. No SC invariant, Verus proof, fairness assumption or
hardware contract is silently imported. Infinite runs, liveness, static
branches and loops, locked RMW lowering, faults, instruction fetch, paging,
wrappers and machine-code execution beyond the existing decoder/body model
remain outside this theorem. Preloaded queues retain the initialization
well-formedness obligations documented by the existing refinement.

## Assessed next contract: actual runtime wait loops

`TsoRetry.flow` checks concrete branch targets and its `Trace` permits many
failed attempts. Its header correctly says the supplied TSO programs are
finite dynamic paths, not static machine programs. The new theorem does not
remove that distinction. The current `Tso.Th.prog` and lowered native `code`
are consumed suffixes, so neither can represent a real back edge.

A targeted implementation should first extend the production operational
interface with immutable code plus a per-thread PC, retaining registers and
FIFO. A minimal wait primitive needs load, compare/test and conditional PC
update as separate native retirements. In particular the branch must inspect
its saved register/flags, not reread current memory: another CPU can publish
between the load and branch. The source needs the corresponding runtime PC
transition, and a lowering phase relation must relate source block boundaries
to native instruction PCs. Branch target decoding and non-fall-through PCs
must be checked against that same immutable code. The existing `Trace` and
history-transfer induction can then be reused after establishing the new
one-step simulation, without unrolling a loop or imposing an atomic macrostep.

Safety needs a persistent numeric/ownership invariant, not the terminating
`measure`/`reachList` enumeration. Progress for a wait requires separately
stated assumptions: a continuously scheduled polling CPU, eventual FIFO
publication, stable satisfaction of the watched condition, and noninterfering
competitors. Merely fair CPU scheduling does not force success when competitors
can keep changing the condition. Hook return, lock-owner release and scheduler
fairness cannot be derived from a finite trace theorem. No partial parallel
loop semantics is added here or counted as closing this remaining gap.
