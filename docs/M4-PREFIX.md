# M4: coherent observable finite-prefix transfer

`FormLang.Sys.Tso.Prefix` strengthens the endpoint simulation in
`Backend.X64.TsoRefine` to a single coherent, chronologically sampled source
trace. Import it directly. This closes a finite observable-trace gap, **not**
the static branch/loop native-lowering or intermediate-SC gap in the original milestone.
The source operational control extension below separately establishes actual
runtime back edges, without claiming native branch refinement.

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
about 120 to 160 ms; no new proof crossed the 500 ms advisory threshold.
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
fairness cannot be derived from a finite trace theorem. The implemented source
control extension below addresses the static-PC part of this plan, but leaves
native comparison/flags/branch lowering and fair liveness open.

## Implemented source extension: `Tso.Control`

`FormLang.Sys.TsoControl` adds immutable instruction images and a mutable PC to
the existing TSO **source** data semantics. It does not replace `Tso.Th` or
invent alternate load/store behavior. `Instr.effect o` delegates retirement to
the existing `Tso.exec1`, including its forwarding, buffering, fences and
locked-operation rules. `branchZero` consults a saved register and updates only
the PC. `jump` updates only the PC. Effects, branches, jumps and FIFO flushes
are separate globally scheduled steps. Flushes remain possible after a PC
has left the image. Missing instruction fetches have no retirement rule;
this is neither a machine-fault model nor a theorem of well-formed targets.

Proved:

* `Local.replay` matches each step by an exact existing `Tso.TStep` or a data
  stutter, for **any** future dynamic suffix.
* `step_project` and `Run.project` synthesize one coherent existing TSO run
  from every finite actual runtime-PC execution. The selected endpoint's
  per-CPU program suffixes may be retained. Initial and final memory,
  registers, FIFO contents and CPU indices match exactly (`DataMatch`).
  Runtime control chooses its path from actual register values first. The
  dynamic effect lists are reconstructed from the resulting execution, not
  supplied to the operational semantics or used to bound its iterations.
* `run_images` proves all CPU images unchanged across every run, including
  arbitrary back edges. `run_invariant` proves persistent Boolean memory,
  register and FIFO-value bounds for all CPU counts and schedules whose
  images satisfy `BooleanCode`. That discipline allows Boolean constants,
  loads, stores and fences. It excludes arithmetic and locked operations from
  this particular invariant, although the operational effects support them.
  This is an inductive safety proof, not bounded enumeration. It is not a
  general ownership or lock-exclusion invariant.

The concrete two-CPU regression uses a two-instruction static poll image:
load into register 1, then branch to PC 0 if that register is zero. The producer
retires a constant-one instruction, a store, and an independent flush. The
checked schedule loads zero, permits **all three producer steps before the
branch**, takes the back edge despite memory already being one, reloads from
the same static PC 0, then exits at PC 2. `every_prefix_safe` covers every
finite execution from this initial state, not just that schedule. `projected`
replays the full interleaving in the original TSO model. `polling_cycle` proves
a repeatable two-step cycle in the same polling program when the producer is
never scheduled. An independently scheduled jump back edge is also checked.

```sh
lake build FormLang.Sys.TsoControl
scripts/check-proof.py --profile FormLang/Sys/TsoControl.lean scripts/TsoControl.lean
```

Observed 2026-12-12: these commands exited 0. The public projection proof was
about 100 to 140 ms; no new proof crossed 500 ms. Twenty scoped axiom reports
for public control theorems and concrete tests contain only `propext` and
`Quot.sound`. There are no new axioms or `sorry` declarations.

**Fairness is not inherent.** The successful schedule is a witness, not an
all-schedules progress theorem. Scheduler service, eventual producer
retirement, eventual FIFO publication and stable satisfaction of the watched
condition would be explicit hypotheses of a future liveness theorem. The
repeatable polling cycle rules out an unconditional exit guarantee. No
fairness or ownership condition is silently encoded as an axiom here.

**Remaining transfer limits:** this source extension has no x64 lowering,
CMP/TEST flag model, JCC decoder, branch-byte correspondence, native CFG
simulation or general SC loop theorem. `Run.project` is forward projection
of finite dynamic effects, not proof that a fixed straight-line SC program
represents the CFG. The prefix theorem above remains scoped to its existing
straight-line native bodies. The finished-and-drained SC caveat is unchanged.
