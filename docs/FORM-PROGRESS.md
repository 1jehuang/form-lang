# Native failure and scheduler proofs

Check each row with `./form --check FormLang/NAME.form`. No Lean build or
new axiom is used. The negative controls were run separately on scratch
copies with regular sibling imports, changing only the first indicated site.

| NAME | Mutation | Rejected declaration |
| --- | --- | --- |
| Failure | use the suffix for the stopped error | `seqF_allowed` |
| FailureFold | use the right fold proof for the left sequence operand | `execF_exists` |
| FailureOOM | reverse strict overflow | `alloc_step_total` |
| FailureFixup | key the table by the return PC | `uc_covers` |
| Concurrency | replace strict rank decrease by nonincrease | `rank_drop` |
| ConcurrencyLocks | leave the left count unchanged on its turn | `lock_drop` |

## What the graphs prove

`execF_exists` constructs the failure fold for every `Built` program. Its
`StepF` graph observes `okF` and `errF` with full cost vectors. Sequence
retains the failed prefix charge, otherwise adds the suffix charge.
`exec_allowed` and `exec_never_fails` lift local error restrictions. They
alone do not imply termination or deterministic operations.

`Alloc cap n` charges one on success or overflow, including at zero size.
The one counter is repeated at every resource label. The error code is
`outOfMemory`. `size` decodes small Core operation labels into counts,
`see` exposes state for tests. `alloc_total` excludes all other errors.
For generated capacity, sizes and starting usage, `alloc_exec_exists`
constructs an actual success or OOM observation. `alloc_within_cap` bounds
each successful operation. `alloc_exec_budget` preserves the bound on every
successful run from an in-budget state, including zero iterations.

`FailureFixup` describes the unhandled-fault projection, not a full machine.
`Advance` supplies ordinary instruction transitions, `Fault` the faulting
fetch and semantics, and `Table` resolved lookup. A hit consumes one fuel
unit and resumes at the landing PC with unchanged state. `run_no_unhandled`
requires coverage, while `run_unhandled` constructs the missing-entry outcome.
`uc_covers` proves coverage for the UserCopy load at 1 with landing 4.
`uc_fault_at` gives the empty-table fault at `src + i` from the load PC.
The projection alone does not prove instruction decoding or arrival at
that PC. The separate [UserCopy proof](FORM-USERCOPY.md) starts at index
zero and establishes the return, exact remainder, copied prefix and
preservation of other memory for its loop model.

## Bounded wait

`Ranked` quantifies over every enabled transition from an unfinished state.
`Exec` follows transitions while unfinished. `rank_drop` proves
`rank (f i) + i ≤ rank (f 0)` when all earlier states are pending. Generated
counts (`IsCount`) restrict Church encodings to natural numbers. Without a
classical principle `done_within_nn` proves double negation of the bounded
existential. `within_dec` searches the finite interval given pointwise
decidability, so `done_within` returns a witness under that condition.
`served_within` specializes to one request on a stream of actual transitions,
without requiring unique successors or fairness. These statements concern
supplied streams. `DeadlockFree` separately supplies an enabled successor,
not an infinite stream or a hardware time guarantee.

`IsLocks` selects exactly the generated triples of two counts and a boolean.
`locks_deadlockFree` constructs a move for each unfinished triple, including
both empty-holder fallbacks. `locks_ranked` proves strict decrease of the
sum. `locks_dec` derives decidability from progress and the impossibility of
moving from rank zero. Thus `locks_finishes` needs only an execution of
generated triples and gives both counts zero by the initial sum bound.
