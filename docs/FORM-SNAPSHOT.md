# Snapshot on the RAM/TLB machine

This is the model in **`ISA.lean`**, not the instruction set in `Isa.lean`.
The objective is componentwise cost, ordered as **instructions, lines,
loads, PT writes, flushes**. The environment is the abstract sequential
machine below. There are no hardware cycle, cache-hit, fault-handler,
concurrency, or executable-image guarantees.

## Checked contracts

* `MemoryIsa.form` imports `IsaWord` for natural-number graphs, updates and
  five-tuples, and `TailCut` for higher-universe generated loop counts.
  `miLi`, `miAdd` (immediate), `miLoad`, `miStore` and `miFence` implement
  exactly the five operations. Every operation costs one instruction. Loads
  and stores touch one line. Only a load charges a load. A store charges a
  PT write exactly when its old address register is at least `pt`. It does
  not refresh the TLB. Only a fence charges a flush and empties the TLB.
* `MemoryIsaLaws.form`: `mi_sound` constructs a valid post-state and a
  charge with `MiExact` and `MiLaws` for **every** generated program and
  valid input. `MiExact` is equivalence for every continuation observing
  both state and charge. No successful trace or completion premise is
  needed. A zero flush count preserves TLB reads in both directions, and
  zero PT writes preserve all reads at or above `pt`. PT writes are bounded
  by lines, and flushes plus PT writes by instructions. `mi_flush_le_insn`
  projects the separate flush inequality. `mi_join` proves closure under
  sequencing; the loop proof uses the actual intermediate state.
* `Snapshot.form`: `snap_built`, `snap_meets`, `snap_exact`, `snap_cost`.
  Load `pt+p` and `1` into registers 1 and 2, store, then fence. From any
  valid state the entry becomes read-only, and the TLB is coherent
  (absent or a hit matching RAM). Exact cost **(4,1,0,1,1)**.
* `SnapshotBound.form`: `snap_lower` ranges over all `MiBuilt` rivals that
  meet the same spec on every valid input. When the old entry differs from
  1 and is cached with its old value, zero writes contradict read-only RAM
  and zero flushes contradict final coherence. The resulting floor is
  **(2,1,0,1,1)**. `snap_optimal` and `snap_at_pt` give equality with the
  floor and comparison to every such rival on all four non-instruction
  coordinates. `snap_cases` uses `snap_decide` to pair this floor with gap
  **(2,0,0,0,0)**, or the zero floor with gap **(4,1,0,1,1)** otherwise.
  This is an exact decomposition, not a claim that two instructions always
  suffice or that zero is always achievable outside the needed case.
* `SnapshotCaller.form`: `VmBuilt` generates a VM caller together with
  its compilation. The VM operation sets the natural state to 1 and charges
  `snapCost`, whose five projections are proved by `snap_cost`. `vm_compiled`
  proves target generation. `snap_caller_cost` and `snap_caller` construct
  exact executions with a **shared charge** and related final states. The
  latter also obtains the initial abstract number from RAM. Branches read
  the current entry, including after earlier iterations.

## Representation and limits

`Count` and `IsCount` stand for generated naturals. `MiPT` is the graph
`PowTwo (timesI w4 w5)`, i.e. 2^20. The base is a parameter so proofs work
for all generated thresholds, with `mi_pt_count` specializing them at the
specified graph. `mi_twenty` and `mi_pt_graph` give the index and a unique
natural output using an exponent binder equal to 20. Attempting to close
that last proof by directly substituting the literal exponent failed type
checking on this host. No million-successor closed constant is required.

`MiValid` requires each bank to give a unique generated value at each
natural key. TLB absence is encoded by 0, presence by successor. Ordinary
functions embed via `bank`. Preservation is pointwise, not equality of
functions. These are higher-universe continuation programs, not Lean
`Iface`, `Prog`, `Impl` or the small-carrier `Core.Step`. `MiBuilt` is the
inductive closure of the five instructions, skip, sequence, decidable
state tests and generated finite repetition. Tests and control are free,
as in the model. Machine guards may even distinguish graph representations;
VM guards see only a numeral. The compilation interface is a generated
pair relation, not a standalone compiler function or a proof translating
Lean syntax. Costs are compared at the five generated selectors, not at
arbitrary functions inhabiting `Resource`. No new axiom, trusted decision
operator, profile, release admission or hardware premise is used.

## Native checks and controls

Run from the repository root:

```sh
for n in MemoryIsa MemoryIsaLaws Snapshot SnapshotBound SnapshotCaller SnapshotClients; do
  ./form --check "FormLang/$n.form" || exit 1
done
```

Observed: all six passed. `SnapshotClients` checks an all-zero RAM with a
cached zero, a below-threshold store, a coherent read-only hit where skip
suffices, and two guarded VM iterations that charge only four instructions.
`snap_stale` refutes omitting the fence; `snap_unwritten` refutes fencing
alone. `snap_rival_built` and `snap_rival_meets` give a globally correct
competitor that skips setup only if the registers are already prepared.
`snap_primed`, `snap_rival_exact` and `snap_rival_tight` exhibit valid needed
inputs attaining the entire floor, including two instructions.

Observed negative controls: in a private copy of the sibling import closure,
check `SnapshotClients.form` after each single change, restoring before the
next. The unchanged copy passed. Each mutation exited 1 at the named proof.

| Change | First type-check failure |
| --- | --- |
| In `miFence`, preserve `miT s` instead of `miEmpty` | `mi_sound_fence` |
| In `miStore`, charge `zeroN` in the high arm too | `mi_sound_store` |
| In `snapshot`, replace `miFence` by `miSkip` | `snap_built` |
| In `snapMin`, raise the instruction floor from `w2` to `w3` | `snap_min` |
| In `snapGap`, change the instruction gap from `w2` to `w1` | `snap_gap` |
| In `vmSnap`, return `nilV` instead of `snapCost` | `vm_sim_snap` |
| In the statement of `snap_client_once`, demand `w8` instead of `w4` | `snap_client_once` |
