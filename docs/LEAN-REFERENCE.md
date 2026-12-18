# Lean reference proofs

Use [FormLang](../FormLang.lean) to check the reference models. A Lean result
is not automatically a [native Form proof](FORM-HOST.md#follow-a-proof), a claim about
physical hardware or [permission to publish](RUNTIME-RELEASE.md).

## Building and checking proofs

From the repository root with [the pinned Lean toolchain](../lean-toolchain):

```sh
lake build
lake env lean Audit.lean
scripts/check-proof.py FormLang/Sys/Tso.lean
```

[Audit.lean](../Audit.lean) **prints** axiom dependencies of selected results.
Inspect them for `sorryAx` and anything beyond `propext`, `Classical.choice`
and `Quot.sound`. It enforces that allowlist for the two statistics namespaces.
[Levenshtein](../FormLang/Levenshtein.lean) enforces it on its listed roots
during the build. Neither check validates the models' premises.

After building imports, substitute your edited files in the last command.
It times proof commands synchronously, warns at 500 ms and flags times over
2 s. `--profile` also reports 100 to 499 ms proofs. These are checker times, not program
costs. Build experiments explicitly, outside the normal import graph.

For reproducible comparisons see [RV64 IPC](../pilot/ipc-roundtrip/README.md),
[x86 leaves and timing](../pilot/x86/README.md), [instruction fusion](../pilot/x86/README.md#instruction-fusion),
[UTF-8](../experiments/utf8/README.md) and [edit distance](../experiments/levenshtein/README.md).
Keep measurements separate from proved bounds.

## Port a theorem inventory

For a small [explicit term](FORM-LANGUAGE.md#porting-explicit-terms) use
`./form --port`. For an existing Lean module with tactics, start from the
**elaborated proofs**, not a line-by-line translation. Two generated modules
are checked in. Recheck them directly, without installing Lean:

```sh
./form --check FormLang/XpsTiming.form
./form --check FormLang/ResidentAgenda.form
```

* [XpsTiming](../FormLang/XpsTiming.form) ports [both timing theorems](../FormLang/Hardware/TimingBoundary.lean)
  as `M_T0_ranking` and `M_T1_bounds` with 51 typed parameters in total.
  It proves neither a measured speedup nor the premises of the comparison.
  [XpsBounds](../FormLang/XpsBounds.form) is a separate, native Form model.
* [ResidentAgenda](../FormLang/ResidentAgenda.form) ports [two induction proofs](../FormLang/Architecture/ServiceResidentAdvanceAgenda.lean)
  with 81 typed parameters in total. `M_T0_append` combines two aligned
  agendas. Given an entry at an index, `M_T1_atIndex` recovers the matching
  rows, suffix decomposition and ticket at that index.

To regenerate them, use a trusted Linux x86-64 checkout with the pinned
toolchain, Lake, Python 3 and GNU binutils:

```sh
out=$(mktemp -d)
python3 -Bu scripts/test-term-replay.py --port FormLang.Hardware.TimingBoundary "$out/timing"
cmp "$out/timing/Part000000.form" FormLang/XpsTiming.form
python3 -Bu scripts/test-term-replay.py --port FormLang.Architecture.ServiceResidentAdvanceAgenda "$out/agenda"
cmp "$out/agenda/Part000000.form" FormLang/ResidentAgenda.form
```

Use a **new** output directory in an existing, stable private parent. The
driver builds the selected module and checks every part before publishing
the Form sources together. It refuses an existing destination or a partial
inventory. The number in each `Part*.form` filename is the zero-based
index of its first theorem, **not** the part number. For example:

```sh
out=$(mktemp -d)
python3 -Bu scripts/test-term-replay.py --port FormLang.Architecture.ServiceResidentEnrollDecode "$out/enroll"
for src in "$out/enroll"/Part*.form; do ./form --check "$src" || exit 1; done
```

At `16b5dfa0` this produced `Part000000.form` (58 theorems) and
`Part000058.form` (25), with 1,927 typed parameter occurrences in all.
One example in the second part is [`decode_width`](../FormLang/Architecture/ServiceResidentEnrollDecode.lean):
if decoding succeeds, the instruction consumes at least one byte, at most
12 and no more than the input length. The two proof frames totaled
1,263,376 bytes and matched byte for byte on Linux and under both
[Form Kernel backends](RESIDENT.md#linux-applications). After building the
launcher, run the same checks in a disposable guest without Lean:

```sh
.lake/serverless/form-kernel --file /form ./form --tree /proofs "$out/enroll" \
  -- /bin/sh -ec 'for p in /proofs/Part*.form; do /form --check "$p"; done'
```

What a successful port means:

1. [The reference adapter](../scripts/TermReplay.lean) enumerates every
   theorem declaration owned by the compiled module, including generated
   and private theorems. It takes the statement **and the proof term**,
   giving each theorem an explicit telescope of typed dependencies. These
   can include constants, literals, projections and specialized eliminators.
   It can expose definitions, reduce constructor cases, list operations
   and literal decisions, and specialize data arguments while retaining
   proof premises. For example, it can specialize a trailing offset
   `k` from 0 to 32 in a lemma applied to two to eight natural numbers,
   leaving the other coordinates generic. It can then reduce `n + k` to
   `k` successors of `n`. It does not replay tactics or port all implementations.
2. [PortProof.form](../scripts/PortProof.form) turns the PF1 packet into
   ordinary Form declarations. [The driver](../scripts/test-term-replay.py)
   groups complete declarations into parts and calls the installed compiler's
   `--proof-frame`. The native kernel must accept the generalized theorems.
3. Lean replays each frame in an empty environment. The adapter compares
   each open interface, statement and witness with the translated expressions
   in order, ignoring binder names and metadata, not treating all proofs of a
   proposition as interchangeable. It then restores the actual dependencies
   and asks the Lean kernel to check a fresh theorem of the original type.
   This last step requires the trusted source environment. A standalone
   Form check alone cannot establish the connection to that environment.

`python3 -Bu scripts/test-term-replay.py --ports` checks 26 selected
modules (365 theorems at `16b5dfa0`), byte-for-byte regeneration of both
checked-in examples and negative controls. For example,
replacing the lawful indexing witness with the lookup operation still
produces syntactically valid source, but Form rejects `M_T1_atIndex`.
In [`Burst.unroll`](../FormLang/Architecture/ServiceResidentBurstLine.lean),
incrementing a cancellation argument also leaves a well-formed natural
number, but the resulting proof fails type checking.

`--sweep` reports successes **and refusals** for tracked
`FormLang/Architecture/ServiceResident*.lean` files; it does not publish
sources. A successful sweep exit means the survey finished, not that every
module passed.

At `16b5dfa0` the sweep matched **547 of 2,267** inventories (2,997
theorems, 93,281 typed parameter occurrences). It retained all 494
matches at `e737cdef` and added 53 modules containing 745 theorems.
This compares complete theorem inventories, not identical generalized
interfaces: `PacketResult` and `WeaveTimeout` each gained one parameter.

The other 1,720 stopped at an expression budget (859), native Form check
(481), conversion budget (253), packet limit or unsupported form (99), no
theorem declarations (24) or reference resource limit (4). These are first
failures per module, not counts of false theorems.

Extraction admits up to four universes and 1,024 dependencies per
theorem, 40 conversion attempts and 65,536 expression visits per attempt.
The bundle has an 8 MiB input limit, 128 KiB per generated source and 16 MiB
framed output limit. Both kernels still enforce their own limits. For
example, [AbortBudget](../FormLang/Architecture/ServiceResidentAbortBudget.lean)
builds in Lean, but its translation failed Form type checking and `--port`
left no output directory. There are also [differences in universe
conversion](FORM-KERNEL.md#native-term-extensions). This is **not** a
general Lean importer or proof of language inclusion.

## Costs and refinement

Start with the interface, preconditions, observation and competitors.
[Core](../FormLang/Core.lean) threads state through operations and adds
resource vectors pointwise (`cost_seq`). `Impl.compile_sim` preserves the
abstract result and exact cost. That alone does **not** transfer optimality.
[Impl.Complete](../FormLang/Optimal.lean) requires every abstract state to
be represented and every lower program to have an upper counterpart with
the same visible effect at no greater cost. `Impl.optimal_transfer` and
`Tower.optimal_on_machine` use this extra hypothesis. Hiding a useful choice
can break it, as in [Tradeoff](../FormLang/Tradeoff.lean).

For a [certified function](../FormLang/Surface.lean), prove correctness and
exact cost, then show either that the cost attains a valid lower bound on
every resource (`Fn I .full`) or that no correct rival dominates it
(`.pareto`). `FnEvidence` alone is insufficient. Try `potential_bound` for
a floor or `WithinGap` for a residual gap. Include crossing costs and pass
hypotheses before using [shipped_optimal](../FormLang/Boundary.lean).
[Distance and AVX2](LEVENSHTEIN-RELEASE.md) illustrate why floors on distinct
interfaces do not add up to a whole-program minimum.

## Assumption audits

Use [Bound.audit](../FormLang/BoundLedger.lean) on a restricted lower bound
and `Claim.audit` on a logical implication. They check supplied evidence
per occurrence, including repeated names. Without evidence the status is
`unresolved`.

| Status | Removing one competitor rule | Removing one claim premise |
|---|---|---|
| `necessary` | A correct rival obeys the other rules and beats the floor in some state and resource | The others hold but the conclusion fails |
| `unnecessary` | The floor still holds | The others imply the conclusion |
| `environmental` | Every correct program satisfies the rule | The premise holds |

A nonempty environmental source label records provenance, not fidelity.
`Bound.claim` asks about the **unrestricted** floor under universal admission,
not the necessity of a restriction. `FnEvidence.audit` can dismiss extra
rules given an unrestricted bound, not limits built into the interface.
Use `Reviewer.reduce` rather than deleting all redundant rules together.
It rechecks after each deletion and returns `none` for unresolved evidence.
`Reduced.irredundant` means inclusion-minimal, not fewest rules.

Run the [review examples](../scripts/BoundLedger.lean) and
[benchmark audit](../experiments/levenshtein/gap/README.md#assumption-ledger):

```sh
lake build FormLang FormLang.Experiments.MyersLedger
scripts/check-proof.py scripts/BoundLedger.lean FormLang/Experiments/MyersLedger.lean
lake env lean --run experiments/levenshtein/gap/Assumptions.lean
```

## Sys code generation

[Sys](../FormLang/Sys/Core.lean) runs Lean at compile time. `Eval` describes
the emitted `Stmt`, not the generator. Use `simp_cost` or the
[Std.Do bridge](../FormLang/Sys/Wp.lean) `sys_of_do` on straight-line code.
For a loop with `n` iterations and fixed body cost `c`, `while_exact` charges
`n * (brC + c + brC) + brC` given a decreasing invariant.
`sys_correct` uses `compile_correct` to preserve final state
and exact cost on the small `Isa`. [compile_iff](../FormLang/Backward.lean)
needs `AsmWF` for the reverse implication. [source_to_binary](../FormLang/Sys/Encode.lean)
uses a separate instruction image, not self-modifying code.

For disjoint buffers [bulkCopy_isa](../FormLang/Sys/Examples.lean) charges
`6 + 7n` instructions, `n` loads, `n` stores and `2n + 1` branches.
[bulkCopy_store_optimal](../FormLang/Sys/Lower.lean) proves the store floor
on hard inputs, not every input. The Sys snapshot's four instructions include
one load, store and flush each. The separate [ISA.Snapshot](../FormLang/Snapshot.lean)
uses a page table and TLB. `optimal_resources` excludes instructions and
requires `Needed`. Do not mix these models or infer
[tenant isolation](THEOREM.md) from compilation alone.

For the independent Lean and QEMU RV64 development compiler cross-check,
run `scripts/bootstrap.sh --check-reference` with the
[reference prerequisites](M1-IO.md#reproduce-from-the-checkout-root). Reproducing a
[native fixed point](M1-IO.md#native-fixed-point) is not a proof about
every host.

## Workload evidence

`import FormLang.Statistics` gives exact rational risk comparisons on finite
weighted laws with positive total weight. The caller justifies the population,
independence and provenance. Union bounds do not require independence.
[Qualified.guarantee](../FormLang/Statistics/Admission.lean) needs an existing
`Released` proof, fresh applicable evidence and a link to the objective
in every allowed world. It installs no monitor.

In [ServiceStatistics](../FormLang/Architecture/ServiceStatistics.lean),
`cost_bound` charges at most `19 * code.length + 1459` modeled instructions
for five compiled bodies given readiness and execution. `p99` and `disclosure`
bound the 99th percentile at 2,675 if at most 1% of the weight is on jobs
longer than 64 code words. This is the sole workload premise in the ledger.
Separately, `clean299` bounds the chance of a false
announcement at 5% for a rule that requires 299 short jobs in 299 independent
draws at the modeled rate. For this test 298 do not suffice. This is not posterior
confidence, a license for arbitrary stopping or a wall-time bound.

```sh
scripts/check-proof.py FormLang/Statistics/*.lean FormLang/Architecture/ServiceStatistics.lean
```
