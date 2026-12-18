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

At `fe42da8f` this produced `Part000000.form` (58 theorems) and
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

### Port a collection

`--sweep` surveys tracked `FormLang/Architecture/ServiceResident*.lean`
modules. `--sweep-sys` surveys all tracked `FormLang/Sys/*.lean`, including
the generic staging library. Each command reports matches and refusals.
Pass a new directory to keep only the
**complete matched inventories** as Form sources:

```sh
out=$(mktemp -d)
python3 -Bu scripts/test-term-replay.py --sweep-sys "$out/sys" || exit 1
./form --check "$out/sys/FormLang.Sys.KImage/Part000000.form" || exit 1
python3 -Bu scripts/test-term-replay.py --sweep "$out/resident" || exit 1
for p in "$out/resident"/FormLang.Architecture.ServiceResident/Part*.form; do
    ./form --check "$p" || exit 1
done
```

A survey can take tens of minutes. Its exit status says whether it
finished, **not** that every module passed. Check the `match` and `reject`
lines. [An independent count](../scripts/PortInventory.lean) reads each
compiled module table, including the ones that failed extraction. A mismatch
with a successful port blocks publication. The survey reports the matched
theorem entries over this full denominator.

Resident modules run in up to three concurrent batches of 128. Sys
uses sequential batches of 24 to bound memory. Reports stay in Git path
order. Each matched inventory gets its own directory named after
the full module. A failed module contributes **nothing**, even if its first
parts checked. Only `.form` files are published, in one rename after the
survey. Keep the parent private and stable. The exporter refuses an
existing path or an empty set of matches.

To recheck the entire export in **one fresh KVM guest** after building the
[launcher](RESIDENT.md#linux-applications), pass the tree and compiler,
not the Lean environment. The longer limits allow for the full collection:

```sh
.lake/serverless/form-kernel --kvm --ticks 60000 --wall-ms 650000 \
  --file /form ./form --tree /proofs "$out/resident" \
  -- /bin/sh -ec 'for p in /proofs/*/Part*.form; do /form --check "$p"; done'
```

### What a successful port means

1. [The reference adapter](../scripts/TermReplay.lean) takes the statement
   **and proof** of every compiled theorem listed by the module, including
   private and generated ones. Constants, literals, projections and
   specialized eliminators can become explicit typed parameters. This is
   not a translation of all definitions or a replay of tactics.
2. The adapter first keeps definitions opaque and unfolds only as needed.
   If conversion stalls, it can retry with the types of the supplied
   arguments. Lean must check the **same function** against the whole
   proposed signature before it can be used. Data such as a trailing
   offset (0 to 32) can be specialized. Proofs remain actual arguments.
   For example, `n + i.succ` can be exposed as `(n + i).succ` without
   choosing a value for `i`. A known constructor can select its branch
   before the adapter copies all the branches of a dependent match. If the
   aligned attempt itself exhausts the expression budget, it can retry with
   shorter representations of integer casts and indexed lemmas. An open
   application may then be reused **within the same binder**, never in a
   sibling binder. Copies still count against the expanded size limit.
3. [PortProof.form](../scripts/PortProof.form) renders ordinary Form
   theorems. An oversized declaration first gets shorter local names and
   less whitespace. If needed, it shares repeated subterms using
   [transparent lets](FORM-LANGUAGE.md#explicit-scripts). A final retry
   can share operands across successive premises and the conclusion. The
   printer counts uses **after** sharing larger terms: a subterm used only
   once in a shared value no longer gets its own binding. This saves parser
   actions without changing the expanded proof. Variables must be in scope at
   the insertion point. The printer compares bytes, not just hashes, and keeps
   source and dependency names in comments.
   [The driver](../scripts/test-term-replay.py) packs
   whole declarations into parts. The installed `--proof-frame` checker
   must accept the generalized theorems.
4. Lean replays each part in an empty environment. The adapter compares
   each open parameter type, statement and witness in order, ignoring
   binder names and metadata, **not** substituting another proof of the
   same proposition. It restores the original dependencies, then checks
   a fresh theorem of the original type in the source module's environment.
   This last step needs trusted compiled Lean inputs. A standalone Form
   check alone does not establish that connection.

### Coverage and limits

`python3 -Bu scripts/test-term-replay.py --ports` checks 58 selected
modules (607 theorem entries, 25,458 typed parameter occurrences), both
checked-in examples, single and batch publication and negative controls.
For example, Form rejects a lookup operation substituted for indexing
evidence, a shifted offset in
[`Burst.unroll`](../FormLang/Architecture/ServiceResidentBurstLine.lean),
a missing successor in
[`Block.atIndex`](../FormLang/Architecture/ServiceResidentAdvanceBlocks.lean)
and zero substituted for a branch proof in
[`Abort.clock`](../FormLang/Architecture/ServiceResidentAbortBudget.lean).
It also rejects changing a shared operand in just one of two successive
[premises](../FormLang/Architecture/ServiceResidentResponsiveFirstBill.lean).

The [supplied-image proof](../FormLang/Sys/KImage.lean) is a separate
control. Replacing the fetch base `OUT` with zero only in the use of
`fetchW_load` leaves the theorem and the argument type unchanged. Linux
and QEMU TCG both rejected `M_T3_execution` and preserved the previous
719,480-byte frame. The generalized Form theorem still takes the loading
lemma as a parameter. It does not prove the premise about memory.

The `CirculateChannels` and `NotifySlice` cases originally exceeded the
524,288 parser-action limit even though their expanded proofs fit. Removing
single-use aliases let both complete inventories pass the same checks.

With the [printer](../scripts/PortProof.form) at `0638b900`, the survey
matched **1,307 of 2,267** module inventories. It retained all 1,252 matches
from 0.1.0, adding 55 complete inventories and 450 theorem entries. Counts
are per compiled module: generated names can occur in several module tables.

| Count | All surveyed modules | Complete matches |
| --- | ---: | ---: |
| Theorem entries, including private and generated | 19,237 | 8,071 |
| Distinct theorem names | 17,182 | 8,010 |

The matched entries used 433,423 typed parameter occurrences. The
[batch publisher](../scripts/test-term-replay.py) emitted 2,137 source files
(166,371,595 bytes); 226 use generated `let` bindings. We reused the compiled
inputs from the survey, ran the updated printer on all 1,693 extracted
packets, and repeated the Lean comparison for every changed or newly
accepted inventory. All 2,137 published parts passed a fresh Linux check.

The one-guest command above reported all 8,071 theorem checks in order,
without a Lean installation inside the guest. In a separate comparison on
[Form Kernel](RESIDENT.md#linux-applications) at `ef27d762`, each published
`--proof-frame` output matched Linux byte for byte on KVM and QEMU TCG
(1,599,860,920 bytes in total per backend). We reused comparisons for
1,620 byte-identical parts with matching source and frame digests, rerunning
both backends on the remaining 517. This is agreement on these inputs, not
a proof of hardware correctness or equivalence between proof kernels.

The other 960 modules stopped at an expression budget (541), native Form
check (315), unsupported packet or size limit (51), no theorems (24),
reference resource limit (20) or conversion budget (9).
These are the **first failures per module**, not a count of false theorems.

The [fixed service contract](../FormLang/Architecture/ServiceResident.lean)
now ports in five parts (26 theorem entries). This models the serial
protocol, **not** the general Linux application VM. In
[`Refill.extend`](../FormLang/Architecture/ServiceResidentRefillExtend.lean),
the witness carries the consumed prefix across a jump to the second
reader. When we changed the shared address from `0x11b400` to `0x11b408`,
Form rejected `M_T1_extend` and preserved the previous 962,504-byte frame
on Linux, KVM and TCG.

Extraction allows four universe variables and up to 1,024 dependencies
per theorem. Each of the two searches gets at most 40 attempts, each
bounded by 65,536 translation visits and 131,072 visits including copies.
A synthetic test checks 8,192 repeated uses of an open list value and
rejects 16,384 with no packet. A bundle has an
8 MiB input limit, 128 KiB per published source and a 16 MiB framed output
limit. Both kernels impose their own bounds. For example,
[AbortFlag](../FormLang/Architecture/ServiceResidentAbortFlag.lean) builds
in Lean, but `Abort.probe` hit the expression budget and `--port` produced
no directory. There are also [differences in universe conversion](FORM-KERNEL.md#native-term-extensions).
This is **not** a general Lean importer or proof of language inclusion.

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

## Kernel programs and their proofs

The [fixed serial service](RESIDENT.md#reproduce) and [paired guest](SERVERLESS.md#run-a-local-pair)
both compile [KernelReset.form](../FormLang/KernelReset.form). How do we know
those nine instructions clear the requested range at the stated cost?

1. Form checks the row theorem against the current image. Erasing a proof
   can leave the object unchanged, so the [build](../scripts/kernel/objects.py)
   also requires the reviewed claim and its successful check.
2. [Lean](../FormLang/Architecture/KernelArtifact.lean) checks the emitted
   little-endian ISA words. They must decode, reassemble canonically and equal
   the compilation of the [statement witness](../FormLang/Architecture/KernelLeaf.lean).
   Under the precondition there is a completed run, and **every** completed
   run satisfies the postcondition. For reset that includes the cleared range,
   preservation of the frame and exact cost.
3. The full x86 object, including the ABI, must match a separate reference.
   Only Form's output is linked. Distinct virtual registers can map to the same
   physical register, so ELF equality cannot replace the ISA check. The
   [linked image](ARCHITECTURE-COVERAGE.md#register-and-audit-a-procedure)
   has its own checks. This is not a general proof of native lowering.

Edit the maintained Form source or template. If the instructions intentionally
change, review the witness, preconditions, costs and linked code together.
Never use the candidate to regenerate its own reference.

Run `lean --run scripts/kernel/Imports.lean` to check import headers. A path
to `FormLang.Sys.Core` from the architecture, `Sys.K*` modules or x86 and
RV64 fixture entry points fails the check. `scripts/check-service-proofs.sh`
includes it and the [resident axiom audit](../scripts/kernel/Audit.lean).
The full [service suite](SERVERLESS.md) (`scripts/check-serverless.sh`) passed
in a clean build with both `FormLang/Sys/Core.lean` and its compiled module
absent. This removes the staging dependency, **not Lean**, from those builds.

## Sys code generation

[Sys](../FormLang/Sys/Core.lean) remains available for staging. Import
`FormLang.Sys.Core` explicitly if you use `Sys.gen`. Kernel clients now use
`Stmt` directly, for example `compile KScrub.scrub` instead of
`compile (gen KScrub.scrub)`. [Architecture.Certified](../FormLang/Architecture/Core.lean)
takes an action-indexed family of statements. The [text compiler](../FormLang/Stage2/Pipeline.lean)
also has a direct statement proof. [pipeline_gen](../FormLang/Stage2/Bootstrap.lean)
separately proves equality with the staged compiler, including the end cursor.

[Execution rules](../FormLang/Sys/Exec.lean) describe the statement, not the
generator. Use `simp_cost` or the
[Std.Do bridge](../FormLang/Sys/Wp.lean) `sys_of_do` on straight-line code.
For a loop with `n` iterations and fixed body cost `c`, `while_exact` charges
`n * (brC + c + brC) + brC` given a decreasing invariant.
`sys_correct` uses `compile_correct` to preserve final state
and exact cost on the small `Isa`. [compile_iff](../FormLang/Backward.lean)
needs `AsmWF` for the reverse implication. [source_to_binary](../FormLang/Sys/Encode.lean)
uses a separate instruction image, not self-modifying code.

For disjoint buffers [bulkCopy_isa](../FormLang/Sys/BulkCopy.lean) charges
`6 + 7n` instructions, `n` loads, `n` stores and `2n + 1` branches.
[bulkCopy_store_optimal](../FormLang/Sys/Lower.lean) proves the store floor
on hard inputs, not every input. The [Sys snapshot](../FormLang/Sys/RootMark.lean)
uses four instructions including one load, store and flush each. The separate [ISA.Snapshot](../FormLang/Snapshot.lean)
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
