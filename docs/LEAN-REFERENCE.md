# Legacy Lean proofs (frozen)

> Lean is frozen. Form is built, proved and checked end to end in Form.
> Do not add or edit Lean. `scripts/check-lean-frozen.py` rejects new or
> changed `.lean` files. Port results to Form, then delete the Lean file and
> run `scripts/check-lean-frozen.py --prune`. If Form lacks a needed proving
> ability, add it to Form. Progress is tracked as M5 in [the roadmap](COMPLETION.md).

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

[Audit.lean](../Audit.lean) prints the dependencies of selected results.
The [standard M4 gate](../scripts/check-m4.sh) requires one report per
`#print axioms` line, including repeats, for both this file and
[M4Repair](../scripts/M4Repair.lean). It rejects missing, extra or nonstandard
reports. The only allowed dependencies are `propext`, `Classical.choice`
and `Quot.sound`. Audit.lean itself enforces that allowlist for every
theorem under
`FormLang.Statistics`, `FormLang.Architecture.ServiceStatistics`,
`FormLang.KernelLevel`, `FormLang.Backend.KernelPrint`,
`FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority` and
[`FormLang.Backend.X64.UserLink`](M2-CACHE.md#check-a-linked-faulting-user-copy).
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

To recheck a whole collection in **one fresh QEMU TCG guest**, build the
[launcher](RESIDENT.md#linux-applications) and bind the exported files and
compiler, not the Lean environment. The longer limits allow for the full
collection. Substitute `"$out/sys"` for `"$out/resident"` to check Sys.

```sh
.lake/serverless/form-kernel --tcg --ticks 360000 --wall-ms 3600000 \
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
   before the adapter copies all the branches of a dependent match. For a
   match on a pair, the adapter can pass the two projections to the original
   branch without evaluating the pair. For a generated literal match on Nat,
   it can remove the transport when the standard decider compares equal
   closed numerals. A retry can also use a branch lambda's checked type in
   the recursor signature. The branch itself is still required.

   If a dependent application like `h (read owner next)` gets stuck, the
   adapter can lift `fun h owner next => h (read owner next)`. Lean checks
   the lifted function. The Form proof must supply `h`, `owner` and `next`,
   not just a parameter for the result. If the aligned attempt exhausts
   the expression budget, it can retry with shorter representations of
   integer casts and indexed lemmas. An open
   application may then be reused **within the same binder**, never in a
   sibling binder. Copies still count against the expanded size limit.

   A projection can also get stuck if its input was abstracted first.
   When a single unfolding of `make x y` exposes a record constructor,
   an aligned attempt can lift `fun x y h => h (make x y)`. The record inputs
   and the theorem `h` are still supplied separately. A late retry can inline
   a concrete data record, reduce the left operand of a nested list append
   one charged step at a time, or keep the actual quantified motive of a
   symbolic splitter. These are general retries within the same 40-attempt
   limit. They do not raise the expression or parser budgets.
3. [PortProof.form](../scripts/PortProof.form) renders ordinary Form
   theorems. An oversized declaration first gets shorter local names and
   less whitespace. If needed, it shares repeated subterms using
   [transparent lets](FORM-LANGUAGE.md#explicit-scripts). A retry
   can share operands across successive premises and the conclusion. The
   printer counts uses **after** sharing larger terms: a subterm used only
   once in a shared value no longer gets its own binding. This saves parser
   actions without changing the expanded proof. Variables must be in scope at
   the insertion point. The printer compares bytes, not just hashes, and keeps
   source and dependency names in comments. If sharing still overflows and
   the compact term alone exceeds 128 KiB, a last retry gives the dependency
   binders distinct two-byte names instead of `d0`, `d1`, etc. The same
   names appear at their uses and in the comments. The size limit still
   includes the comments.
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

`python3 -Bu scripts/test-term-replay.py --ports` passed **80 of 80
required inventories** (1,235 theorem entries, 56,263 typed parameter
occurrences) at `5ffa2584`. This regression set includes 24 of the 47 Sys
matches below (643 entries and 32,689 typed parameter occurrences). Do not
add the totals. The
[resident suite](../scripts/check-resident.sh) runs this gate, including
both checked-in examples, single and batch publication, and negative
controls. A truncated inventory fails even if every supplied theorem checks.

The gate includes [reset](../FormLang/Sys/KScrub.lean),
[allocation](../FormLang/Sys/KCarve.lean), [scheduling](../FormLang/Sys/KReady.lean),
[guest execution](../FormLang/Sys/KGuest.lean), [admission](../FormLang/Sys/KAdmission.lean)
and the [dispatch](../FormLang/Architecture/BootDispatch.lean) and
[allocation](../FormLang/Architecture/BootCarve.lean) boot plans.
These seven ports account for 190 entries and 7,121 typed parameter
occurrences. Comparing the compiled modules before and after simplifying
the proofs (`0fc8f9b9` to `4d4c2892`) gave identical types for all 142
original named declarations, including 52 theorems. All 81 definition
bodies and 13 constructor types also matched. No original named declaration
gained an axiom dependency.

The following eleven Sys inventories failed with the `894dbdea` adapter
and printer. All are now required by `--ports`. The same Lean modules
were used on both sides, without editing their proofs.

| Sys module | Theorem entries | Typed parameter occurrences |
| --- | ---: | ---: |
| [KBitset](../FormLang/Sys/KBitset.lean) | 18 | 992 |
| [KPartition](../FormLang/Sys/KPartition.lean) | 46 | 2,425 |
| [KReadyProgressBatch](../FormLang/Sys/KReadyProgressBatch.lean) | 70 | 4,884 |
| [KReadyProgressScan](../FormLang/Sys/KReadyProgressScan.lean) | 32 | 2,427 |
| [KResident](../FormLang/Sys/KResident.lean) | 19 | 287 |
| [KResidentIntakeAccount](../FormLang/Sys/KResidentIntakeAccount.lean) | 7 | 393 |
| [KResidentOffer](../FormLang/Sys/KResidentOffer.lean) | 15 | 823 |
| [KServiceABI](../FormLang/Sys/KServiceABI.lean) | 39 | 1,201 |
| [KServiceDeviceImage](../FormLang/Sys/KServiceDeviceImage.lean) | 9 | 386 |
| [KServiceMailboxBounds](../FormLang/Sys/KServiceMailboxBounds.lean) | 5 | 467 |
| [KServiceWordImage](../FormLang/Sys/KServiceWordImage.lean) | 16 | 551 |
| **Additional required inventories** | **276** | **14,836** |

Nine previously failed the Form check. Replaying the rejected parts with
both the 0.3 and 0.4 checkers still failed. The old printer refused the
packets for `KResidentIntakeAccount` and `KServiceABI` before checking.
In the latter, the packet for `History.refines._proof_1_2` was identical
in both runs. With 239 short dependency names the declaration fits in
128,984 bytes, including the comments. Two other generated match proofs
in that module also needed the adapter changes.

Two controls change a single argument in a witness, not its statement:

* Use zero instead of `OUT` in `fetchW_load` in the
  [supplied-image proof](../FormLang/Sys/KImage.lean). The loading lemma
  is a parameter, not a fact about memory established by this port.
* Count one load instead of two in the idle case of `KReady.scan_spec`.
  A blocked probe reads both the link and the flag.

Both Linux and QEMU TCG rejected the edits in `M_T3_execution` and
`M_T5_spec`, preserving the previous 719,480-byte and 1,001,224-byte
frames. Other controls substitute lookup for indexing evidence, shift an
offset in [`Burst.unroll`](../FormLang/Architecture/ServiceResidentBurstLine.lean),
drop a successor in [`Block.atIndex`](../FormLang/Architecture/ServiceResidentAdvanceBlocks.lean),
replace a branch proof in [`Abort.clock`](../FormLang/Architecture/ServiceResidentAbortBudget.lean)
with zero or change just one of two [shared premises](../FormLang/Architecture/ServiceResidentResponsiveFirstBill.lean).

Two more controls select the branch for `1` instead of `0` in
[`seed`](../FormLang/Sys/KReadyProgressBatch.lean) and replace an inner
[`Query.read`](../FormLang/Sys/KReadyProgressScan.lean) owner with the
outer owner, also a Nat. Linux, direct KVM and QEMU TCG rejected the
single-byte proof edits at `M_T45_1` and `M_T11_eq`, respectively. The
previous 1,012,792-byte and 495,048-byte frames stayed byte-identical.

Four more Sys modules failed the Form check in the previous survey and
are required from `bfa07bda` onward. None of their Lean proofs changed.
The controls below change only a witness, not its statement.

| Sys module | Theorem entries | Typed parameter occurrences | Wrong argument | Rejected at |
| --- | ---: | ---: | --- | --- |
| [KInvoke](../FormLang/Sys/KInvoke.lean) | 17 | 1,040 | Reset from the state before guest execution | `M_T16_contract` |
| [KReadyProgressRounds](../FormLang/Sys/KReadyProgressRounds.lean) | 41 | 2,499 | Front fragment instead of tail | `M_T38_join` |
| [KServicePacketAccess](../FormLang/Sys/KServicePacketAccess.lean) | 38 | 2,811 | Exchange the two length bytes | `M_T31_path` |
| [KServiceRecovery](../FormLang/Sys/KServiceRecovery.lean) | 66 | 2,498 | Prepare instead of grant | `M_T0_2` |
| **Additional required inventories** | **162** | **8,848** | | |

Linux, direct KVM and QEMU TCG rejected each edit at the stated declaration.
The previous frames (1,427,352, 529,800, 611,544 and 677,048 bytes in table
order) remained byte-identical on all three backends.

A separate 1,024-dependency test compares the emitted postfix operands
to an independent sequence. The proof leaves have the same type, so a
type check alone would not detect a swapped reference.

#### Whole-module surveys

Only **complete** matches contribute to the numerators and typed parameter
totals. Entries include private and generated theorems. A name can occur
in several module tables. The Form 0.5.0 survey at `fea65615` gives:

| Scope | Modules matched / surveyed | Theorem entries matched / total | Typed parameter occurrences |
| --- | ---: | ---: | ---: |
| All Sys | 47 / 157 | 846 / 6,840 | 40,892 |
| Of which `Sys.K*` | 40 / 100 | 757 / 3,158 | 37,834 |
| Sys portion of the resident audit | 20 / 41 | 369 / 1,080 | 19,069 |

The other 110 Sys modules first stopped at the expression budget (74),
conversion budget (18), Form check (13), empty inventory (3) or unsupported
packet (2). The earlier `bfa07bda` survey covered 156 modules and 6,835
entries. All of its matches, rejected modules and first refusals reproduced.
The new [Sys.Release](../FormLang/Sys/Release.lean) inventory adds five
entries but stops at `inline_release` on the conversion budget. A separate
[native release proof](../FormLang/SysRelease.form) is not a port of that
whole inventory.

All 43 matches from the 0.4.0 survey (684 theorem entries,
32,044 typed parameter occurrences) also passed the previous witness matcher
from `9d3648ef` built with the pinned Lean 4.36.0. All 164 earlier source
parts and their frames are byte-identical. This compares the successful
ports, not a second survey of all refusals under the previous checker.

**Historical comparison.** The last joint Sys and resident survey at
`4d4c2892` gave the following counts. Do not combine its resident data with
the newer Sys results as though the full resident inventory was rerun.

| Scope | Modules matched / surveyed | Theorem entries matched / total | Typed parameter occurrences |
| --- | ---: | ---: | ---: |
| All Sys | 32 / 156 | 408 / 6,835 | 17,208 |
| Of which `Sys.K*` | 25 / 100 | 319 / 3,158 | 14,150 |
| `Architecture.ServiceResident*` | 1,390 / 2,267 | 8,577 / 19,237 | 484,574 |
| Sys portion of the resident audit | 13 / 41 | 119 / 1,080 | 5,258 |
| **Fixed resident audit (two preceding rows)** | **1,403 / 2,308** | **8,696 / 20,317** | **489,832** |

The [audit](../scripts/kernel/Audit.lean) includes `KReady*`, `KResident*`
and `KServiceRecovery*` from Sys. Do not add all of Sys to the audit.
Its 30,707 audited declarations include non-theorems. These figures do not
measure how much of the service can be verified without Lean.

| First refusal in each excluded module | All Sys | `ServiceResident*` |
| --- | ---: | ---: |
| Expression budget | 77 | 377 |
| Native Form check | 27 | 279 |
| Conversion budget | 13 | 94 |
| Unsupported packet or size limit | 4 | 80 |
| No theorems | 3 | 24 |
| Reference resource limit | 0 | 23 |

These are not counts of false theorems. For example, the `CirculateChannels`
and `NotifySlice` inventories originally reached the 524,288 parser-action
limit. Removing single-use aliases let both pass without raising it.

#### How the earlier surveys changed through `4d4c2892`

Both surveys retained every module matched at `0100be51` (23 Sys and
1,252 `ServiceResident*`). The Sys survey grew from 153 to 156 modules,
but all nine new matches were in the original set.

At `041a7343`, before the proof edits, 27 of the 156 Sys modules matched.
All five Sys leaves above hit the expression budget. They now contribute
156 entries. The total across the same 156 modules fell from 7,001 to
6,835 as private lemmas and generated equations changed.

To isolate the [adapter](../scripts/TermReplay.lean) changes from
the proof changes, we also ran the adapter from `8ebde55f` on the compiled
inputs from `4d4c2892` with the same printer and native checker. The
control grouped inputs in batches of 16 and checked each match in its own
Lean environment. It covered both the accepted and rejected modules.
Neither survey lost an earlier match.

| Scope | Earlier adapter: modules / entries | At `4d4c2892`: modules / entries | Additional entries |
| --- | ---: | ---: | ---: |
| Sys | 28 / 347 | 32 / 408 | 61 |
| `ServiceResident*` | 1,307 / 8,071 | 1,390 / 8,577 | 506 |

The earlier adapter hit the expression budget in `Lower` and failed the
Form check for `KCarve`, `KServiceAckWire` and `KServiceMailboxCancel`.
Of the 138 resident additions since `0100be51`, it already matched 55.
The remaining 83 (51,151 typed parameter occurrences) stopped at the
expression budget (46) or the Form check (37). In a separate comparison
of the seven refined ports, it accepted five (153 entries), missing
`KCarve` and `BootDispatch`. The boot plans are outside both surveys.

#### Standalone checks

For the **47 matched Sys inventories**, Form 0.5.0 produced the same proof
frames on Linux, direct KVM and QEMU TCG. Each guest checked all 846
theorem entries in order without Lean. The 205 parts comprised 18,629,331
source bytes. The concatenated frames totaled **208,423,672 bytes** per
backend, SHA-256 `3147d66fc5494300cb9e7e9f4ebeabc205577102fcfcfcbf0c9b3e335945ece0`.
Restricting that stream to the previous 43 matches gives the same
152,402,912 bytes as 0.4.0, SHA-256
`53bd7d17470e40caad9f2c9905419363eace6117799d782b3c95417409ac0900`.
This checks the published parts, not the full Lean dependency environments.
To compare the streams using the `sys` directory from the survey above:

```bash
(
  set -eu
  export LC_ALL=C
  for p in "$out"/sys/*/Part*.form; do
    ./form --proof-frame "$p" "$out/frame" >&2
    cat "$out/frame"
  done >"$out/linux.bin"
  sha256sum "$out/linux.bin"
  for backend in kvm tcg; do
    .lake/serverless/form-kernel "--$backend" --ticks 360000 --wall-ms 3600000 \
      --output-bytes 268435456 --file /form ./form --tree /proofs "$out/sys" \
      --elf /bin/cat /bin/cat -- /bin/sh -ec '
        for p in /proofs/*/Part*.form; do
          /form --proof-frame "$p" frame >&2
          /bin/cat frame
        done' >"$out/$backend.bin"
    cmp "$out/linux.bin" "$out/$backend.bin"
  done
)
```

At `4d4c2892` a fresh QEMU TCG guest per collection reported all 408 and
8,577 theorem checks in order, without Lean in the guest. In separate
batches, Linux and [Form Kernel](RESIDENT.md#linux-applications) under
TCG produced identical `--proof-frame` bytes for every part:

| Published collection | Form files | Source bytes | Frame bytes per backend |
| --- | ---: | ---: | ---: |
| Sys | 86 | 7,148,890 | 69,587,216 |
| `ServiceResident*` | 2,398 | 190,579,141 | 1,921,933,280 |

We reran all Sys comparisons and reused the resident comparisons only after
checking that the sources, compiler, launcher and guest image were byte
identical. This is agreement on those inputs, not hardware qualification
or a proof that two kernels are equivalent. The earlier KVM comparison of
the resident survey covered the 8,071-entry collection, not its later additions.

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

1. Run `./form --check --kind rows FormLang/KernelReset.form` without Lean. In addition
   to both row claims, [reset_contract](FORM-MATH.md#reset-a-range-of-words)
   proves termination, the exact range and frame, and all five resource
   counts on the decoded Form ISA. The [build](../scripts/kernel/objects.py)
   requires the reviewed claims and a successful check for each. Erasing a
   claim can leave every object byte unchanged.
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

At `4d4c2892` the compiled Sys tables contained 49 definitions in ten
modules returning the literal builder type, down from 99 in 33 modules at
`0100be51`. None of those definitions or direct references to `Sys.gen`
in types or values remained in `Sys.K*`. This count does not unfold aliases
or count distinct executables. The import check above also covers indirect
dependencies.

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
