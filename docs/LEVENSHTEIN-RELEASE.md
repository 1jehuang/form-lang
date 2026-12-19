# Levenshtein proofs and AVX2 review

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

**Not approved for publication.** Only `demo-copy/toy-v6/exact-scope` is
[registered](../config/runtime-policies.json). Neither `Released` proofs nor
technical review authorize the [proposed AVX2 release spec](../config/review/vertical-avx2-v1.json).
See [release rules](RUNTIME-RELEASE.md).

Use `lake build` and `import FormLang` for [FormLang.Levenshtein](../FormLang/Levenshtein.lean).
The `Fn … .full` results `distance_optimal`, `schedule_optimal` and
`vertical_optimal` have **different competitors and units**. Their costs do
not add up to a whole-program minimum. The parallel native Form proofs are
constructive relations in `Prop`, not extracted Lean functions.

## Rolling rows

[runDistance_eq](../FormLang/Levenshtein/Distance.lean) equates byte-list
rolling rows with the independent unit-cost edit recurrence. `distanceFn m n`
attains `pending rows * n` interior cells, `m*n` on a fresh request. The
result port opens only after the last row. Productive advances cost one
width each. Guards, terminal stutters and restarting the same input are free,
but restart discards progress. This is a floor for the row interface, **not**
a quadratic lower bound on edit distance. Storage and control are not priced.

In [native Form](../FormLang/Distance.form), supply `DGenerated` for both
finite words and `DEq` for every alphabet pair. `d_total` constructs a
rolling score, `d_correct` converts it to scalar `DEdit`, and `d_equal`
and `d_unique` give agreement. `DValid` observes all target suffixes, not
unused row tails. [d_rows and d_fresh](../FormLang/DistanceGrid.form)
attain the floor. `d_exact` covers Next-only traces, `d_lower` every finite
read even with permitted restarts, and `d_observed` needs a valid row.
`DistanceClients` rejects wrong cells and free reads.

## Nine-word tables

[Schedule.runNine_spec](../FormLang/Levenshtein/Schedule.lean) requires
preserving prior output and appending a **fresh** suffix containing exactly
the keyed distances `i < j` for nine words. Equal words and repeated scores
are allowed. Order and duplicate entries do not change membership, but every
emission costs a query. No existing table earns credit. Four slots per round
force **36 queries and nine rounds** on every input. Pairing each word with
its four cyclic predecessors attains both bounds using `runDistance`.
[MyersOracle.nine](../FormLang/Levenshtein/Oracle.lean) is a separate
worst-case result for opaque inputs.

In Form, [nine_schedule](../FormLang/NineSchedule.form) constructs scores
from rolling witnesses for nine generated words with `DEq`.
[nine_optimal](../FormLang/NineOptimal.form) uses the same `NinePost` but
allows rivals arbitrary choices of keys and values. The proof charges one
emission per distinct required key and `queries ≤ 4 * rounds`. `NineReject`
and `NinePrior` test missing keys, wrong scores and prior credit. Check
files separately to keep each proof within the native checker budget:

```sh
./form --check FormLang/DistanceClients.form
for file in FormLang/Nine*.form; do ./form --check "$file" || exit 1; done
```

## Inline AVX2 block

Given `A = ~PH`, `B = MH`, `X = Eq | Mv` with `B & A = B`, compute
`M = X & ~A` and `P = ~(X | ~A) | B` bitwise. [Vertical.generator](../FormLang/Levenshtein/Vertical.lean)
can inspect the existing prefix but not future inputs. YMM6,5,3 hold A,B,X.
It writes fresh `(P,M)` destinations and preserves all other projected
registers. The four tested pairs are `(0,1)`, `(9,10)`, `(11,12)`, `(7,8)`.
`verticalBlock` packages a **3-instruction, 12-byte** update. It has no data
access, stack or return. Do not call it as a function.

Competitors use bare VEX2/VEX3 register-only 256-bit VPAND, VPANDN, VPOR
or VPXOR. The decoder must consume the entire stream before entry. Failure
means no modeled execution, not that an unchecked prefix is safe. Assume
the same enabled vector state, immutable code and normal completion as
for the leaf below.

**Why three?** One legal input contains all six valid bit triples in one
lane. Its initial columns are 15, 3, 42 and 0. Neither output is present.
Even granting M = 32 for free, no single gate makes P = 7 from these five
columns. Two gates cannot produce both observations. Each costs at least
four bytes. Three VPANDNs attain both minima.

## Callable AVX2 leaf

[VerticalCall.certificate](../FormLang/Levenshtein/VerticalCall.lean)
proves `Runtime.Released` for `verticalCall` from entry through near `RET`,
**5 instructions, 17 bytes**:

```text
c5 fd df da  c5 f5 df ca  c5 f5 df c0  c5 fe 7f 1f  c3
```

SysV AMD64 LP64 passes A,B,X in YMM0,1,2. The leaf stores M at RDI and
returns P in YMM0. Other vector registers may be clobbered. `masks_valid`
and `masks_preserved` connect disjoint masks to the call. `cell_bit` needs
the caller's horizontal and merged-match encoding premises.

**Caller obligations:**

* 64-bit user mode, AVX and AVX2, OSXSAVE, XMM/YMM enabled and CR0.TS
  clear. Immutable executable code entered at byte zero, normal completion,
  no pending landing requirement, shadow stack, asynchronous transfer or
  interference. Only the low 256 bits of 16 vector registers are modeled.
* Fixed ordinary RAM mappings and distinct live allocations: exclusive
  32-byte writable output at RDI, any alignment, and an initialized readable
  8-byte return slot at RSP. No reuse or free. Require disjoint virtual spans
  and distinct physical bytes within and across spans, not physical contiguity.
  Mapping is not allocation authority. Another alias can see output changes.
* DF clear, `RSP mod 16 = 8`, `RDI + 32 ≤ 2^47`, `RSP + 8 < 2^47` and
  original executable return target `< 2^47`. The strict post-pop bound
  excludes the last aligned slot below the limit.

[attempts_exact and invoke_ok](../FormLang/Hardware/Avx2Call.lean) cover the
store attempt, then the implicit stack read after successful writing. They
establish output by RAM readback, preserve other physical bytes and non-RSP
GPRs, advance RSP by eight and return to the original target with DF clear.

This grammar adds exactly one canonical VEX2 `VMOVDQU [RDI],ymmN` anywhere
between logic operations, including either end, and final `C3`.
`Vertical.callable_minimum` allows overwriting the store source afterward.
`VerticalCall.lower` adds two instructions and five bytes for store and
return to the actual logic costs. All admitted competitors are safe on
valid frames, so each is its own zero-cost safe replacement. A different 17-byte solution ties but cannot use this
proof. An 18-byte VEX3 equivalent is dominated. Unrestricted clocks can
favor the longer program (`no_runtime_upgrade`).

## Native Form policy

```sh
./form --check FormLang/VerticalReview.form
./form --check FormLang/VPolicy.form
./form --check FormLang/VPolicyAccess.form
./form --check FormLang/VPolicyReject.form
./form --check FormLang/VPolicyClients.form
```

[vVerticalAVX2](../FormLang/VerticalReview.form) checks the whole literal
`vCallBytes` against `VReview`, not an external file or digest. `VProgram`
indexes bytes, gate count, store phase and latched value. `vAllLower` bounds
every functional rival. The inline native client covers stream 0 only.
`VCaller`, `VPlaced` and `VInput` supply valid spans, physical bit labels
with inverse output placement, and register premises. The caller must relate
them to actual mappings, permissions, RAM and registers.

[vpLeaf](../FormLang/VPolicy.form) proves the native `Released` obligation
for every `VLimit47` witness (41 doublings from 64) with runtime minimum
**off** (`RFalse`). `vpCoverage` uses canonical views with proved agreement
on results, return and access. `vpCountNat` is total on artifacts and
`vpPriceExact` fixes the charge of every admitted parse. Scanner failure
excludes admission and bills two instructions plus the separate actual
length metric. Store plus RET alone also costs two but parses successfully.
The converse from every scanner success to `VProgram` is open. The grammar,
not scanner success alone, determines competitors. No identity with the
Lean decoder, publisher comparator or physical CPU is proved.

## Build and check

Use a trusted Git checkout, [pinned Lean](../lean-toolchain), Python 3.10+,
GNU binutils and GCC on x86-64 Linux. Executing the example or native tests
requires AVX2. The builder needs a new output directory:

```sh
d=$(mktemp -d)
python3 scripts/build-vertical.py "$d/build"
"$d/build/distance" kitten sitting  # 3
objdump -Mintel --disassemble=form_vertical "$d/build/distance"
```

It checks the Lean-emitted `vertical.bin` via `--check-runtime` and compares
the symbol in `vertical.o` and the final ELF. The [C example](../examples/levenshtein/distance.c)
uses one lane and requires the shorter argument to fit in 64 bytes. For four
lanes include [vertical.h](../examples/levenshtein/vertical.h), compile with
`-mavx2` and link `vertical.o`. This publication attempt must **refuse**:

```sh
./form --publish "$d/build/vertical.bin" "$d/vertical.zip" \
  --spec x86-64-sysv/levenshtein-vertical/avx2-v1 \
  --certificate FormLang.Levenshtein.VerticalCall.certificate
```

## Technical review

The 2026-12-15 technical review found no discrepancy in scope. It did not
grant approval. Review inputs at
`ab692562b8c9e8459ca179626ea2a9ddedfd6874` (not the current host):

| Input | SHA-256 |
|---|---|
| [Proposed entry](../config/review/vertical-avx2-v1.json) | `2528f6dd33fb6dd20be6d1d4e91b629a9b7b44849dfd08da170830d287f9a89e` |
| Raw leaf | `579f4eb22b28185e9dbd7cdb162f69c6b2f48a7e993885287f3dfa51f9c9f631` |
| Rebuilt Form host | `c31432fa1995930ecf87417dcc8f6d5b2090eadcd13b9922060ce5d1231495a9` |
| [AMD64 psABI 1.0 source](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex), 2025-03-12, §§3.2.1 to 3.2.3, Fig. 3.4 | `2d42f2ab76b99a3b8456e6bc07e18314e85991119f72db90ca1175328e27b705` |

Check [Intel SDM 325383-086US](INTEL-SDM-COVERAGE.md#check-the-transcription),
Vol. 2A pp. 2-6 to 2-19 and 3-4 for VEX fields, 2B pp. 4-227 to 4-232,
4-409 to 4-411 and 4-528 to 4-530 for logic (VPANDN complements `vvvv`),
4-72 to 4-79, 4-397 and 4-566 to 4-567 for VMOVDQU, POP and RET. Feature
and state premises: 2A pp. 2-29, 3-226, 3-251 and 2D p. 6-70.
`VerticalRelease.view_exact` and `VerticalCall.view_exact` compare per-bit
traces in both directions, including the intermediate store for calls.
Decoding, framing, task, prices and world assumptions are shared.

```sh
python3 scripts/test-levenshtein-release.py
python3 scripts/test-vertical-decode.py
python3 scripts/test-vertical-native.py
python3 scripts/test-vertical-release.py -v
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
python3 scripts/test-portable-release.py
python3 scripts/check-linux-seed.py  # independent RV64/QEMU reconstruction
```

The inline test checks assembled sites and rejects changed streams, not
fused schedules or caller premises. GNU objdump 2.47 agreed on 73,745
encodings. On an Intel Core Ultra X9 388H the review observed 133,312 calls
across all alignments, 70 guarded boundary/ABI cases and 280 CLI comparisons
against scalar DP. These observations are not proofs. The release rehearsal
uses disposable commits at `HEAD` to check refusal, fixture ZIP replay and
rejection of alternate bytes or proof. It also assembles two `machine`
leaves, each with its own strict architecture pin and output-layout law.
Both pass local checks. Only the store through RDI produces the certified
17 bytes; changing the pointer to RSI fails publication even after repinning.

Adding a registry key breaks the toy seal. Any authorized change must
coordinate the registry digest and proof
revision (`bootstrap/host.txt` keys 188 and 577), portable provenance, host
rebuild and rechecking both specs.

The caller's CALL, fetch, continuation, toolchain, ELF and Myers driver are
outside the leaf. Certifying the benchmark still needs end-to-end batch,
lane, carry and score invariants, complete decoding, access checks at every
prefix and reviewed whole-artifact competitors and costs.
[WindowMemory.read_resolves](../FormLang/Levenshtein/WindowMemory.lean)
requires an active key, live profile and mapping for a 32-byte read. A
64-byte read would include uninitialized padding. No cycle claim follows.
