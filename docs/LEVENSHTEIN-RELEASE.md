# Levenshtein: function, inline and callable contracts

`import FormLang` exposes `FormLang.Levenshtein` without importing experiments.
`lake build` checks the `Fn … .full` declarations and `Runtime.Program`
artifacts below. It audits their transitive axioms against `propext`,
`Classical.choice` and `Quot.sound`. No benchmark output, GPU search,
`native_decide` certificate or new postulate is needed to build them.

| Public declaration | Behavior | Exact cost and matching lower bound | Competitors |
|---|---|---|---|
| `distanceFn m n` | Unit-cost Levenshtein on byte lists, via `Grid.advance` on one rolling row | `remainingRows * n` interior cells, `m*n` from a fresh request | Any Form program on the specified row device, including free guards, next-row and restart. The result port is valid only after the last row. This is **not** a quadratic lower bound against other algorithms. |
| `Schedule.schedule` | Preserves previous output, appends a fresh keyed table of every unordered distance among nine words. Each score executes `runDistance`. | 36 queries, 9 logical rounds | Any Form program on the materializing interface. A round emits at most four keyed results. Arbitrary order, repeats and free guards are allowed. Internal DP cost is separate. |
| `Vertical.generator layout` | Append a straight-line code block implementing the vertical difference transfer for all valid future YMM inputs | 3 register instructions, 12 encoded bytes | Every Form generator emitting the four logical register operations below. Guards may inspect the existing emitted prefix but not the future runtime inputs. |

```lean
import FormLang
open FormLang.Levenshtein
#eval runDistance "kitten".toUTF8.data.toList "sitting".toUTF8.data.toList  -- 3
#eval (Schedule.runNine (fun i => List.replicate i.val 255)).length        -- 36
#check distance_optimal
#check schedule_optimal
#check vertical_optimal
#check verticalBlock
#check verticalCall
#check VerticalCall.certificate
```

`runDistance_eq` and `Schedule.runNine_spec` state the functional theorems.
The recurrence in `FormLang/Levenshtein/Unary.lean` is the specification,
not a recursive call in the runtime row implementation. The distinct,
opaque-input *worst-case* result `MyersOracle.nine` is separate from the
pointwise materialization theorem. No sum of these three model costs is
an end-to-end optimum. Importing a program through `Fn` requires supplying
lower-bound and correctness evidence; it cannot create that evidence.

## Inline AVX2 block

`Hardware.Avx2Logic` decodes VEX2 and VEX3 register-only VPAND, VPANDN,
VPOR and VPXOR in 256-bit mode. `Hardware.LogicBlock.parse` consumes the
entire supplied sequence, including noncanonical longer encodings. Unsupported
and malformed input is rejected before any execution. The model assumes a
mapped immutable code block entered at its start in ordinary 64-bit user mode,
legal AVX2/XMM/YMM state and normal completion. No memory operand, implicit
stack access, call, return or wrapper is in the grammar. Data access attempts
are empty for that reason. Fetch and continuation belong to the surrounding
host. The artifact is an **inline block**, not independently callable code.

`Hardware.IntelSDM.PackedLogic` defines the per-bit relation and register
frame independently of the execution function. The reference and model
share the decoder and instruction framing. `VerticalRelease.view_exact`
proves their observations coincide for all bytes in every admitted world.
This checks the scoped transcription, not its independent approval or silicon
conformance. The model permits every timing function. `no_runtime_upgrade`
proves a runtime-minimum demand cannot pass just by changing the flag.

The input registers are YMM6 = A = !PH, YMM5 = B = MH and YMM3 = X.
For each bit B implies A. The block writes M = !A & X and
P = !(X | !A) | B, preserving other projected registers. `Vertical.cell_bit`
connects the result to the edit cell given the caller's merged-match and
horizontal encoding premises. Stream destination pairs (P,M) are (0,1),
(9,10), (11,12), (7,8). The proof covers arbitrary fresh destinations.

**Why three?** On one legal input, all six valid bit combinations occur in
one lane. The initial columns are 15, 3, 42 and 0. The two outputs must be
32 and 7. Even granting 32 for free, no single permitted binary operation
on those five columns produces 7. Two instructions would need to write both
outputs with no temporary, a contradiction. The finite one-gate lemma is
kernel-reduced. Every admitted instruction consumes at least four bytes.
Three VPANDNs attain both bounds. Extra harmless instructions are legal
competitors but fail optimality (`VerticalRelease.reject_padding`).

## Callable AVX2 leaf

`FormLang.Levenshtein.verticalCall` packages a separate **5-instruction,
17-byte function**. `VerticalCall.certificate` proves `Runtime.Released`
for the exact bytes from entry through `RET`. It does not cover the caller's
`CALL`, the surrounding ELF, the distance loop or elapsed time.

On x86-64 Linux with AVX2 enabled, the pinned Lean toolchain, GCC, GNU
binutils and Python 3.10+, build into a **new** directory:

```sh
d=$(mktemp -d)
python3 scripts/build-vertical.py "$d/build"
"$d/build/distance" kitten sitting  # 3
objdump -Mintel --disassemble=form_vertical "$d/build/distance"
```

The builder emits `vertical.bin` from Lean, runs the Form host's
`--check-runtime` via `check-runtime-release.py`, then compares the
`form_vertical` symbol in both `vertical.o` and
`distance` to the checked bytes. The [C example](../examples/levenshtein/distance.c)
uses one 64-bit lane for Myers distance on two command-line byte strings.
The shorter string must fit in 64 bytes. To use all four lanes, include
[`vertical.h`](../examples/levenshtein/vertical.h), compile with `-mavx2`
and link `vertical.o`.

```text
c5 fd df da   vpandn  ymm3, ymm0, ymm2
c5 f5 df ca   vpandn  ymm1, ymm1, ymm2
c5 f5 df c0   vpandn  ymm0, ymm1, ymm0
c5 fe 7f 1f   vmovdqu [rdi], ymm3
c3            ret
```

**Call contract.** YMM0, YMM1 and YMM2 hold `A = ~PH`, `B = MH` and
`X = Eq | Mv`, with `B & A = B`. The function writes `X & ~A` to the 32
bytes at RDI (any alignment) and returns `~(X | ~A) | B` in YMM0. Other
vector registers may be clobbered. `VerticalCall.masks_valid` and
`masks_preserved` show how the caller's shifted masks meet the precondition
from disjoint `Pv` and `Mv` and why the returned masks are again disjoint.
`cell_bit` connects each output bit to the edit recurrence given the input
encoding premises. These lemmas are not a proof of the C implementation.

**Memory and return.** `Hardware.Avx2Leaf.Frame` requires a live writable
output and a separate initialized 8-byte return slot at RSP. Their mappings
must resolve to distinct ordinary RAM bytes, not necessarily contiguous in
physical memory. On entry `RSP mod 16 = 8` and DF is clear. `attempts_exact`
accounts for the store and the implicit stack read, including the attempt
before the store succeeds. `invoke_ok` proves the output by reading back RAM,
preserves other physical data bytes and non-RSP GPRs, advances RSP by eight and returns
to the original address with DF clear. All admitted competitors are safe
under the same frame assumptions, so safety adds no cost.

**What is minimal?** The decoder accepts bare register-only VEX2/VEX3 logic
as above, exactly one canonical VEX2 `VMOVDQU [RDI],ymmN` anywhere between
instructions (including first or last before `RET`), and a final `C3`.
`Vertical.callable_minimum` allows destructive updates even to the stored
register after the store. It still takes three logic instructions to produce
the two observations. `VerticalCall.lower` adds four bytes for the store and
one for `RET`. Longer encodings count at their actual size. `reject_larger`
rules out releasing any longer alternative, even if functionally correct.
This is not a minimum over arbitrary x86 code. `no_runtime_upgrade` shows
why unrestricted timings cannot justify a cycle minimum.

**Review boundary.** `VerticalCall.view_exact` relates the model for every
byte string to a per-bit reference that samples the store source before
the suffix. Both share instruction framing, the decoder and prices. Review
the [proposed profile](../config/review/vertical-avx2-v1.json) against Intel
SDM 325383-086US, vol. 2 (packed logic, MOVDQU and RET) and SysV AMD64 psABI
1.0 §§3.2.1–3.2.3. It assumes immutable executable code, enabled vector
state, fixed low user mappings, a valid continuation, normal completion,
no shadow stack and no interference. Fetch and continuation execution are
external. The model does not establish these conditions on a host. See the
[technical review](AVX2-VERTICAL-REVIEW.md) for exact address bounds,
counterexamples, specification references and the approval handoff.

## Checks and publication boundary

```sh
lake build
python3 scripts/test-levenshtein-release.py
python3 scripts/test-vertical-decode.py
python3 scripts/test-vertical-native.py
python3 scripts/test-vertical-release.py
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
```

The first script runs function smoke tests and assembles the three benchmark
surfaces with GNU binutils. At disassembly boundaries, it checks 72 sites per
surface (ordinary, narrow and overlapping-window loops), requiring one copy
per stream and stage. Four distinct byte strings go through the normal
`scripts/check-runtime-release.py` using `VerticalRelease.policy` and
`certificate` or the corresponding suffix `1`, `2`, `3`. It also requires
rejection for a wrong destination pair, truncation, trailing byte, memory
operand and changed opcode. It does not execute the native binary or claim
that its calling context established each precondition. Fused kernels have a
different register schedule and are not counted. This integration test
imports the experimental emitters **only in the test**, never from the library.

`test-vertical-decode.py` compares 73,745 instruction encodings with GNU
objdump without executing them. `test-vertical-native.py` checks 133,312
calls across all 32 alignments, 70 guarded page-boundary and ABI calls,
and 280 CLI results against scalar DP. These observations are not axioms.

`test-vertical-release.py` uses disposable clones at committed `HEAD` and
requires no AVX2 execution. It checks the gate bound and GNU assembler
output, verifies refusal without registration and exercises the ordinary
publisher with the proposed entry **only in a clone**. It replays the
witness and entire ZIP. Nine alternate images and the inline certificate
cannot replace the bundle. It also checks the sealed toy contract in both
registry orders. All trial commits and bundles are discarded.

Neither proof authorizes publication. The key
`x86-64-sysv/levenshtein-vertical/avx2-v1` has a technical review but is
not enabled in `config/runtime-policies.json`. Only the authority
can approve a profile under the [release rules](RUNTIME-RELEASE.md). With
the development build above, the normal command below must refuse to create
the ZIP until that approval is in place. Its input is the raw function, not
the object file or the CLI.

```sh
./form --publish "$d/build/vertical.bin" "$d/vertical.zip" \
  --profile x86-64-sysv/levenshtein-vertical/avx2-v1 \
  --certificate FormLang.Levenshtein.VerticalCall.certificate
```

## Still required for the benchmark executable

1. Prove the all-pairs driver, repeated-byte path, batch selection, lane packing,
   carry and final-score invariants refine `MyersUnary.distance` on the full
   permitted input domain. The row algorithm is not a refinement proof of Myers.
2. Extend the decoder and semantics through actual loads, stores, shifts,
   arithmetic, loops, fused kernels, ABI and wrapper code. Connect memory
   attempts at every prefix to allocation identity, initialization and mapping.
   `WindowMemory.read_resolves` covers the 32-byte profile read *given* an
   active key, live profile and mapping. It does not derive these premises from
   the executable. `reject_full_row` catches reading uninitialized padding.
3. Supply independently reviewed competitor and cost models, including boundary
   accounting and safety-zero-cost evidence, for the complete artifact. Physical
   time additionally needs a justified silicon timing model. The existing XPS
   inventory alone permits opposite timings for distinct artifacts.
