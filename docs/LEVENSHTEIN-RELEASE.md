# Levenshtein: production function and fragment contracts

`import FormLang` now exposes `FormLang.Levenshtein`. The library imports no
experiment modules. `lake build` checks the following `Fn … .full` declarations
and audits their transitive axioms against `propext`, `Classical.choice` and
`Quot.sound`. No benchmark output, GPU search, `native_decide` certificate or
new postulate is needed to build them.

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
```

`runDistance_eq` and `Schedule.runNine_spec` state the functional theorems.
The recurrence in `FormLang/Levenshtein/Unary.lean` is the specification,
not a recursive call in the runtime row implementation. The distinct,
opaque-input *worst-case* result `MyersOracle.nine` is separate from the
pointwise materialization theorem. No sum of these three model costs is
an end-to-end optimum. Importing a program through `Fn` requires supplying
lower-bound and correctness evidence; it cannot create that evidence.

## Exact bytes, not a cycle claim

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

## Checks and publication boundary

```sh
lake build
python3 scripts/test-levenshtein-release.py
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

The `Runtime.Released` theorem is for this scoped logic-block policy only.
It does not register or publish a new policy. The independent authority must
review the reference and choose a profile before `release-runtime.py` can
publish. Neither the registry nor the axiom allowlist was changed.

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
