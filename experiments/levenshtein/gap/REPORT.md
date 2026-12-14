# Levenshtein · resource gaps

72 words · 2,556 pairs · checksum 554,324 · ordered input `9e13d68cf76e`

All three surfaces matched scalar DP and produced identical dispatch traces and 13,482-byte kernel sections. The driver resolves 1,521 repeated-byte pairs separately. The full control models the remaining **1,035 pairs**.

## Active algorithm vs full-sweep control

| Resource | Full control | Corridor | + Alphabet | + Right | + Left | Total saved |
|---|---:|---:|---:|---:|---:|---:|
| Vector block-steps | 184,613 | 162,501 | 155,751 | 151,941 | 146,607 | 38,006 |
| Of which: nine-word windows | 81,000 | 60,480 | 60,480 | 56,670 | 51,336 | 29,664 |
| External carry slots read | 104,250 | 85,279 | 85,279 | 81,469 | 76,135 | 28,115 |
| External carry slots written | 104,250 | 86,385 | 86,385 | 82,575 | 79,191 | 25,059 |

Staggered single-block dispatch: 26 calls interleaved 8,900 vector steps across unequal lengths. The equal-only trace confirms identical work per lane width.

The alphabet certificate avoided 6,750 additional Myers steps. Its own C++ SIMD scan costs time but is not a Myers block-step. The full control has neither shortcut.

The right frontier reuses already computed lane scores (`MyersFrontier.block_certificate`) and avoids 3,810 more vector steps.

The left cut (`MyersLeftEdge.trial`) avoids 5,334 more vector steps. The timed C++ scan additionally reads 5,052 carry slots (323,328 operand bytes, outside the assembly counts). The retry threshold is unchanged.

The corridor skips diagonal edges provably unnecessary for equal-length pairs (`MyersHamming.checked_trial`) and skewed groups (`MyersSkew.forward_tile_exact`); rejected trials count as work. Full-sweep floors below apply **only to the separately traced control**, not to the corridor. The active algorithm's unrestricted optimality gap is unknown.

## Full-sweep capacity model (control only)

| Resource | Counted | Lower bound | Maximum reduction | Share of count |
|---|---:|---:|---:|---:|
| Vector block-steps | 184,613 | 145,471 | 39,142 | 21.20% |
| Logical vector handoffs | 112,051 | 100,803 | 11,248 | 10.04% |
| Joint score (one point each) | 296,664 | 256,745 | 39,919 | 13.46% |
| Calibrated score (milli-points) | 800,036,358 | 680,157,858 | 119,878,500 | 14.98% |

These are **upper bounds on removable work**, not predicted speedups. They assume a complete padded Myers sweep for each remaining pair, no sharing or additional shortcuts, and arbitrary repacking. A step updates 256 bits for one text byte. One handoff transfers up to four lanes across a block boundary, including register transfers.

Weights: 3.252 points per block-step and 1.782 per boundary, from a four-stream 750-byte CPU 3 calibration. These are fixed modeling weights, not a cycle bound or a speedup prediction.

Lean demand: 37,240,384 padded bit-updates and 403,210 lane handoffs. Each row minimizes pair orientation independently. The joint row requires one direction per pair, so the individual gaps cannot be added.

## Where to look next

| Resource | Shorter-pattern floor | Slack with direction fixed | Further relaxation from reversing pairs |
|---|---:|---:|---:|
| Vector block-steps | 162,215 | 22,398 | 16,744 |
| Logical handoffs | 101,251 | 10,800 | 448 |
| Joint score | 263,466 | 33,198 | 6,721 |
| Calibrated milli-points | 707,949,781 | 92,086,577 | 27,791,923 |

Fixed direction means the shorter word is always the pattern. The last column is a difference between bounds, **not** a guaranteed saving. Mixing orientations can increase profile and scheduling costs.

## Nine-word subproblem (full control only)

The last nine words have 750 bytes each. The full control meets its restricted floor. The corridor relaxes the full-sweep assumption.

| Resource | Counted | Lower bound | Maximum reduction | Share of count |
|---|---:|---:|---:|---:|
| Logical four-pair rounds | 9 | 9 | 0 | 0.00% |
| Full-sweep vector block-steps | 81,000 | 81,000 | 0 | 0.00% |
| Steps outside that suffix | 103,613 | 64,471 | 39,142 | 37.78% |

The first bound is minimax even for distinct nonconstant equal-length words with **only pair-distance queries** (`MyersOracle.nine`). The second assumes full sweeps of 36 pairs in 64-bit lanes. The outside row excludes these pairs from both the count and the demand. Neither proves that a byte-reading CPU program must do this work. These steps are already in the totals above.

## Local certificate, not an additive CPU bound

The isolated vertical transfer needs **3 Boolean gates and uses 3** (zero gap). This counts AND, OR, XOR and ANDNOT with the merged match bit supplied, not the whole Myers recurrence. See `MyersEncoding.no_two`, `witnesses` and `verticalPacked`.

## Active algorithm: observations without a certified hardware floor

| Resource | Observed or reconstructed | Optimality gap |
|---|---:|---|
| Assembly kernel invocations | 117 | Unknown |
| Assembly instructions, kernels only | 3,328,040 | Unknown |
| Profile bytes loaded | 4,691,424 | Unknown |
| Carry bytes loaded + stored | 9,940,864 | Unknown |
| Register-only handoffs | 7,801 | Unknown |
| End-to-end CPU cycles | Not measured here | Unknown |
| Sys AVX2 median | 193.529 µs | Unknown |
| asm! AVX2 median | 193.309 µs | Unknown |
| x86! AVX2 median | 193.305 µs | Unknown |

Timing source: `14e9ec22f10c437989f3783a5e456ae1`, core 3, 33 calls per surface, revision `62cd0ec80`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.

Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.

Kernel SHA-256: `3f30da8e5fc173a1158c4a89df019af37ca77192f4c62f6fd171b24f3d7796b0`

## Conditional cycle floors for the fixed kernel trace

Illustrative caps only, not verified CPU limits. Assume each counted unit consumes a slot in the measured window.

| Resource | Demand | Assumed cap/cycle | Minimum cycles |
|---|---:|---:|---:|
| Architectural instructions | 3,328,040 | 8 | 416,005 |
| Packed Boolean instructions | 1,718,018 | 4 | 429,505 |
| Profile + carry load bytes | 9,564,064 | 96 | 99,626 |
| Carry store bytes | 5,068,224 | 64 | 79,191 |
| Combined operand bytes | 14,632,288 | 128 | 114,315 |

**Joint floor: 429,505 cycles** (maximum, not sum). Exact only for independent slot budgets (`TraceCapacity.exact_bound`).
Boolean counts cover VPAND, VPANDN, VPOR and VPXOR. Operand bytes are not DRAM traffic. This does not bound alternative algorithms or establish a wall-time gap.

Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end.
