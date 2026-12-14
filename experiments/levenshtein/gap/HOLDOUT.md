# Levenshtein · resource gaps

88 words · 3,828 pairs · checksum 1,454,164 · ordered input `5f2b0ceda07c`

All three surfaces matched scalar DP and produced identical dispatch traces and 13,482-byte kernel sections. The driver resolves 1,937 repeated-byte pairs separately. The full control models the remaining **1,891 pairs**.

## Active algorithm vs full-sweep control

| Resource | Full control | Corridor | + Alphabet | + Right | + Left | Total saved |
|---|---:|---:|---:|---:|---:|---:|
| Vector block-steps | 934,613 | 758,837 | 740,087 | 708,212 | 663,551 | 271,062 |
| Of which: nine-word windows | 0 | 0 | 0 | 0 | 0 | 0 |
| External carry slots read | 708,750 | 558,765 | 558,765 | 526,890 | 482,229 | 226,521 |
| External carry slots written | 708,750 | 562,947 | 562,947 | 531,072 | 502,776 | 205,974 |

Staggered single-block dispatch: 26 calls interleaved 8,900 vector steps across unequal lengths. The equal-only trace confirms identical work per lane width.

The alphabet certificate avoided 18,750 additional Myers steps. Its own C++ SIMD scan costs time but is not a Myers block-step. The full control has neither shortcut.

The right frontier reuses already computed lane scores (`MyersFrontier.block_certificate`) and avoids 31,875 more vector steps.

The left cut (`MyersLeftEdge.trial`) avoids 44,661 more vector steps. The timed C++ scan additionally reads 42,240 carry slots (2,703,360 operand bytes, outside the assembly counts). The retry threshold is unchanged.

The corridor skips diagonal edges provably unnecessary for equal-length pairs (`MyersHamming.checked_trial`) and skewed groups (`MyersSkew.forward_tile_exact`); rejected trials count as work. Full-sweep floors below apply **only to the separately traced control**, not to the corridor. The active algorithm's unrestricted optimality gap is unknown.

## Full-sweep capacity model (control only)

| Resource | Counted | Lower bound | Maximum reduction | Share of count |
|---|---:|---:|---:|---:|
| Vector block-steps | 934,613 | 838,141 | 96,472 | 10.32% |
| Logical vector handoffs | 716,551 | 689,655 | 26,896 | 3.75% |
| Joint score (one point each) | 1,651,164 | 1,555,361 | 95,803 | 5.80% |
| Calibrated score (milli-points) | 4,316,255,358 | 4,026,820,674 | 289,434,684 | 6.71% |

These are **upper bounds on removable work**, not predicted speedups. They assume a complete padded Myers sweep for each remaining pair, no sharing or additional shortcuts, and arbitrary repacking. A step updates 256 bits for one text byte. One handoff transfers up to four lanes across a block boundary, including register transfers.

Weights: 3.252 points per block-step and 1.782 per boundary, from a four-stream 750-byte CPU 3 calibration. These are fixed modeling weights, not a cycle bound or a speedup prediction.

Lean demand: 214,563,904 padded bit-updates and 2,758,618 lane handoffs. Each row minimizes pair orientation independently. The joint row requires one direction per pair, so the individual gaps cannot be added.

## Where to look next

| Resource | Shorter-pattern floor | Slack with direction fixed | Further relaxation from reversing pairs |
|---|---:|---:|---:|
| Vector block-steps | 881,465 | 53,148 | 43,324 |
| Logical handoffs | 690,751 | 25,800 | 1,096 |
| Joint score | 1,572,216 | 78,948 | 16,855 |
| Calibrated milli-points | 4,097,439,781 | 218,815,577 | 70,619,107 |

Fixed direction means the shorter word is always the pattern. The last column is a difference between bounds, **not** a guaranteed saving. Mixing orientations can increase profile and scheduling costs.

## Local certificate, not an additive CPU bound

The isolated vertical transfer needs **3 Boolean gates and uses 3** (zero gap). This counts AND, OR, XOR and ANDNOT with the merged match bit supplied, not the whole Myers recurrence. See `MyersEncoding.no_two`, `witnesses` and `verticalPacked`.

## Active algorithm: observations without a certified hardware floor

| Resource | Observed or reconstructed | Optimality gap |
|---|---:|---|
| Assembly kernel invocations | 429 | Unknown |
| Assembly instructions, kernels only | 16,496,829 | Unknown |
| Profile bytes loaded | 21,233,632 | Unknown |
| Carry bytes loaded + stored | 63,040,320 | Unknown |
| Register-only handoffs | 7,801 | Unknown |
| End-to-end CPU cycles | Not measured here | Unknown |
| Sys AVX2 median | 1118.190 µs | Unknown |
| asm! AVX2 median | 1123.360 µs | Unknown |
| x86! AVX2 median | 1117.700 µs | Unknown |

Timing source: `656c2436d76a45a1a68e33cd591b2ffd`, core 3, 33 calls per surface, revision `b5501cebf`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.

Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.

Kernel SHA-256: `3f30da8e5fc173a1158c4a89df019af37ca77192f4c62f6fd171b24f3d7796b0`

## Conditional cycle floors for the fixed kernel trace

Illustrative caps only, not verified CPU limits. Assume each counted unit consumes a slot in the measured window.

| Resource | Demand | Assumed cap/cycle | Minimum cycles |
|---|---:|---:|---:|
| Architectural instructions | 16,496,829 | 8 | 2,062,104 |
| Packed Boolean instructions | 8,106,052 | 4 | 2,026,513 |
| Profile + carry load bytes | 52,096,288 | 96 | 542,670 |
| Carry store bytes | 32,177,664 | 64 | 502,776 |
| Combined operand bytes | 84,273,952 | 128 | 658,391 |

**Joint floor: 2,062,104 cycles** (maximum, not sum). Exact only for independent slot budgets (`TraceCapacity.exact_bound`).
Boolean counts cover VPAND, VPANDN, VPOR and VPXOR. Operand bytes are not DRAM traffic. This does not bound alternative algorithms or establish a wall-time gap.

Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end.
