# Levenshtein · resource gaps

88 words · 3,828 pairs · checksum 1,454,164 · ordered input `5f2b0ceda07c`

All three surfaces matched scalar DP and produced identical dispatch traces and 10,885-byte kernel sections. The driver resolves 1,937 repeated-byte pairs separately. The full control models the remaining **1,891 pairs**.

## Active algorithm vs full-sweep control

| Resource | Full control | Corridor | + Alphabet | + Frontier | Total saved |
|---|---:|---:|---:|---:|---:|
| Vector block-steps | 934,613 | 758,837 | 740,087 | 708,212 | 226,401 |
| Of which: nine-word windows | 0 | 0 | 0 | 0 | 0 |
| External carry slots read | 708,750 | 558,765 | 558,765 | 526,890 | 181,860 |
| External carry slots written | 708,750 | 562,947 | 562,947 | 531,072 | 177,678 |

The alphabet certificate avoided 18,750 additional Myers steps. Its own C++ SIMD scan costs time but is not a Myers block-step. The full control has neither shortcut.

The right frontier reuses already computed lane scores (`MyersFrontier.block_certificate`) and avoids 31,875 more vector steps. The left margin and trial acceptance threshold are unchanged.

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
| Assembly kernel invocations | 494 | Unknown |
| Assembly instructions, kernels only | 17,695,194 | Unknown |
| Profile bytes loaded | 22,662,784 | Unknown |
| Carry bytes loaded + stored | 67,709,568 | Unknown |
| Register-only handoffs | 7,801 | Unknown |
| End-to-end CPU cycles | Not measured here | Unknown |
| Sys AVX2 median | 1295.240 µs | Unknown |
| asm! AVX2 median | 1296.390 µs | Unknown |
| x86! AVX2 median | 1295.070 µs | Unknown |

Timing source: `73cb70b3edde463a8a78435154f5d851`, core 3, 33 calls per surface, revision `fa789fdad`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.

Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.

Kernel SHA-256: `8ed5ab04cdedb4d0df89e9c2c252515d6f4987f00f8fb4d61c6305b815747d18`

Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end.
