# Levenshtein · resource gaps

88 words · 3,828 pairs · checksum 1,454,164 · ordered input `5f2b0ceda07c`

All three surfaces matched scalar DP and produced identical dispatch traces and 10,849-byte kernel sections. The driver resolves 1,937 repeated-byte pairs separately. The model covers the remaining **1,891 pairs**.

## Active algorithm vs full-sweep control

| Resource | Full control | Corridor | Saved |
|---|---:|---:|---:|
| Vector block-steps | 934,613 | 789,938 | 144,675 |
| Of which: nine-word windows | 0 | 0 | 0 |
| External carry slots read | 708,750 | 587,400 | 121,350 |
| External carry slots written | 708,750 | 588,750 | 120,000 |

The corridor skips diagonal edges provably unnecessary for equal-length pairs (`MyersCorridor.tile_exact`). Full-sweep floors below apply **only to the separately traced control**, not to the corridor. The active algorithm's unrestricted optimality gap is unknown.

## Full-sweep capacity model (control only)

| Resource | Counted | Lower bound | Maximum reduction | Share of count |
|---|---:|---:|---:|---:|
| Vector block-steps | 934,613 | 838,141 | 96,472 | 10.32% |
| Logical vector handoffs | 716,551 | 689,655 | 26,896 | 3.75% |
| Joint score (one point each) | 1,651,164 | 1,555,361 | 95,803 | 5.80% |

These are **upper bounds on removable work**, not predicted speedups. They assume a complete padded Myers sweep for each remaining pair, no sharing or additional shortcuts, and arbitrary repacking. A step updates 256 bits for one text byte. One handoff transfers up to four lanes across a block boundary, including register transfers.

Lean demand: 214,563,904 padded bit-updates and 2,758,618 lane handoffs. Each row minimizes pair orientation independently. The joint row requires one direction per pair, so the individual gaps cannot be added.

## Where to look next

| Resource | Shorter-pattern floor | Slack with direction fixed | Further relaxation from reversing pairs |
|---|---:|---:|---:|
| Vector block-steps | 881,465 | 53,148 | 43,324 |
| Logical handoffs | 690,751 | 25,800 | 1,096 |
| Joint score | 1,572,216 | 78,948 | 16,855 |

Fixed direction means the shorter word is always the pattern. The last column is a difference between bounds, **not** a guaranteed saving. Mixing orientations can increase profile and scheduling costs.

## Local certificate, not an additive CPU bound

The isolated vertical transfer needs **3 Boolean gates and uses 3** (zero gap). This counts AND, OR, XOR and ANDNOT with the merged match bit supplied, not the whole Myers recurrence. See `MyersEncoding.no_two`, `witnesses` and `verticalPacked`.

## Active algorithm: observations without a certified hardware floor

| Resource | Observed or reconstructed | Optimality gap |
|---|---:|---|
| Assembly kernel invocations | 501 | Unknown |
| Assembly instructions, kernels only | 19,716,932 | Unknown |
| Profile bytes loaded | 25,278,016 | Unknown |
| Carry bytes loaded + stored | 75,273,600 | Unknown |
| Register-only handoffs | 7,801 | Unknown |
| End-to-end CPU cycles | Not measured here | Unknown |
| Sys AVX2 median | 1310.990 µs | Unknown |
| asm! AVX2 median | 1315.660 µs | Unknown |
| x86! AVX2 median | 1311.990 µs | Unknown |

Timing source: `a6b740836ac748fbb5f2286b728e316c`, core 3, 33 calls per surface, revision `a5cff3e44`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.

Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.

Kernel SHA-256: `a7e0704d56c92de6773ad49691872aabd92309fb1221148e6fb44f542cc10c53`

Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end.
