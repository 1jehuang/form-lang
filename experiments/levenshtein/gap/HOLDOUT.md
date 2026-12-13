# Levenshtein · resource gaps

88 words · 3,828 pairs · checksum 1,454,164 · ordered input `5f2b0ceda07c`

All three surfaces matched scalar DP and produced identical dispatch traces and 13,482-byte kernel sections. The driver resolves 1,937 repeated-byte pairs separately. The full control models the remaining **1,891 pairs**.

## Active algorithm vs full-sweep control

| Resource | Full control | Corridor | + Alphabet | + Frontier | Total saved |
|---|---:|---:|---:|---:|---:|
| Vector block-steps | 934,613 | 758,837 | 740,087 | 708,212 | 226,401 |
| Of which: nine-word windows | 0 | 0 | 0 | 0 | 0 |
| External carry slots read | 708,750 | 558,765 | 558,765 | 526,890 | 181,860 |
| External carry slots written | 708,750 | 562,947 | 562,947 | 531,072 | 177,678 |

Staggered single-block dispatch: 26 calls interleaved 8,900 vector steps across unequal lengths. The equal-only trace confirms identical work per lane width.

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
| Assembly kernel invocations | 429 | Unknown |
| Assembly instructions, kernels only | 17,683,355 | Unknown |
| Profile bytes loaded | 22,662,784 | Unknown |
| Carry bytes loaded + stored | 67,709,568 | Unknown |
| Register-only handoffs | 7,801 | Unknown |
| End-to-end CPU cycles | Not measured here | Unknown |
| Sys AVX2 median | 1156.440 µs | Unknown |
| asm! AVX2 median | 1156.930 µs | Unknown |
| x86! AVX2 median | 1156.760 µs | Unknown |

Timing source: `daaf93bef2b64619874c3be85ea1d718`, core 2, 33 calls per surface, revision `635486501`. The uninstrumented benchmark runs first. The trace uses the same assembled objects.

Counts use an untimed run of the actual driver and kernel disassembly, not hardware counters. Bytes count operand widths, not cache misses or DRAM traffic. Kernel counts exclude C++ planning, profile construction, boundary initialization, output and calls into assembly.

Kernel SHA-256: `3f30da8e5fc173a1158c4a89df019af37ca77192f4c62f6fd171b24f3d7796b0`

Lean: `MyersGap.lowerBound`, `within`, `fullSweepGap` and `tight` prove the capacity model. Dispatch counting and its correspondence to the model are checked experimentally, not proved end to end.

## Assumption ledger · proof models, not measured times

**Fresh nine-word table.** The interface emits at most four new pair results per round.
The proof removes 2 extra restrictions: Use exactly our schedule; Emit at most 36 pair results.
The certified schedule needs 36 results and 9 rounds. Zero gap on this interface only (`Materialize.exact`).

**Radius model.** Nine arbitrary 750-byte words, one fresh table, four lanes per sweep, 64-row blocks. Each operation selects one radius for all pairs. Guards and setup are free. This is a separate model even when the measured fixture has a different shape.

* Full grid: 81,000 steps. Retained rule: Every sweep radius ≥ 704. The weaker radius ≥ 375 guard is redundant here. Removing the full-grid rule breaks the bound (`weaker_insufficient`).
* Counterexample: radius 375 is correct for every such input and saves 17,361 steps. Radius 374 saves a further 99 steps (`narrower`). Neither old floor transfers.
* Same-scope comparison, allowing all radii and adaptive guards (`progress_gap`, `upper_savings`):

| Correct radius | Steps | Sharp uniform floor | Gap to floor |
|---:|---:|---:|---:|
| 704 | 81,000 | 6,750 | 74,250 |
| 375 | 63,639 | 6,750 | 56,889 |
| 374 | 63,540 | 6,750 | 56,790 |

An all-equal input attains the uniform floor (`adaptive_price`, `uniform_ceiling`). The gap is a ceiling on possible savings, not a prediction. Next: derive input-dependent bounds or change the model.

**Machine optimality: open.** No cost-complete transfer to arbitrary native programs or CPU time is supplied. An empty extra-rule ledger never removes interface assumptions.
