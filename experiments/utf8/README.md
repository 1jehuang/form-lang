# Validate UTF-8 with Form x86! and simdutf

From the checkout root on x86-64 Linux with AVX2, Bash, Lean/Lake, GCC
(C++20), Python 3, curl, sha256sum and taskset, choose an allowed CPU:

```bash
CPU=3 experiments/utf8/run.sh
CPU=3 experiments/utf8/run.sh --search
lake build FormLang.Experiments.Utf8{Affine,Resources,Split,State}
```

The runner downloads simdutf v9.5.1 into `.lake/utf8` on cache miss and
checks both source hashes. [emit.sh](emit.sh) selects GFNI only when the
native target supports it. `--search` tests 20 CPU schedules and finishes
with the default. Tuned scans three 128-byte ASCII groups and unrolls four
32-byte Unicode steps. Standard (Base) uses the same generator with one
of each, not the [earlier prototype](standard.txt).

## Read the results

[bench.cpp](bench.cpp) checks each validator against a scalar decoder on
byte pairs, mutations, sparse boundaries and guard pages. For each warm
1 MiB buffer, it rotates all six orders over 18 batches of 64 calls.
[Captured medians](results.txt) across five processes at `1617e007`, Core
Ultra X9 388H CPU 3, GCC 16, GFNI, simdutf haswell, decimal GB/s:

| Input | Tuned | simdutf | Base |
|---|---:|---:|---:|
| ASCII | 124.48 | 97.62 | 101.15 |
| Latin | 25.78 | 19.63 | 23.80 |
| CJK | 25.65 | 20.02 | 23.83 |
| Emoji | 26.51 | 20.25 | 24.39 |
| Mixed | 25.88 | 19.85 | 23.84 |
| Sparse (é per 4096 bytes) | 109.95 | 100.99 | 110.07 |
| Mixed ending in FF | 26.61 | 20.51 | 24.35 |

These synthetic tuning inputs do not predict streaming or early rejection.
`python3 experiments/utf8/video.py race.mp4` renders the capture at 1/18,000
speed with Pillow, fontconfig, Liberation Mono and FFmpeg/libx264.

## Check the model

The [emitter](../../FormLang/Experiments/Utf8.lean) uses simdutf's
three-nibble classification method with reordered bits. Interior steps load
four overlapping windows. The first synthesizes history with shifts, short
inputs use bounded reads, and the padded System V red-zone tail supplies a
zero to catch unfinished sequences. The 192-byte sparse loop must not skip
pending continuations or accumulated errors.

* [Utf8Lane](../../FormLang/Experiments/Utf8Lane.lean) proves the sentinel
  fold accepts exactly the RFC 3629 grammar. The accumulator needs four
  AND/OR/XOR/ANDNOT gates given three table outputs, carry mask and old
  error, with free zero/ones and reuse. AND-combined tables preserving
  nonzero and the dedicated continuation bit need eight bits. A fixed
  lookup-only schedule needs all three nibble sources. `Utf8Affine` checks
  GFNI extraction and rounded-average carry. `Utf8State` needs nine
  deterministic streaming states including rejection.
* [Utf8Resources](../../FormLang/Experiments/Utf8Resources.lean): every
  valid input forces all `n` byte queries without advice, hence at least
  `ceil(n/32)` loads of width ≤32. Four loads per block are necessary only
  in the direct-window tree model with resident constants, fixed carry and
  merge, no shared subtrees and only the error accumulator across blocks.
  There the minimum is 20 instructions at depth 8 (GFNI: 18 at 7), three
  shuffles and 128 operand bytes over 35 positions. With addresses ready,
  serializing only the final OR gives depth `N+7` for `N>0` plain blocks.
  Four steps plus six controls require 16 loads, 12 shuffles and 86
  instructions (78 GFNI). Divide demands by **assumed** aggregate capacities
  and take the maximum, not the sum. These are not micro-ops or CPU timings.

Lean does not verify the assembler, ABI, memory accesses or native control
flow. See the [Lean reference](../../docs/LEAN-REFERENCE.md).

## Replay tuning or split one buffer

```sh
CPU=3 experiments/utf8/tuning/run.sh
CPU=3 experiments/utf8/tuning/run.sh --search
uv run --script experiments/utf8/discovery/search.py
uv run --script experiments/utf8/discovery/check.py
experiments/utf8/parallel/run.sh --bench
```

* Tuning needs Git history at `16390c5`. [Paired times](tuning/latency.txt)
  are batch ns/call, not dependent latency. `--search` adds GFNI, uv and
  an OpenCL GPU for [CPU replay](tuning/search.txt) and [GPU scheduling](tuning/schedules.txt).
  No sampled reorder consistently won.
* Discovery also needs an OpenCL GPU. Two independent byte transforms and
  a merge yielded 420 masked hits and no exact hits in 382,205,952 programs.
  `check.py` verifies the [saved hits](discovery/results.txt), not search
  completeness. For predecessors two and three bytes back, saturated
  subtract by 96 and rounded average with 15, OR then mask with 128,
  detect `q ≥ 224` or `r ≥ 240`.
* Parallel needs OpenMP and eight available cores. Omit `--bench` for checks.
  Start at the later of each nominal and previous cut, skip continuation
  bytes to the next boundary, then AND shard verdicts. Malformed runs can
  require linear serial work. [Split.shards_iff](../../FormLang/Experiments/Utf8Split.lean)
  proves the grammar rule. [Ten alternating 64 MiB batches](parallel/results.txt)
  include partition and dispatch on warmed teams. Eight workers reached
  72.28 vs 46.45 GB/s on 32 MiB Mixed but lost on 1 MiB ASCII and Mixed.
