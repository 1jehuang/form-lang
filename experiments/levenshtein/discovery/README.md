# Synthesizing an asymmetric edit-distance transition

From the repository root with an OpenCL GPU and the usual benchmark tools:

```sh
uv run --script experiments/levenshtein/discovery/discover.py
uv run --script experiments/levenshtein/discovery/discover.py --benchmark
scripts/check-proof.py FormLang/Experiments/MyersEncoding.lean
taskset -c 1 uv run --script experiments/levenshtein/discovery/retest.py levenshtein-words.txt input.txt
python3 experiments/levenshtein/discovery/race.py comparison.mp4
```

## Search space

Subtract the northwest DP cell from its neighbors, giving `v,h` in `{-1,0,1}`.
The southeast value is `z = min(v+1,h+1,!match)`. Tabulate `z-v` as a
function of `v` for each `(h,match)`. Only two different functions occur.
Their class bit `x` equals `match OR h_negative`. Reverse the roles of v
and h to compute `z-h`. No Myers gate sequence is supplied to the search.

Assign -1,0,+1 injectively to two bits in 24 ways. The GPU tests all 576
ordered source/target encoding pairs, packing the six `(delta,x)` cases
into a truth table. Gates may reuse any earlier result and use AND, OR,
XOR or ordered ANDNOT. Each work item tests a three-gate prefix. If one
output is present, it searches the last gate for the missing output. Both
outputs are nonconstant and neither is a free input. An atomic minimum
selects the cheapest witness then breaks ties by program ID. A sentinel
means no solution through four gates, **not** a cost of seven.

* 80 pairs take three gates, 276 take four, 220 require more than four.
* Using one code for both directions costs at least 4 + 4 gates. Twelve
  unordered pairs of distinct codes attain 3 + 3. These costs count separate
  transfers, excluding the class bit, propagation, loads and score recovery.
* The integrated choice is vertical `(1,0,2)` and horizontal `(3,1,0)`.
  The horizontal bits become `not PH` and `MH`. With `a=not PH`, `b=MH`,
  the reverse transfer gives `(~a & x, b | (a & ~x))`. Because `b` implies
  `a`, the second expression also equals `a & ~(~b & x)`. This permits
  three AVX2 ANDNOT operations. The complemented first carry is zero, so
  the first block no longer needs a positive carry OR. The actual loop saves
  three vector instructions on first blocks and two on later blocks per
  byte per stream. It is still a bit-parallel Myers-family algorithm.

[Lean certificates](../../../FormLang/Experiments/MyersEncoding.lean) cover
all 18 local cases, mask validity, packed identities and carry injection at
16, 32 and 64 bits. The lower bounds use the six possible nonconstant
columns of a two-bit ternary code. `no_two` even grants all six source
columns for free. `no_symmetric_three` checks arbitrary gates with the
same input/output encoding. The encoding-to-column argument and native
lowering are not formally verified end to end. Neither is the search
engine proved fastest. Code generation of the selected recurrence is manual.

## Search optimization

Arc B390 event medians in ms, six trials after two warmups, alternating
order. Dispatch includes output initialization and readback, not compiler
startup, input generation, independent verification or history I/O.

| Strategy | Prefixes dispatched | Kernel | Dispatch |
|---|---:|---:|---:|
| Ordered operand pairs | 530,841,600 | 98.730 | 98.931 |
| Distinct operands, commute symmetric ops | 64,800,000 | 13.998 | 14.168 |
| Also quotient input/output bit swaps | 16,200,000 | 3.327 | 3.474 |

The last strategy is the default. Bit swaps only rename wires. Same-source
operations yield a copy or zero, and combining zero with another value
cannot produce a new value here. `--benchmark` replays every witness and
compares all costs to an independent CPU breadth-first search of reachable
sets. This validates the reduction, not a global limit on GPU throughput.

## Matched CPU trial

The new kernel is the default on all three Form surfaces. `joint/control.py`
reconstructs the previous symmetric kernels, cross-checked against the saved
assembly. The 64-pair mask sweep still measures those historical controls.
The independent CPU 1 test alternates both kernels in four ABBA blocks,
with 51 calls per group and every result compared with scalar DP. Median
of eight group medians in ms, with the same hybrid driver and allocations:

| Words | Joint symmetric | Asymmetric | Time saved |
|---|---:|---:|---:|
| 72 | 0.39346 | 0.35561 | 9.6% |
| 88 | 1.59833 | 1.46205 | 8.5% |

These are not CPU 3 leaderboard records. The full run on CPU 3 used a
prebuilt public Rust scorer with its hash logged. The earlier aborted run
before selecting that binary remains in history and is not ranked.
