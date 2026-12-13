# Deferred and packed block boundaries

Run from the root on AVX2 Linux with user-space hardware counters available,
`JCODE_SCRATCH_DIR` set to a scratch directory and the [parent fixtures](../README.md):

```sh
taskset -c 1 lake build FormLang.Experiments.MyersFused
taskset -c 1 uv run --script experiments/levenshtein/encoding/carry.py levenshtein-words.txt input.txt
```

Only the top bit of each horizontal mask A = !PH, B = MH crosses a
64-bit block boundary. Instead of storing two normalized vectors:

* `rawa`, `rawb`, `rawab` retain the named masks unshifted and extract
  their top bits after loading, before carry injection. This moves work
  from producer to consumer without changing the total shift count.
* `ab` stores `(A >> 63) | (B & 0xffffffff00000000)` in each lane by
  blending alternate dwords. Decode with `& 1` and `>> 63`. `ba` swaps
  the roles. This halves carry bytes read and written, not allocation.

The script rewrites the Lean-emitted nonfused assembly only in scratch.
Hybrid dispatch including fusion and cyclic reuse is unchanged. Each variant
runs in four forward/reverse rounds, then a separately linked two-way
recheck reverses link order. Times are medians of eight 51-call medians.
Cycles are medians of eight separate 17-call averages including checking
and output destruction. Every result is checked against scalar DP.

Observed on CPU 1, Core Ultra X9 388H, GCC 16.2.1, driver and emitter
at `04a5b08`. Compare within a run, not across changing clock speeds.

| State | 72 ms | 72 cycles | 88 ms | 88 cycles |
|---|---:|---:|---:|---:|
| baseline | 0.30410 | 1123985 | 1.33896 | 4799580 |
| rawab | 0.30331 | 1120100 | 1.29403 | 4644865 |
| rawa | 0.30286 | 1117920 | 1.29669 | 4654315 |
| rawb | 0.30555 | 1129445 | 1.31876 | 4737605 |
| ab | 0.31722 | 1168420 | 1.37562 | 4939870 |
| ba | 0.31646 | 1165235 | 1.37534 | 4929460 |
| rawab recheck | 0.30276 | 1118895 | 1.50390 | 4642880 |
| baseline recheck | 0.30378 | 1122580 | 1.54973 | 4779915 |

Deferring both shifts saved about 0.3% and 2.9% of cycles on recheck.
The smaller difference warrants caution. Both packed variants lost on
both fixtures. These are local observations, not guarantees or proof of
assembly correctness. No default emitter or driver change.
