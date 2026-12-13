# AVX2 carry packing for three and four streams

**Keep the existing 64-byte representation.** Both 32-byte encodings were
slower on both fixtures. Reducing the handoff to 16 bytes cost even more.

From the checkout root, after obtaining the two fixtures per the parent README:

```sh
taskset -c 0 lake build FormLang.Experiments.MyersFused
taskset -c 0 experiments/levenshtein/carry/run.sh levenshtein-words.txt input.txt
```

`generate.py` rewrites copies of six functions from the Lean `native.s`
emission in scratch. The `04a5b08` driver, including automatic cyclic scheduling,
is unchanged. All variants call `hybrid` with the same profile and scratch
allocations. Only the three- and four-stream first, middle and last multi-block
sweeps change. The sizes below count carry bytes written per text byte per
stream per block boundary and read again at the next block. They are not
measurements of cache misses or external memory traffic.

* `native` is the emitted kernel. `full` copies the original functions under
  fresh symbols as a layout control. Both store two vectors of four 0/1 lanes.
* `pos` shifts the positive vector right by 63 and uses `vpblendd` to insert
  the high dwords of the negative vector. The next sweep masks bit 0 and
  shifts bit 63 down. `neg` reverses the roles of the two vectors.
* `narrow` takes `neg` and saturates signed dwords to words. This preserves
  0/1 in each low word and the sign in each high word. A permutation removes
  duplicate lanes before storing. Sign-extending the resulting four dwords
  restores bits 0 and 63, the only bits the decoder reads.
* `_fold` advances the carry pointer once per loop using fixed displacements
  for individual streams instead of advancing once per stream.

## Observations

Intel Core Ultra X9 388H, CPU 0. Median microseconds per whole sorted-input
call in two independent runs, second with fixture order reversed. Each used
10 warmup rounds and 201 measured rounds with shuffled kernel order. Compare
within columns given substantial run-to-run wall-time variation.

| Kernel | Bytes | 72 | 88 | 72 repeat | 88 repeat |
|:--|--:|--:|--:|--:|--:|
| native |64|324.013|1446.29|406.633|1544.01|
| full |64|323.882|1453.49|408.119|1544.93|
| full_fold |64|321.798|1454.42|406.320|1544.82|
| pos |32|335.827|1502.75|421.208|1601.74|
| pos_fold |32|335.648|1500.34|421.122|1597.18|
| neg |32|334.622|1496.02|420.704|1593.89|
| neg_fold |32|335.171|1495.27|420.029|1592.89|
| narrow |16|382.738|1807.91|481.643|1924.58|
| narrow_fold |16|381.850|1803.44|480.822|1920.86|

Each run compared all distances against scalar DP after every call. A separate
check compared every block's output vectors to native across 12 consecutive
blocks with random masks and byte strings of lengths 0 to 750 for each stream
count. These are tests, not a proof of equivalence or a hardware guarantee.
