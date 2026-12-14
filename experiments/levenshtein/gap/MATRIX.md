# Exact matrix bounds | 72 words, 2,556 unordered pairs

Fix lengths, not contents. Return every unit-cost byte edit distance exactly.
Allow sharing across pairs and any algorithm. The video run `14e9ec22f10c`
used these lengths. The measurements in [REPORT.md](REPORT.md) describe one
input, not the worst case. Neither chart assumes Myers.

## 1. Adaptive input queries (Lean checked)

```text
Worst-case byte queries, computation and storage free
Lower   ████████████████████████████  9,687
Upper   ████████████████████████████  9,687   gap 0
```

Read each byte once, then compute from the stored values. Conversely, run any
correct deterministic adaptive query tree on all zeros. If it skips one byte
in a word of length a, change just that byte to 1. Another all-zero word of
length b ≥ a exists because nine words tie at the maximum. Their distance goes
from b−a to b−a+1 but the tree follows the same path. This contradicts exactness.
This counts byte queries, not loads, cache traffic, or the native kernel's reads.

[MatrixReads.tight72](../../../FormLang/Experiments/MatrixReads.lean) checks both
bounds. Recheck with `scripts/check-proof.py FormLang/Experiments/MatrixReads.lean`
after building its import. The mapping from file to lengths is checked separately below.

## 2. Computation (analytical bounds, not Lean checked)

Model: straight-line scalar circuits with 16-bit unsigned values, zero-extended
input bytes, free constants and wire reuse. Each inequality test (0/1), addition
or minimum takes two inputs and returns one value at unit cost. No tables,
branches or SIMD. Return one wire per distance. This is not an x86 model.

```text
Gates (log scale)   10³    10⁴    10⁵    10⁶    10⁷    10⁸    10⁹
                       └──────┴──────┴──────┴──────┴──────┴──────┘
                              ●━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━●
                            9,686                       265,431,090
```

* Upper: unroll the standard pairwise recurrence. Per interior cell use one
  mismatch test, three additions and two minima. Boundary values are constants.
  No candidate exceeds 751. There are 44,238,515 interior cells across pairs.
* Lower: fix one longest word as anchor. The distance from each other word to
  the anchor depends on every byte of that other word by the zero-input argument.
  For another longest word the same output also depends on every anchor byte.
  To connect the other words to that same component of the undirected circuit,
  it suffices that each such distance depends on some anchor byte. It does: change the
  entire anchor from zeros to ones while keeping the other word zero. Its distance
  increases from b−a to b since a > 0. At least one single-byte change along
  this sequence affects that output. Adding a two-input gate joins at most two
  components, so connecting 9,687 input nodes requires at least 9,686 gates.

The interval is wide. Neither endpoint is the filmed implementation's cost.
A useful next upper bound would count a bit-parallel construction in the same
model, explicitly pricing any new operations on both sides.

## Reproduce the shape and baseline arithmetic

From the checkout root with the [pinned input](../README.md):

```sh
python3 - <<'PY'
import ast, hashlib, itertools, pathlib
words = sorted(pathlib.Path('levenshtein-words.txt').read_bytes().split(), key=len)
assert hashlib.sha256(b'\n'.join(words)).hexdigest() == '9e13d68cf76eb975837518925e04914b71585beb6674081de9b72881c5dfde41'
lens = list(map(len, words))
src = pathlib.Path('FormLang/Experiments/MatrixReads.lean').read_text()
assert lens == ast.literal_eval(src.split('def shape72')[1].split(':=')[1].split(' : List Nat')[0].strip()[1:])
assert len(lens) == 72 and sum(lens) == 9687 and lens.count(750) == 9
assert 6 * sum(a*b for a,b in itertools.combinations(lens, 2)) == 265431090
PY
```
