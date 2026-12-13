# Nine-word overlapping triple experiment

`run.sh` extracts the driver at `04a5b08` with `git show`. Use assembly from
that revision's Lean emitter (see parent README for fixtures and build):

```sh
# From repository root, with MyersFused built and the original emitter available
d=$(mktemp -d "$JCODE_SCRATCH_DIR/pack.XXXXXXXX")
taskset -c 2 lake env lean --run experiments/levenshtein/Emit.lean "$d"
awk 'length==750' levenshtein-words.txt > "$d/nine"
taskset -c 2 experiments/levenshtein/packing/run.sh "$d" \
  levenshtein-words.txt input.txt input.txt levenshtein-words.txt "$d/nine"
```

For nine equal-length words at a batch boundary (at least 512 bytes), text
`j` meets patterns `j-4` through `j-1` modulo nine. Exactly one orientation
of each pair has forward difference 1 to 4. Three consecutive texts use
windows into six pattern lanes. Clone the emitted triples in scratch with a
64-byte profile stride and load offsets 0, 8 and 16 bytes. Each 32-byte load
stays in one cache line. Three triple sweeps per block cover all 36 pairs.
This assembly transformation is experimental, not a Lean proof.

CPU 2, Intel Core Ultra X9 388H, GCC 16.2.1. Whole hybrid medians in ms,
100 alternating calls per side after warmup. Every result checked against
scalar DP. Direct tests also cover random byte strings at lengths 1, 63,
64, 65, 128, 129, 512 and 513.

| Words | Pairs | Original | Packed |
|---:|---:|---:|---:|
|72|2556|0.436586|0.394624|
|88|3828|1.55170|1.55458|
|88|3828|1.45989|1.46528|
|72|2556|0.343106|0.309913|
|9|36|0.178783|0.144392|

Absolute times varied. Within runs the 72-word input took about 9.6% less
time and the isolated nine took 19.2% less. The 88-word control keeps its
25-word cyclic suffix unchanged.

## Integrated paths

The normal driver now selects the three-window cover when the final nine
patterns at a batch boundary have a common length of at least 512 bytes.
The algorithm depends on lengths, not particular strings. Other suffixes
retain the triangular or 25/33-word cyclic schedules. `Windows.coverage` in
`FormLang/Experiments/MyersFused.lean` checks all 36 distinct, valid unordered
pairs. `Windows.withinLine` proves the 8-byte lane accesses stay within the
64-byte profile row. The specializer derives each surface's own emitted
triple. `run.sh` checks their complete text sections, not just the main loop.
These checks do not prove native machine semantics or elapsed time.

For a byte range spanning at most 33 values, the C++ driver compares two
32-byte vectors to each candidate byte, combining their movemasks into one
64-bit equality profile per lane. A partial block reads the last 64 in-bounds
bytes and shifts off the prefix. All six live lanes are written, including
for absent keys. The bounds scan includes every text in the suffix. Wider
ranges use scalar bit insertion, clearing only rows that can be read. The
72-word fixture uses the vector path; lengths under 64 always use scalar.

Run `taskset -c 3 experiments/levenshtein/run.sh FILE --windows` to compare the
final path with the triangular baseline or `--profiles` to isolate profile
construction. Every timed call is checked against scalar DP. Startup tests
exercise every surface on nine arbitrary binary strings including duplicates,
lengths 1, 63, 64, 65, 128, 129, 511, 512 and 513, and alphabet widths 33,
34 and 256. CPU 3 development comparisons (median of eight 51-call medians):

| Comparison | Control ms | Candidate ms | Saved |
|---|---:|---:|---:|
| 72 triangular vs overlapping, before vector profiles | 0.30158 | 0.27094 | 10.2% |
| 72 scalar vs vector profile builder, both overlapping | 0.32582 | 0.31768 | 2.5% |
| 88 triangular vs overlapping, unchanged 25-word path | 1.37149 | 1.37277 | none |

Compare within rows; different CPU frequencies make the absolute numbers
across rows incomparable. The original `packing/run.sh` uses the archived
prototype header and pinned driver, not the integrated profile code.

### Final integrated result

Session `4aa13f00fd3b4f93b7af017b80e58ec2` on CPU 3 measured 0.2649 ms
for x86!, 0.2651 ms for Sys and 0.2652 ms for asm!. The generated 10,925-byte
text sections were identical. In separate session `63ea9ddbd08249d4a4ee9be6b05f254f`,
`--windows` measured **0.33755 → 0.29637 ms** (12.2% less time). All four
ABBA blocks favored the new path. This comparison includes both the window
cover and the profile builder. Do not add the percentages from the separate
development runs or infer a speedup from absolute leaderboard times.

Clang ASan + UBSan builds of the C++ driver passed both fixtures and six
synthetic nine-string inputs covering 512–1001 bytes and variable alphabets.
These tools do not instrument the emitted assembly itself. The mathematical
coverage check and differential comparisons are separate checks.

## Analytical optimality, without a schedule search

[MyersOracle.lean](../../../FormLang/Experiments/MyersOracle.lean) asks a
stronger question than counting lanes: can a correct adaptive strategy infer a
missing distance? Its only input access is a batch of at most `k` exact pair
distances per round. Word lengths and indices are known. Computation between
queries is free. Queries can be arbitrary pairs, not necessarily sharing a text.

* `lower` proves that for any fixed positive lengths and `n ≤ 256`, some
  input forces all `n(n−1)/2` pairs. Give each word its own repeated byte.
  Merging two symbols preserves all other distances, even at unequal lengths.
  A skipped pair would give two indistinguishable transcripts but different
  correct answers. `optimal` proves that for `n = 2k+1`, the strategy asking
  for each word's `k` cyclic predecessors attains the lower bound in `n` rounds.
* `nine` still requires nine rounds of four for nine **distinct nonconstant**
  equal-length words of any length at least three. For length 750, use
  `nine 747`. Use 748 common bytes of value 255 followed by `i,i` in word i.
  All pairs have distance two. Changing the penultimate byte of i to j makes
  only that pair distance one. The last bytes keep all words distinct. A single
  edit between equal lengths can only substitute, so the shared prefix cannot
  create any cheaper answer. The proof works on the Levenshtein recurrence.
* `cyclic_cover` and `window_cover` prove coverage by the short or wrapping
  gap between indices. `lane_correspondence` identifies the reversed lanes in
  `packed9`; three groups of three text windows realize the nine logical rounds.

A logical round is **not** a CPU instruction, a physical triple call or a
64-bit block. The lower bound concerns worst-case distance queries, not this
specific file. The hard inputs are deliberately easy for a program reading
raw bytes: it could strip the common prefix and inspect the last two bytes.
This is why the result does not certify Myers, the hybrid driver or CPU time.

```sh
lake build FormLang.Experiments.MyersOracle
scripts/check-proof.py FormLang/Experiments/MyersOracle.lean
```
