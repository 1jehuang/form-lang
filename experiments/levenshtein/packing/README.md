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
