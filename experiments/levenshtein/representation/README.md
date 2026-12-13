# Memoized multi-byte edit transitions

This standalone Four Russians probe asks whether reusing a whole square of
Levenshtein DP can reduce work on the [two fixtures](../README.md). From the
repository root, with the pinned files there:

```sh
g++ -std=c++17 -O3 -Wall -Wextra experiments/levenshtein/representation/tiles.cpp -o "$JCODE_SCRATCH_DIR/tiles"
taskset -c 5 "$JCODE_SCRATCH_DIR/tiles" levenshtein-words.txt input.txt
```

A square's top and left edges have unit-bounded differences (insert or delete
one byte), encoded in base 3. Subtracting the corner distance preserves the
edit recurrence. The two edge codes plus the B-by-B equality bits therefore
suffice to compute the outgoing edge differences. A direct-mapped 4 MiB
memo table starts empty per width and fixture. A full key check prevents hash
collisions from changing results. Each miss runs B² scalar DP cells. The probe
uses ordinary DP for the first `len(text) % B` rows, pads trailing pattern
columns with mismatches and sums only real columns on the last row.

## Observed counts, not runtime estimates

After dropping unary words as in the hybrid, lengths are sorted stably and
the shorter word is the pattern. All seven widths agreed with scalar DP on
1,035 and 1,891 unordered pairs respectively, plus 2,485 generated pairs
including empty, binary and arbitrary-byte strings.

| B | words lookups | words misses | legacy lookups | legacy misses |
|---:|---:|---:|---:|---:|
| 2 | 9,071,766 | 807 | 52,430,766 | 890 |
| 3 | 4,054,262 | 21,024 | 23,358,262 | 48,996 |
| 4 | 2,290,084 | 147,255 | 13,163,012 | 644,626 |
| 5 | 1,470,605 | 371,686 | 8,437,805 | 2,161,199 |
| 6 | 1,025,894 | 512,625 | 5,870,894 | 3,179,217 |
| 7 | 757,170 | 526,796 | 4,338,674 | 3,273,022 |
| 8 | 579,266 | 473,123 | 3,297,842 | 2,894,449 |

For comparison, `ceil(len(pattern)/64) * len(text)` summed over pairs gives
738,214 and 3,738,214 scalar Myers block steps before SIMD batching. Only
B=8 needs fewer lookups than those counts. But its misses alone recompute
30,279,872 of 36,152,896 and 185,244,736 of 209,384,896 cells' worth of work,
including any padded columns. This excludes equality construction and partial
rows. Small tiles reuse well but require many more lookups. These counts do
not suggest replacing the SIMD kernel with this representation. Misses are
memo-table misses, not hardware cache events or distinct-key counts.
