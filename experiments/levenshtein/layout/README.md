# Native text layout and byte-lane trials

Question: is it worth avoiding the `shl eax, 5` in each native profile lookup,
shrinking the profile, or packing up to 32 independent short patterns?
Compare against the planned hybrid AVX2 driver including all conversion,
allocation, scoring and output work. Reject a mismatch at **any** pair, or a
change that only helps one target corpus. These are local observations, not
cycle bounds or evidence of equivalence on all inputs.

Run from the repository root with a directory produced by `Emit.lean` (only
`native.s` is read) and whitespace-separated inputs:

```sh
d=$JCODE_SCRATCH_DIR/levopt
python3 experiments/levenshtein/layout/run.py "$d/profile" "$d"/{words,legacy,words,legacy,words,legacy}
```

`run.py` uses `git show` to read `bench.cpp` and both local headers at
`a46a1e3`, so that commit must be available locally. Use `native.s` emitted
at that revision (SHA-256 `928ff2b89ef204821f05ffd3d6ff8b5e1a1d1842f0434866a0432c9ff7da5256`),
not the Sys or asm! emitters. The baseline and both unchanged-lookup variants share the same
assembly addresses. No generated files or runtime switches are installed.

* **offset**: after unary filtering, pack the text once in a flat `uint16_t`
  array, `32 * byte` (at most 8160). Read a word and advance by two bytes,
  keeping pattern bytes and scores in original units. This removes the shift
  at the cost of doubling the text load footprint.
* **compact**: remap up to 64 symbols into one byte each, `4 * rank`. Use
  `[rdx+rax*8]` to index the 2 KiB profile, down from 8 KiB per block.
  **ascii** instead scans for high bits, then uses the original shift and
  direct indexing into a 4 KiB profile. Both revert to the baseline driver
  outside their domains. Both corpora fit both domains.
* **lanes**: allow 17 to 32 patterns per batch when all fit in eight bits.
  Replace `vpaddw` with `vpaddb` in the four single-block short kernels.
  Doubling via addition supplies a lane-local left shift, and no outgoing
  carry or byte right shift is needed. Score with masked byte popcounts.

## Observed times

Core Ultra X9 388H, CPU 0 via `taskset`, GCC 16.2.1 `-O3 -mavx2 -mpopcnt`.
Each block has 10 warmups then 301 rounds in seeded shuffled order. Input
sorting and per-result comparison to `scalar<nullptr>` are outside the timer.
All warmups and samples matched all 2,556 pairs for words and 3,828 for legacy.
Medians in microseconds, in run order. The third block slowed for all
variants, so compare within a column, not across blocks.

| variant | words 1 | words 2 | words 3 | legacy 1 | legacy 2 | legacy 3 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| baseline | 285.508 | 284.617 | 314.605 | 1181.82 | 1182.75 | 1386.59 |
| offset | 286.412 | 286.516 | 316.999 | 1178.26 | 1179.05 | 1385.42 |
| compact | 286.438 | 286.423 | 315.376 | 1182.30 | 1183.23 | 1386.76 |
| ascii | 283.430 | 283.249 | 313.248 | 1180.74 | 1181.67 | 1385.47 |
| lanes | 285.203 | 284.446 | 314.778 | 1182.02 | 1182.52 | 1386.07 |

Neither shift removal wins across both. Direct ASCII profiles saved 0.43 to
0.73% on words and under 0.1% on legacy, too small to justify a new fast
path here. Each target has just one non-unary pattern of at most eight bytes,
so the byte kernels never run on those inputs. For 128 synthetic eight-byte
words the byte lanes reduced median time from 17.164 to 14.833 us (8,128
pairs). The binary control, including arbitrary bytes, empty strings and
length boundaries, also passed (9,730 pairs, 21 rounds). Keep these as
experiments, not changes to the shared driver.
