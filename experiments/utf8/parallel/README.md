# One buffer, multiple UTF-8 validators

Run `experiments/utf8/parallel/run.sh` for the Lean and native checks, or append
`--bench` for timings. Requires the parent experiment's x86-64 environment,
GCC with OpenMP and at least eight available cores. Downloads the same pinned
simdutf 9.5.1 amalgamation as the single-thread experiment on cache miss.

For each nominal cut, start at the greater of that offset and the previous
adjusted cut. Skip continuation bytes (`80` through `BF`) until EOF or a
non-continuation. This assigns each byte exactly once, even when an invalid
run crosses multiple cuts. Such a run may cause linear serial work. Missing
continuations are not repaired: the shard ending in an unfinished scalar fails.

`FormLang/Experiments/Utf8Split.lean` proves `Split.shards_iff` against
`FormLang.Utf8.Valid`, for arbitrary byte lists and arbitrary lists of relative
cut offsets. For an absolute target `t` and previous cut `p`, use the natural
number offset `t - p` (saturating at zero). This is a grammar theorem, not a
proof of generated assembly, the C++ translation or OpenMP. Both parallel
implementations are tested against unsharded simdutf, including truncated and
mutated scalars, empty shards and long runs of continuation bytes.

The one-worker case calls the validator directly. Larger teams use the same
partitioner, OpenMP static scheduling and AND reduction for both validators.
Times include partitioning, dispatch and synchronization, with warmed teams
and repeated valid buffers. Each reported throughput is the median of ten
64 MiB batches per validator, alternating order. GB/s counts input bytes once,
not once per worker. The ratio compares equal team sizes, not scaling relative
to one worker. Mixed core types, cache residency, frequency and contention all
matter. These observations are not hardware guarantees.

[Observed results](results.txt): 32 MiB mixed reached 72.28 GB/s with eight workers vs 46.45 for parallel simdutf. Eight workers lost to simdutf on 1 MiB ASCII and mixed. Thread overhead makes this unsuitable as a universal default.
