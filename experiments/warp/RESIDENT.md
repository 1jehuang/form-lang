# Form Warp: resident scheduling and mutable cold storage

[Initial pilot](README.md) · [Tuned trials](resident-tuned-arc.jsonl) · [Original trials](resident-arc.jsonl) · [Rented CPU and CUDA results](RENTED.md) · [Rental prices and launcher](HOSTED.md)

## Follow-up: give both engines a specialized path

**Small wakes favored the CPU. Large mixed and counter resumes favored the Arc.** These are two new independent builds at `1104da316` on the same Core Ultra X9 388H and integrated Arc B390. We preserved the original Form images, requests, completion counts and storage sizes. The follow-up adds a single-pass decoder that emits replies, smaller CPU teams, ragged interleaved counter execution and a direct GPU mailbox path. One-minute load at the four endpoints was 16.9, 15.8, 14.5 and 13.7. Compare controls **within** each pair, not changes in absolute speed between pairs.

### Keeping a million messages resident

Each batch processes 1,048,576 messages in one invocation. Rates use all 22 measured wall times per method, including stalls. The direct GPU grid improved throughput **1.37× over tickets** within this pair, but AVX2 still led it by **1.81×**. The direct grid does not perform general scheduling.

| Method | Wall median ms A / B | Pooled p95 ms | Million messages/s |
|:--|--:|--:|--:|
| CPU AVX2 | 3.940 / 4.598 | 5.246 | 247.29 |
| Arc direct grid | 4.386 / 9.002 | 14.280 | 136.99 |
| Arc tickets | 3.947 / 14.621 | 21.584 | 100.31 |
| CPU tickets | 31.984 / 33.987 | 41.532 | 30.51 |
| CPU direct grid | 49.695 / 58.765 | 64.682 | 18.81 |

Selecting a method on A and scoring it only on B gives **236.79 vs 110.47 million/s** for AVX2 vs Arc direct. The Arc direct **device** medians were only 2.969 and 3.422 ms. Across the pair, an average 3.625 ms of its 7.654 ms wall time was outside that event. This includes queueing, submission and waiting. A device-only rate would change the apparent comparison and does not measure delivered service.

### Where the winner changes

Million useful completions per second, **CPU / Arc**. Select one fixed method for each engine and column per workload by total wall time across A and B, not a different winner per trial. Hot starts from uncompressed state. Suspend includes a first turn, freeze, resume and reply. Visible begins from the compact checkpoint and produces the complete updated state and all replies in engine-local memory. The 1% column does the latter for 655 sorted random slots. It does not stand for 655 completions on mixed inputs.

| Workload | Hot | Suspend to reply | Visible, full | Visible, 1% |
|:--|--:|--:|--:|--:|
| Mixed | 16.80 / 11.57 | 5.27 / 9.30 | 8.42 / 19.16 | 2.10 / 1.39 |
| Pre-grouped mixed | 24.10 / 18.17 | 7.34 / 9.83 | 12.16 / 9.97 | 1.95 / 1.46 |
| Counter | 22.46 / 29.92 | 5.47 / 15.03 | 11.88 / 23.34 | 2.89 / 4.83 |
| Sparse | 91.31 / 17.83 | 13.77 / 16.98 | 21.96 / 30.18 | 8.11 / 5.26 |
| Repeated public source | 87.10 / 29.63 | 11.18 / 8.27 | 26.63 / 21.03 | 6.69 / 3.42 |
| Dense random | 70.74 / 16.78 | 17.38 / 9.33 | 37.58 / 21.92 | 18.95 / 6.91 |

- **CPU team size reversed five results.** Restricting these same samples to 16-thread CPU modes gives the Arc a 1.20× to 2.22× advantage in all six 1% cases. A single thread won on the CPU for all but counters. Mixed eager Warp restore plus native execution fell from 333.4 to 122.8 µs mean at one thread. The best Arc mixed path averaged 185.1 µs. These are sequential batch timings, not a claim about how many independent batches 16 cores could serve concurrently.
- **Test the choice on another build.** `--holdout` chooses a method including its team size on A, then scores only B. For 1% wakes, counters alone favored the Arc (2.31×). Selecting on B and testing A agreed on all six winners (1.80× for counters). Full visible mixed and counter batches also favored the Arc in both directions. The pooled full sparse advantage did not survive the A-to-B test (0.71×). Treat individual speedup magnitudes cautiously.
- **Stalls occur both inside and outside the kernel.** The slowest B fused mixed wake took 12.815 ms wall but only 0.071 ms inside the OpenCL event. The slowest sparse wake took 11.896 ms wall and 11.825 ms inside the event. Removing host waits alone cannot account for both. Fusing the decoder helped counter suspend on the GPU (4.360 vs 14.045 ms mean for eager Warp restore), but hurt shared-source suspend (8.716 vs 7.928 ms).
- **Density and wake latency are different objectives.** Snapshot sizes matched the [original table](#size-and-wake-up-cost) byte for byte. For sparse pages, Warp and Zstd-1 used 4.751 and 4.742 MiB. Median CPU single-page restore took 3.4 µs with Warp, 29.3 µs with LZ4 and 50.9 µs with Zstd-1. The frame codecs may need to expand a whole 64 KiB frame to read a 256-byte page. Arc single-page medians ranged from 54.9 to 71.0 µs. These are restores without execution.

## Original resident pair: why the CPU control matters

**The result reverses when the CPU gets its own execution strategy.** The GPU ran the million-message stream 2.21× faster than the CPU ticket loop, but AVX2 was 3.43× faster than the GPU. Each message produced 256 packed replies and carried the final digit forward. The CPU won both builds, not just a single fast sample.

| Engine, one batch of 1,048,576 messages | Median wall ms A / B | Pooled p95 ms | Million messages/s |
|:--|--:|--:|--:|
| Core Ultra X9 388H, 16 threads, AVX2 | 4.916 / 6.385 | 9.469 | 179.21 |
| Arc B390, resident tickets | 12.678 / 26.643 | 44.507 | 52.26 |
| Same CPU, resident tickets | 40.679 / 43.767 | 55.577 | 23.62 |

Two builds on 2026-12-30 UTC, 11 measured batches per mode per build, 16 CPU cores, GCC 16.2.1 and OpenCL driver 26.40.40196. One-minute load at the four endpoints was 15.1, 19.5, 20.1 and 24.6. Even the Arc stream **device** medians varied from 5.557 to 21.408 ms. Submission is not the only source of variation. Rates below are total useful completions divided by total wall time, stalls included. Select one fixed method per engine, case and contract across both builds, not a different winner on each trial. The p95s are descriptive order statistics from small samples, not service guarantees.

### Full batches

Million useful completions per second, **CPU / Arc**. Hot starts resident and uncompressed. Suspend includes the first turn, encoding, resume and materialized output. Visible starts at the already compacted checkpoint and ends with all reply bytes materialized in engine-local memory. Only compare engines within one cell. The first turn can retire some actors, so visible and suspend may have different denominators.

| Workload | Hot | Suspend to reply | Visible from checkpoint |
|:--|--:|--:|--:|
| Mixed | 13.23 / 7.63 | 4.52 / 5.77 | 7.13 / 4.81 |
| Pre-grouped mixed | 18.86 / 10.61 | 4.57 / 5.42 | 6.63 / 8.33 |
| Counter | 16.00 / 20.22 | 4.62 / 8.20 | 10.18 / 10.96 |
| Sparse | 49.36 / 16.66 | 5.63 / 10.44 | 13.48 / 14.54 |
| Repeated public source | 44.73 / 13.68 | 5.91 / 5.15 | 15.25 / 10.20 |
| Dense random | 38.52 / 11.50 | 7.37 / 6.56 | 16.81 / 11.31 |

- On the Arc, mixed tickets averaged 6.754 ms, online bucketing plus service 6.955 ms, pre-grouped tickets 3.068 ms, and mixed tickets with full transfers 12.134 ms. The benefit of pre-placement did **not** pay for the measured online strategy. Even for grouped tickets, a 0.585 ms median coexisted with a 14.010 ms p95.
- Emitting replies matters most for shared source. Mean Arc ticket time was 1.917 ms updating compact state alone versus 6.773 ms including output. The cursor is cheap because the actual map is deferred. Eager restore then run took 6.425 ms. For counters the ticket means were 5.247 and 5.978 ms without and with output. These are separately timed paths, not paired estimates of an isolated decoder cost.
- CPU controls include all eligible codecs. LZ4 plus eight interleaved counter chains won CPU visible counter service. LZ4 also won dense CPU suspend. The GPU's best hot counter mode used eight ordered sweeps, not the ticket scheduler. Use `python3 economics.py --all-modes resident-arc.jsonl` to see the alternatives. No laptop USD rate is assumed.

### Size and wake-up cost

Each snapshot starts after one 32-byte turn. Dense packed baseline **16.250 MiB**. Occupied MiB include directories. The final column is median wall time in microseconds to restore **one** randomly chosen page, CPU / Arc, 62 draws per method, no subsequent execution. CPU used one thread for this measurement.

| Workload | Warp | LZ4 | Zstd-1 | Dense / Warp | Restore one µs |
|:--|--:|--:|--:|--:|--:|
| Mixed | 8.593 | 8.479 | 8.274 | 1.89× | 4.5 / 59.2 |
| Pre-grouped mixed | 8.593 | 8.476 | 8.218 | 1.89× | 5.7 / 71.4 |
| Counter | 8.500 | 12.881 | 7.274 | 1.91× | 6.1 / 75.6 |
| Sparse | 4.751 | 5.411 | 4.742 | 3.42× | 5.2 / 71.1 |
| Repeated public source | 0.503 | 2.015 | 1.476 | 32.29× | 4.9 / 71.2 |
| Dense random | 16.500 | 16.252 | 16.252 | 0.98× | 3.5 / 89.7 |

Zstd used fewer bytes than Warp for **every private case**. Mixed data with only valid bytes and a tag would occupy 8.250 MiB before indexing. Most mixed savings therefore come from dropping padding. Warp buys independent mutation and random access. The public case wins on bytes only under the verified shared-base assumption. Dense random should stay hot.

Restoring **and finishing** 655 sorted random slots is different. In these first paired runs the Arc beat a fixed 16-thread CPU team by 2.19× to 4.14× on pooled throughput. Mixed completed 258 requests and pre-grouped mixed 243 because the same physical indices select different owners. The other cases completed 655. The follow-up above tests whether the full CPU team biased this result.

## Measurement contract

Compare the same Form FIP byte behavior on a 16-core CPU and an integrated GPU. A useful completion is an originally runnable request which **reaches its valid length**. Inert slots and partial work that merely exhausts credit do not enter the denominator. All work and submitted slots still cost time. In `mixed` and `grouped`, 32,553 requests complete from admission and 24,929 from a checkpoint after one turn. The other full-length cases complete 65,536. These are 256-byte actor messages, not processes, Jcode environments, browsers, HTTP transactions or virtual machines.

Each raw file contains two independent checked builds, not samples chosen from a tuning sweep. The first pair used `040a9d2cc`, the follow-up `1104da316`. Analyze them **separately**. Their generated kernels differ. Tests and output checks run outside the timers. One device and the CPU run in alternation by case, never simultaneously in this driver. The machine is shared with other work. Do not explain away stalls or quote the fastest kernel sample as service throughput.

## What runs

- [Grant.form](Grant.form) and [Debit.form](Debit.form) check the real `@image` for their respective register updates. The build tests a deliberately wrong operand in each. [build.py](build.py) lowers those actual subtract records and extracts the FIP response/state table from the checked native FIP program. The separate [byte oracle](cases.py) checks all 3,584 pairs. Two small proofs avoid reducing a much larger straight-line interpreter expression. The arithmetic in the native pilot is narrowed to unsigned 32-bit fields only for values bounded by 256.
- [schedule.h](schedule.h) runs a **bounded persistent kernel**. Each CUDA warp or 32-lane OpenCL workgroup atomically claims a pair of 32-actor cohorts. Each lane alternates up to two independent continuations, taking the full `min(remaining, credit, 32)` grant and debiting both resources. Work is returned behind the other live slot until retirement. No cross-workgroup wait, lock or host intervention between turns. Each worker keeps claiming until its first miss. With `P=ceil(ready/64)` and `G` workers the ticket must finish at `P+G`. This is a finite ready set, not an indefinitely running daemon, global fairness policy or asynchronous ingress protocol.
- `hot_online` builds a new 41-bucket ID permutation on the device, including histogram initialization, rank assignment, scattering and service. Bins group by five roles and eight possible turn counts plus stopped actors. Pages stay put, so gathering scattered words still costs bandwidth. `grouped` is a separate, pre-placed upper opportunity. It omits physical permutation costs and must not be called online grouping.
- `suspend_emit` queues first turn, freeze, compressed ticket service and full reply materialization in order with **one final host wait**, no state round trip or host allocator decision between stages. The same experiment permits eager restore and direct completion, including conventional CPU codecs. The pure compact service path updates private data in place without materializing hot pages. `compact` timing alone is not a delivered-output claim.
- `thaw_run` in the follow-up reads a compact checkpoint once to produce a separate dense continuation and reply. It executes while decoding instead of writing a hot page and then processing it in another dispatch. It advances the map boundary on verified public pages, skips absent sparse blocks, composes aligned palette pairs, and handles unaligned edges byte by byte. It does **not** update the input checkpoint. Tests compare both the output and unchanged source, including after partial in-place service. `fused_restore_run`, `fused_wake_pct_run` and `suspend_fused` charge this path for all pages, the selected 1%, or after first turn and freeze respectively.
- [mail.h](mail.h) tests sustained work. Each actor has 16 fresh, fixed, 256-command counter messages. The next one inherits the previous digit and starts with a query. A single worker launch processes **1,048,576 messages, 8,388,608 turns and 268,435,456 commands**. The kernel materializes every reply as an in-place nibble. No synthetic per-turn reset, refill, memcpy, host signal, checksum-only output or replay of already finished work. Both engines get the same pre-packed input, with physical tiling specialized to their access patterns. One 32-bit state per actor, 128 MiB of messages, one ticket. The CPU also gets a specialized AVX2 byte-shuffle implementation on supported x86 systems, not just a scalar rendition of the GPU kernel. The harness compares every output nibble and final digit against a one-command-at-a-time oracle.

- `mail_grid` in the follow-up assigns one work item to each actor. Fixed-depth, full messages permit fusing the logical turns without fetching tickets. Each GPU group stages the 2,560 two-command transitions (5 KiB) once. Even out-of-range threads in a partial group participate in the barrier. CPU grid service uses the same table and word layout directly. Neither this specialization nor the SIMD control implements a general ready queue.

These are native experimental backends, not a Form proof of C, NVRTC, the resource scheduler, the codec, the hand-specialized SIMD lowering, the FIP protocol or hostile-tenant isolation. The checked FIP transitions are real. The scheduling envelopes, source-image assumption and arrival distributions are synthetic. No tenant supplies an address or executable.

## Compact layout and lifetime

[resident.h](resident.h) uses one 4/9/9/9 state/cursor/fuel/length tag and one 3/29 kind/offset header per private record. Private offsets are 32-bit **word** indices. Pick the smallest eligible form at admission. Keep every byte, including replies and unused nonzero tails:

| Mode | Payload | Why updates do not need a larger allocation |
|:--|:--|:--|
| Raw | 256 B | Any value fits. |
| Prefix | valid length rounded to 4 B | All omitted bytes must actually be zero. No turn can write past length. |
| Sparse | 4 B bitmap plus occupied 16 B blocks | Only maps fixing zero. Counter zero can emit `?`, so counters are ineligible. |
| Palette | 128 B | Every stored command and reply is in a closed 16-symbol counter alphabet. The two-command table preserves both replies and the carried digit. Odd nibble boundaries use single commands. |
| Public | shared source byte offset in header | Only an immutable known image and a fixed byte map. Verify the **whole** page against the transformed prefix and original suffix before sharing. Progress changes the cursor. Actual bytes are produced and charged on restore. |

The public example is unusually favorable: 2,874 source bytes repeated across the entire population. It is not a content deduplicator for unrelated tenants. No private tenant data is shared. CPU and GPU may both use the representation. Neither saves bytes just by being a GPU.

Compact bytes count `8N + max(1,4W) + 4 + 272` for `W` occupied words including sparse masks, an allocator counter and both alphabet directions. Public images additionally pay `period+256` for the wrap suffix. The fixed transition tables use 12,608 bytes per engine outside the storage comparison. Ticket, ready IDs, validation, program/runtime memory and scratch are not per-snapshot data. The hot control uses `260N`. The CPU LZ4 and Zstandard level-1 alternatives use 64 KiB frames, `4N` tag bytes and 8 bytes per frame, retaining incompressible frames raw. They expand a touched frame at most once per sorted sparse selection.

`freeze` packs into worst-case staging. At compact admission only, one four-byte high-water mark read permits a device-local prefix copy to a right-sized allocation. `*_admit_once` includes this step, `*_pack` times only packing into provisioned capacity. After admission, all compact scheduling and mutation uses the short allocation. The driver separately keeps pristine test data for repeats and output buffers for validation. The sizes above are not RSS, peak VRAM or an observed tenant capacity ceiling. An implementation should keep hot storage if even the raw directory would expand it.

## Reproduce

Use the same trusted x86-64 Form environment as the first pilot, with GCC/OpenMP, the development headers for LZ4 and Zstandard, and a real little-endian GPU. On Debian the extra headers are `liblz4-dev libzstd-dev`. Run from `experiments/warp`:

```sh
uv run --python 3.12 bench.py --check
uv run --python 3.12 bench.py --rounds 11 > run-a.json
uv run --python 3.12 bench.py --rounds 11 > run-b.json
python3 economics.py run-a.json run-b.json
python3 economics.py --holdout resident-tuned-arc.jsonl
python3 economics.py --all-modes --json resident-tuned-arc.jsonl
python3 economics.py --all-modes --json resident-arc.jsonl
```

`--backend cpu` and `--backend opencl` select real individual backends. For a local NVIDIA device use the CUDA dependencies in [HOSTED.md](HOSTED.md) with `--backend cuda`. `--backend cubin` only compiles. A missing GPU never silently falls back to the CPU. No paid run is triggered by `bench.py`.

[Regression checks](test_resident.py) cover the entire block-mask and credit/remaining domains, every FIP byte in every word position, all 2,560 composed digit/command pairs, public-image mutation, nonzero padding, ragged and skewed queues, invalid or duplicate wake IDs, and exact continuation after partial wakes. Audit runs count each ticket claim and retirement, worker IDs, terminal misses, exact per-lane alternating turn order and a trailing canary. The independent [arena checker](resident.py) validates tags and payload partitions and compares every represented byte. At most 2²⁰ pages and 256 bytes per page keep indices and tickets within bounds. Only trusted, internally produced images are accepted.

For ordinary trials, two warmups then rotating method order. The stream rotates controls with one warmup. A single wake draws a random ID per trial (31 measured draws, one CPU thread). The 1% test wakes a sorted random subset of 655 IDs. The follow-up records the ID digest, times separate warmed CPU teams (16, 8, 4, 2, 1 in that order) and restores the original team afterward. `t1_` through `t8_` denote the smaller teams. Unprefixed CPU modes use the configured team except for single wakes. `eight` in a counter wake name means interleaved chains per worker, not eight workers. The last incomplete tile uses scalar cleanup, not padding.

Inputs are already resident except in `hot_transfers`, which uploads and downloads full GPU-native state. Allocation, initial placement, transposition, compilation, team configuration, selection construction, trial resets and checking are not charged. Wall time includes dispatch, counter clears where needed, and completion. OpenCL event spans start at the first kernel and end at the last, CUDA events bracket the whole submitted batch. Only wall time is used for economics. There is no remote client network latency in these timers.
