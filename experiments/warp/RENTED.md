# Form Warp on rented CPUs and NVIDIA GPUs

**The RTX PRO 6000 gave the best value for large, mixed batches that stayed on the device. Moving all state across the host boundary reversed the result.** The L4 was the lower-cost choice for waking 1% of actors. The CPU was cheapest for restoring a single page. The H200 did not win a cost comparison here.

This is a warm throughput experiment with bounded Form byte handlers. It does not measure an OS, browser, arbitrary guest program, networked service, isolated VM or AI-agent session. A completion is not a tenant or a session.

## What actually ran and what it cost

One sequential, single-use Modal Function per target, 2026-12-30 19:05–19:09 UTC. [Raw responses](modal-2026-12-30.jsonl) from the benchmark at `edad7eeeb`. CPU: 16 allocated cores, 8 GiB, 16 usable threads, GCC 12.2.0. The worker did not expose its CPU model. GPUs: two host cores and 6 GiB each, CUDA driver API 13050, no reported kernel timeout. The three GPUs **executed** the kernels, not just the compiler.

| Worker | Actual device | USD/h incl. host | Worker s | Client s | Modal usage USD |
|:--|:--|--:|--:|--:|--:|
| CPU | Model unavailable | 0.8208 | 73.13 | 95.32 | 0.01656719 |
| RTX PRO 6000 | Blackwell Server Edition, SM 120, 188 multiprocessors | 3.1726 | 16.79 | 23.57 | 0.01768248 |
| L4 | SM 89, 58 multiprocessors | 0.9426 | 39.79 | 43.39 | 0.00931646 |
| H200 | SM 90, 132 multiprocessors | 4.6826 | 50.79 | 56.96 | 0.07413685 |

**$0.11770298** was attributed to these four app IDs in the workspace's hourly usage report as of 19:13 UTC. This includes reported host, GPU and network costs, not necessarily a final invoice. All four apps showed stopped and zero tasks. The [preflight estimate](HOSTED.md) was $0.646584 with startup and idle. Worker time includes compilation, checks, setup and results. Client time also includes scheduling and image preparation. Neither is a throughput denominator or a bill.

## Which service is cheaper?

The mixed batch has 131,072 slots with 256-byte pages and independent role, length and credit. It executes 11,127,883 commands. From admission, 65,210 requests reach their valid length. From the checkpoint after one turn, 49,820 finish. Selecting 1,310 slots from the checkpoint yields 494 completions. We charge all time, but do not count inert slots or requests that merely run out of credit. Replies are actual materialized outputs, local to the engine unless the row says otherwise.

**Million useful completions per second** from total wall time, including stalls. Compare across a row, not down a column. Last column is completions per dollar versus the best measured CPU method. The mailbox is a separate uniform workload.

| Service | CPU | L4 | RTX PRO 6000 | H200 | Best value |
|:--|--:|--:|--:|--:|:--|
| Hot, already resident | 39.30 | 284.61 | 904.68 | 399.16 | L4 6.31× |
| First turn, freeze, resume and reply | 10.11 | 107.28 | 487.24 | 244.66 | RTX 12.47× |
| Full checkpoint to reply | 17.41 | 242.37 | 817.88 | 531.25 | RTX 12.15×, L4 12.12× |
| Wake 1% and finish | 2.41 | 11.17 | 11.02 | 8.51 | L4 4.04× |
| Hot CPU vs full GPU upload, service and download | 39.30 | 1.32 | 25.04 | 2.36 | CPU, 6.07× vs RTX |
| Packed counter mailbox | 307.78 | 903.89 | 9,032.65 | 5,910.87 | RTX 7.59× |

- **Scheduling matters.** The best mixed suspend path on all four workers was `suspend_fused`. It decodes and finishes directly from a read-only checkpoint into a separate output. It is not the general ticket scheduler. The RTX `suspend_emit` path actually alternated bounded turns on mutable compressed pages before emitting replies. It delivered 280.07 M/s, **7.17×** the best CPU value. L4 tickets delivered 85.69 M/s and **7.38×** the CPU value. These comparisons do not require the CPU to imitate a GPU.
- **Transfers matter.** Each `hot_transfers` trial uploads and downloads 32.5 MiB each way in GPU-native layout, using blocking copies. With the same ticket scheduler, mean RTX mixed time was 173.19 µs resident vs 2,604.68 µs including copies. The economic comparison uses the faster native CPU control, not CPU tickets. Across all six full-transfer cases the CPU delivered 3.03× to 6.99× more work per dollar than the best tested GPU path. This is not a limit on overlapped transfers or small deltas.
- **Small wakes are not single wakes.** The L4 was cheapest at 1% for all six cases. But median isolated mixed restore without execution was 10.85 µs CPU, 13.60 µs RTX, 23.14 µs L4 and 27.72 µs H200. CPU was cheapest for every single-page case. A one-thread CPU method still pays for the entire 16-core worker. Concurrent independent CPU queues could materially change the small-batch economics.
- **The stream is a specialization.** Each batch processes 1,048,576 stateful 256-command messages, eight per actor. The fastest GPU method, `mail_grid`, assigns one owner per actor and fuses fixed turns. The CPU used `mail_simd`. RTX `mail_tickets` alone achieved 2,333 M/s, **1.96×** the value of the best CPU method. The grid's 128 MiB packed payload is read and overwritten in place. Logical bytes processed are not measured DRAM traffic. These small, repeatedly placed working sets can benefit from cache.

## Cost for a full suspension

USD per **billion** useful completions if the allocated worker is continuously busy at the measured rate. Includes the first turn, encoding, remaining execution, dispatch, synchronization and complete reply materialization. Excludes idle time, device placement, compilation, allocation, trial resets, validation, external I/O and networking. No CPU or GPU rate is inferred from laptop measurements.

| Workload | CPU | L4 | RTX PRO 6000 | H200 | Best work/$ vs CPU |
|:--|--:|--:|--:|--:|:--|
| Mixed | 0.0225606 | 0.0024406 | 0.0018087 | 0.0053165 | RTX 12.47× |
| Pre-grouped mixed | 0.0237394 | 0.0021496 | 0.0017346 | 0.0047482 | RTX 13.69× |
| Counter | 0.0163054 | 0.0012111 | 0.0009284 | 0.0031193 | RTX 17.56× |
| Sparse | 0.0099320 | 0.0007980 | 0.0006266 | 0.0017579 | RTX 15.85× |
| Shared public source | 0.0101979 | 0.0006973 | 0.0007682 | 0.0022106 | L4 14.62× |
| Dense random | 0.0099160 | 0.0019590 | 0.0011039 | 0.0036351 | RTX 8.98× |

For example, the mixed RTX run did 48.21× the work per second for 3.87× the hourly price. The ratio is 12.47×, **not** a 48× cost advantage. Almost-ties such as mixed full restore on L4 and RTX are not evidence of a reliable ordering. Pre-grouping excludes placement and sorting. The shared public case checks a common immutable image, not deduplication of arbitrary private data.

**Storage is not a GPU-only benefit.** All engines produced identical Warp sizes. Mixed hot state was 32.5 MiB vs 17.173 MiB in Warp, 16.943 MiB in LZ4 and 16.530 MiB in Zstd-1. Sparse snapshots were 9.479, 10.643 and 9.458 MiB respectively. CPU median sparse single-page restore took 10.93 µs in Warp vs 24.87 µs for LZ4 and 44.18 µs for Zstd. This measures the occupied representation, not peak RAM or maximum tenant capacity.

## Reproduce the analysis without renting

```sh
python3 economics.py modal-2026-12-30.jsonl
python3 economics.py --all-modes --json modal-2026-12-30.jsonl
python3 economics.py --split-trials modal-2026-12-30.jsonl
```

For each worker and contract choose a fixed mode by total wall time over 11 trials, never by the fastest sample. `USD/billion = hourly_USD / (3.6 × million_completions_per_second)`. The 31 single-wake draws measure restorations only. `--split-trials` chooses on the first five and scores only the last six (15/16 for single wakes). All 37 cost winners above and across the six fixtures agreed under this split, counting CPU hot vs the GPU round trips. Mixed suspend was 12.48× and mailbox 7.44× on the later samples. This is a within-worker check, **not** an independent fleet replication.

All 28 case reports matched the local input digests, selected IDs and useful-work counts. Form, FIP, grant, debit, public image, kernel source and CPU codec source identities matched the [checked laptop build](RESIDENT.md). Device regressions and output checks were mandatory. The raw records retain 9,160 wall samples and 4,023 CUDA event samples, including warm service controls, separate one-off admissions and stalls. No sample was dropped. The CUDA names in this first capture have fixed-width padding. Future captures trim it.

The next useful test is a working set larger than cache with irregular arrivals and small request/reply transfers, against CPU workers running multiple queues concurrently. The current results justify that experiment, not a price prediction for a complete sandbox.
