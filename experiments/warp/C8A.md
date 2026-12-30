# Form Warp on the 96-core Just Rust machine

**The best tested CPU team used 72 threads, not 96.** It delivered 53.66 million mixed suspend-to-reply completions/s. The [recorded RTX PRO 6000](RENTED.md) delivered 487.24 million/s, 9.08× as many in the same time. At the refreshed GPU quote that is **13.30× as many per dollar**. The CPU won isolated restores and workloads that required full state transfers.

## What was measured

2026-12-30, 20:51–20:52 UTC. [Raw CPU records](c8a-2026-12-30.jsonl) from an already-running Just Rust Cloud Hypervisor guest on an Oregon c8a.metal-24xl, AMD EPYC 9R45, 96 physical cores, one thread/core, 192 GiB on the host. The guest exposed 96 CPUs on a single NUMA node, with a 16-core guaranteed share and borrowing while idle. OpenMP confirmed the requested team sizes. This was not exclusive access to the host. Scheduling delays and contention are in the timings. No new instance or GPU was rented. The four CPU runs incl. compilation and verification took 66.06 worker seconds ($0.095 of whole-host time, not a separate invoice).

One queue, 131,072 actors, 11 trials/mode, 31 single restores. Identical verified packet, 3,584 transitions, generated kernel and codec hashes, fixture hashes, wake IDs, commands and valid completions as [the rented run](modal-2026-12-30.jsonl). All 16 CPU case records passed the existing regressions and full reply checks. The mailbox has 1,048,576 stateful messages. All 11,420 wall samples are retained, including slow trials and one-off controls. The mixed row counts 65,210 valid replies, not all admitted actors.

OpenMP and native SIMD, GCC 13.2.0 `-O3 -march=native`, LZ4 1.9.4, Zstd 1.5.5, NumPy 2.5.5. The same `bench.measure` as the reference, first 96 and 48 threads for the full suite and then 24 and 72 for mixed only. The small-wake sweep also tests 8, 4, 2 and 1. To repeat with a **matching** checked packet and dependencies on an authorized machine, use `OMP_PLACES=cores OMP_PROC_BIND=spread GOMP_SPINCOUNT=10000 OPENBLAS_NUM_THREADS=1 nice -n 10 python3 bench.py --backend cpu --actors 131072 --rounds 11 --threads 96`. Vary `--threads` and use `--cases mixed` for the two shorter runs. `bench.py` sets passive waiting. `initial_affinity=96` is before OpenMP pins individual threads, `affinity=1` is the bound main thread, not the size of the parallel team. Rebuilding after a compiler or fixture change can invalidate comparisons.

## One fixed implementation and team per service

Price the **whole** CPU machine at the Linux on-demand rate of $5.17296/h even if some cores are idle. RTX was $3.1726/h at capture, $3.5326/h quoted at 20:48 UTC including two host cores and 6 GiB. Throughput is unchanged when repricing. Compute only, before credits. No idle, storage or deployment charges. Results are millions/s from total measured wall time, not best samples. Work/$ ratios above 1 favor RTX.

| Mixed service unless indicated | CPU | RTX | RTX work/$ original | RTX work/$ refreshed |
|:--|--:|--:|--:|--:|
| Hot resident | 185.85 | 904.68 | 7.94× | 7.13× |
| First turn, freeze, resume and reply | 53.66 | 487.24 | 14.81× | 13.30× |
| Full checkpoint to reply | 73.24 | 817.88 | 18.21× | 16.35× |
| Wake 1% and finish | 14.86 | 11.02 | 1.21× | 1.09× |
| One restore only (median 1.24 vs 13.60 µs) | 0.814 | 0.074 | 0.15× | 0.13× |
| CPU hot vs GPU full upload, service and download | 185.85 | 25.04 | 0.22× | 0.20× |
| Packed counter mailbox | 2,326.04 | 9,032.65 | 6.33× | 5.69× |

For mixed suspension, 24, 48, 72 and 96 threads achieved 43.15, 49.70, 53.66 and 21.41M/s respectively. CPU `suspend_emit` won at 72. RTX `suspend_fused` won overall. Requiring `suspend_emit` on RTX gives 280.07M/s, still 7.64× the work/$ at the refreshed price. Choosing the team **and** implementation on the first five trials, then scoring only the last six gives 53.59 vs 488.02M/s and 13.34× for the unrestricted comparison. This is not independent fleet replication.

Replay locally, without accounts or provisioning:

```sh
python3 c8a.py
python3 c8a.py --split-trials
python3 economics.py c8a-2026-12-30.jsonl modal-2026-12-30.jsonl
```

Do not infer savings for building Rust, full sandboxes or AI agents. Concurrent independent queues could use the CPU differently. The guest's resource share is neither its measured throughput nor a cap on CPU usage. These results do not measure capacity at full multi-tenant load.
