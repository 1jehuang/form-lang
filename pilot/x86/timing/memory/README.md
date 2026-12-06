# CPU12 dependent random-load latency

**Observed, not proved.** On this Intel Core Ultra X9 388H the median cost per load rose from 1.64 ns at 32 KiB to 6.85 ns at 64 KiB, 10.61 ns at 2 MiB, 52.68 ns at 4 MiB and 160.76 ns at 128 MiB. CPU12 sysfs reports a 32 KiB private L1D and a 4 MiB unified L2 shared with CPUs 13–15, with no L3 entry for CPU12. The largest set exceeds the last cache reported for this CPU by 32×. This is not a measurement of another core type's L3.

Reproduce on Linux x86-64 with CPU12 available, 64-byte lines and 4 KiB base pages, from this directory:

```sh
./run.sh rerun
python3 summarize.py rerun/raw.csv > rerun/summary.csv
```

Each repeat rebuilds a seeded shuffled Hamiltonian cycle of virtual addresses, one pointer per 64-byte line. Bytes are the node arena footprint, not pointer payload; the temporary permutation is freed before timing. A full untimed lap faults in and warms the arena, then at least 1,048,576 serial pointer loads (whole laps) are timed with `CLOCK_MONOTONIC_RAW`. Huge pages are disabled for this mapping. Seven sweeps rotate the size order; no outliers were discarded. `observed/loop.txt` shows two dependent loads per steady-state loop iteration. `summarize.py` checks sizes, repeat counts, endpoint CPUs, whole laps and ns/load arithmetic.

Affinity is restricted to CPU12 throughout, not an exclusive CPU reservation. Before/after snapshots record cache topology, power settings, frequency and system load; frequency is not locked. The raw observations include faults and involuntary context switches bracketing each timed region (2 minor, 0 major faults and 830 involuntary switches total). Timings include possible descheduling, translation, loop overhead and contention. No counter attribution or subtraction was performed: neither exact cache-hit latency, DRAM-only latency, bandwidth, cold-start cost nor a production cost bound follows from these data.
