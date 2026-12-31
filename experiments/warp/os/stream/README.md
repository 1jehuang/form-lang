# Native Form OS and Warp on the Arc B390

**Keep the CPU sandbox.** Moving the Form supervisor and FIP scheduler from the
[GPU interpreter](../SANDBOX.md) to native GPU instructions closed much of the
gap. It did not give live residency a verified throughput lead. On the shared
Core Ultra X9 388H laptop, preloaded KVM won on aggregate in **all 14 matched
configurations** in each of two complete runs. Live Arc sessions used less
process CPU in all 14. A **prebooted reset**, not a live session, beat fresh KVM
on the smallest single-post workload.

This compares **where the Form relay runs**. Both sides run the same GPU Rust
compiler and a fresh independent CPU compiler for every batch. Neither side
executes the resulting code. The fixtures are bounded Rust `const fn` programs,
not arbitrary crates, `rustc` builds or production tenant workloads.

## What was measured

One window contains **guests × posts** batches. Each guest boots once per
window except for `reset`. A post is one batch per guest. Four guests have
private state and execute together, but compiler launches use one ordered Arc
queue and the CPU checks run successively, with up to four threads each.

| Path | Guest work and input availability | Completion |
|---|---|---|
| `stream` | Fresh Arc boot. Only total byte count known to the guest at open. Upload each new post after the previous GPU event. | Provisional compile per post. One real EOF and exit per guest, then admission, retirement and independent comparisons. |
| `kvm` | Fresh CPU KVM guest per slot with **all posts concatenated at boot**. Concurrent VMs for four slots. | Check actual FIP bytes in the parent and again through the worker pipe. Queue the whole group of GPU compiles, read back and compare. |
| `reset` | Copy a pristine on-device template of the matching length before the first post. Same post protocol as `stream`. | Charge the copy, not template creation. Fixed initial state and repeated entropy. Not cross-tenant reuse. |
| `direct` | Fresh uninterrupted native Arc boot with a single input already present. | One slot and one post only. Unlike `direct` in the older interpreter report, **includes Form OS**. |

This matches boot amortization and verified output, **not arrival semantics**.
KVM can coalesce reads and queue the group without per-post waits. Arc can
start real work before later bytes exist. The timed fixtures repeat known
inputs, with no artificial interarrival delay. Separate correctness tests
generate random source only after open and the preceding compile completion.
We did not measure a persistent KVM guest accepting those live arrivals.
Neither a response-time win for that case nor per-post verified delivery
follows from these numbers.

## Results, 2026-12-31 UTC

[Final records in execution order](arc-2026-12-31.jsonl) ·
[build and hardware checks](arc-2026-12-31.txt) ·
[earlier blocking-read records](arc-blocking-2026-12-31.jsonl)

Final run, **verified batches/s** for the three rate columns. `S / K` means
live stream / preloaded KVM. Wall is the median **whole-window** time in ms.
CPU is total process CPU ms divided by successful batches. Wins count trials
in which the stream had lower wall time than KVM. One function has 262,144
table entries. Larger batches have 1,024 entries per function. The three
requests are 1,036 / 265,216 / 1,060,864 bytes and deliver 1,050,624 /
1,572,864 / 6,291,456 ELF bytes per batch internally.

| Functions | Guests | Posts | Stream/s | KVM/s | Reset/s | Wall ms S / K | CPU ms/batch S / K | S wins |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 18.15 | 22.26 | 32.09 | 55.22 / 43.29 | 13.77 / 25.40 | 1/8 |
| 1 | 1 | 4 | 39.75 | 47.45 | 58.73 | 103.46 / 80.26 | 13.93 / 17.02 | 3/6 |
| 1 | 1 | 32 | 93.67 | 121.70 | 97.87 | 324.14 / 257.49 | 11.90 / 12.45 | 0/6 |
| 1 | 4 | 1 | 46.97 | 58.67 | 69.80 | 84.93 / 65.68 | 13.44 / 19.79 | 1/6 |
| 1 | 4 | 4 | 103.39 | 112.79 | 109.00 | 155.37 / 137.52 | 10.86 / 13.01 | 2/6 |
| 1 | 4 | 32 | 136.56 | 149.66 | 138.20 | 934.61 / 856.76 | 10.65 / 11.43 | 0/6 |
| 256 | 1 | 1 | 14.49 | 25.02 | 18.14 | 65.29 / 35.80 | 22.96 / 33.90 | 0/8 |
| 256 | 1 | 4 | 28.24 | 48.53 | 34.33 | 137.26 / 85.13 | 21.62 / 26.54 | 0/6 |
| 256 | 1 | 7 | 33.58 | 59.84 | 38.47 | 207.37 / 117.07 | 22.07 / 25.56 | 0/6 |
| 256 | 4 | 1 | 34.01 | 42.09 | 44.70 | 113.35 / 93.61 | 21.49 / 31.64 | 0/6 |
| 256 | 4 | 4 | 61.78 | 74.14 | 61.90 | 252.43 / 213.49 | 19.86 / 26.51 | 0/6 |
| 256 | 4 | 7 | 63.96 | 75.51 | 66.74 | 408.79 / 351.47 | 19.72 / 25.72 | 0/6 |
| 1024 | 1 | 1 | 8.22 | 14.91 | 11.00 | 125.44 / 65.70 | 69.18 / 88.47 | 0/8 |
| 1024 | 4 | 1 | 18.43 | 23.40 | 20.39 | 216.07 / 166.08 | 65.40 / 91.93 | 0/6 |

* **One request:** even the uninterrupted native `direct` medians were
  51.10 / 65.02 / 124.70 ms versus 43.29 / 35.80 / 65.70 for KVM. For the
  smallest shape, `reset` won 8/8 single-guest and 6/6 four-guest pairs. It
  excludes a real boot. There is no corresponding KVM snapshot competitor.
* **Four guests, 32 small posts:** 768 checked batches in 5.624 s versus
  5.132 s. The native window was slower in all six pairs, by 53.9 to 110.8 ms.
  Its median post phase was 167.12 ms, about 5.22 ms per four-way
  provisional round. That is **not** response latency. Nothing was eligible
  before terminal checks. The window median was 934.61 ms. Fresh CPU
  comparisons alone consumed 70.86% of summed wall time. Median
  summed OS / Warp events were 51.53 / 115.92 ms.
* **Sensitivity:** the stream won 7 of 90 individual pairs. Dropping any one
  matched pair within any configuration still leaves the best stream/KVM
  rate ratio at 93.36%. This is an outlier check, not a confidence interval.
  Positions rotate, but trials on this shared laptop are not independent
  samples of a fleet.
* **Blocking control:** before [the worker](worker.py) grouped all terminal
  reads behind one fence, the separate run gave 129.18 vs 141.13 batches/s
  at four guests and 32 posts. Median collection outside the CPU reference
  went from 77.70 to 58.15 ms there and 20.77 to 14.81 ms at 256 functions,
  four guests and seven posts. Both controls also changed speed between runs.
  This is not a randomized comparison of readback implementations. Do not
  pool them or use the exploratory, non-interleaved 119 vs 98 estimate.

## Accounting and cost

Each file is one full run of [the rotation](group.py). Each configuration
has one warmup per path, then six measured trials per path, or eight when
`direct` participates. Every path occupies every ordinal position twice in
the measured trials. No measured outlier was removed. Of 339 windows, 45 are
warmups. The other 294 contain **4,542 verified batches, 389,904 objects and
5,888,311,296 ELF bytes**: 1,506 batches each for stream, KVM and reset, plus
24 direct. Throughput is successful batches divided by **summed wall time**
for one configuration and path, never the mean of individual rates.

The warm timers include guest placement or restore, relay, transfers, GPU
work, waits, status checks and live CPU recomputation plus byte comparison.
KVM wall runs in the parent from launch through the reply line, including
the pipe. Native wall runs in the worker through the last comparison. Native
also pays for private read-write arenas, witnesses and device rollback gates.
The paths do not provide equivalent security. CPU time includes timed process
threads and reaped children, including the parent and guest processes for
KVM. It is neither power nor machine utilization. `OS_ms` is KVM relay wall
or the sum of native OS kernel durations. `read+ms` is `collect_ms` minus
`check_ms` per window, including status handling. Device times use differences
**within** commands only. Medians of phases need not sum to median wall.

Publication, offline compilation, process and queue setup, construction of
the public batches, extra known-answer digests and any external delivery are
outside the warm timings. The final offline build took **42.743 s** (first
run 42.699 s). Total device setup for each of the six final measurement
workers ranged from 1.029 to 1.281 s, including Warp setup. The 14 templates
cost 23.28 to 248.94 ms each to create. `template_ms` repeats the **same**
one-time value on each reset row. For four guests and one small post the
template took 248.94 ms and each reset charged a median 6.44 ms of device
copies. At the observed mean window times, recovering template creation alone
would take 23 such windows versus fresh KVM, assuming unchanged rates.

**No measured dollar win.** For sustained throughput `R` and all-in hourly
cost `C`, verified batches per dollar are `3600 * R / C`. At four guests and
the longest tested session of each shape, the live GPU path used **6.83% /
23.31% / 28.86% less CPU per batch**. To tie KVM on cost per batch, its
all-in price would need to be **91.25% / 84.71% / 78.75%** of KVM's, at these
rates and ignoring setup. Both prices must include the GPU compiler and host
verifier. This integrated laptop has no comparable hourly quote. The
[CPU-only hosted numbers](../SANDBOX.md#existing-cpu-sandbox-and-cost) check
fixed answers, not new inputs by dual compilation. They cannot establish this
cost comparison. No rented hardware was used here.

## Native execution and checks

1. [The target](target.py) uses a trusted local publication. The common
   backend checks 1,214 supervisor and 63 FIP procedures, 40,911 rows total,
   against the linked programs before specialization. The single-task relay
   profile keeps 169 whole supervisor procedures, four bounded clones and
   every FIP procedure. Other supervisor calls fault. No execution trace or
   opcode tape drives native execution. The machine layer implements the
   fixed entry, address translation and trap ABI. Form runs the supervisor,
   page-fault handler and scheduler on the GPU. Warp compiles FIP output in
   separate GPU kernels, **not** as a process inside the guest.
2. [Open, post, finish](serve.cl) are ordered OpenCL commands. This Arc driver
   exposed coarse-grain SVM, not the concurrent system atomics needed for a
   polling mailbox. Residency means preserving RAM, registers, stack pointer,
   cursor, credits and sticky failure across completed events, not a spinning
   kernel. Each slot has 128 MiB RAM. One boot and one scheduler entry span
   at most 32 posts and 2,067,312 bytes per slot. Each post accepts at most
   1,024 records of 1,036 bytes. The guest sees only the currently granted
   prefix at the read ABI. Each resume retains the 2,097,152 entry/loop tick
   limit and remaining bulk credit. Ticks are not x86 instructions or cycles.
3. [ResumeSweep](ResumeSweep.form) uses the real FIP sweep under exact
   save/load of the failure word. [ClearBlock](ClearBlock.form) unfolds eight
   word visits of the FIP clear loop. The target checks the sweep operands,
   backedges, callers and exact clear loop. [The fast path](window.cl) needs
   one aligned writable translation, no pending fault and full credit, or
   takes the original loop. The build checks the Form roots and requires
   semantic mutants to fail. These are conditional Form results, **not**
   proofs of the Python translation, driver, physical memory or isolation.
4. `stage_window` compares actual FIP stdout against both the module and a
   separate input upload. Compilation is provisional. Only after guest exit
   does [admission](../handoff.cl) compare the full stream and retirement
   check every tile. Stream failure erases that slot's object arenas. A late
   arithmetic failure erases its batch, not its siblings. Ordered readback
   waits for completion. `jr-gpu warp-reference` sees the original request,
   not GPU results. It must agree on all ELF bytes including padding and
   tables. The parent prints a row only after an additional fixture digest
   acknowledgment. No object export or tenant device access is enabled.

The physical checks covered 20,480 frame, 12,290 block and 5,130 word cases,
empty and irregular posts, exact archive capacity, 1,995 compiled functions,
random post-boot requests, stale and duplicate sequences, post 33, early EOF,
credit exhaustion, sticky failure, altered witnesses, late relay and object
changes, arithmetic rollback and four-slot isolation. Native vs interpreted
single-post controls agreed on output, trace, scheduler and trap counters,
including 14 page faults each and 6 / 18 / 54 turns. The shared pilot's
`warp-verify` also passed 87 valid, 62 invalid, mutation, rollback, capacity
and isolation checks. These observations do not establish a general-purpose
GPU tenant boundary.

## Reproduce

From this directory, **offline** with Python 3.10+ and no publisher or GPU:

```sh
python3 -B test_report.py -v
python3 -B report.py
python3 -B report.py arc-blocking-2026-12-31.jsonl
```

[The auditor](report.py) rejects missing, extra and reordered windows, wrong
mode fields, invalid phases and clocks, inconsistent template setup times, counter
drift and missing events. It checks receipt consistency, not authenticity or
ELF contents. Only the hardware run performs live recompilation.

**Hardware dependency:** the native backend was still work in progress in
the shared checkout. The six files in [backend.sha256](backend.sha256) are
owned separately and were not committed with this experiment. A checkout of
the stream commits alone is insufficient. Use the matching reviewed backend
and [lab prerequisites](../README.md#reproduce), plus `/dev/kvm`, `ocloc` for
30.0.4 and Intel Arc B390 `0xb080` revision `0x04` (OpenCL 26.40.40196).
The trusted publisher must belong to this checkout. Never replace the stamp
or import an external binary, template or caller-provided kernel.

| Input | Identifier |
|---|---|
| Blocking / fenced harness commits | `9b2b4d74b` / `42e7314b7` |
| Just Rust GPU lab | `33e879ca5` |
| Hosted-built `jr-gpu` SHA-256 | `480b15ba3492bd500c6ad283525261e52852831230f95ca9c91d81212342e3ce` |
| Form publisher stamp | `9260eed84d4725117d41b60ab782f6c77d925e741a64c1a1c061e5b10469f4e6` |
| Generated native source SHA-256 | `1f0db2ff108d6668756a9dddbcde437b50d78fe4f884f2da1aace913b1d6c59f` |
| Native executable SHA-256, both builds | `6bc06fe320b07fe84a8173a565b3d416a1fd559152859488f9958073b334554c` |

For a fresh run in Bash, retain the shared nonblocking render lock (busy
exit 75), the no-device offline build jail and each separate 45 s wall,
25 CPU s, 4 GiB render jail. Only the trusted parent launches KVM. Use
`check` for the physical correctness suite or `all` for both checks and
rotated measurements. Do not splice records from interrupted runs.

```bash
set -euo pipefail
sha256sum -c backend.sha256
export FORM_OS_IMAGES="$HOME/form-lang/.lake/serverless"
out=$(mktemp -d "${JCODE_SCRATCH_DIR:?}/warp-arc.XXXXXXXX")
run() { ~/.local/bin/uv run --offline --no-build --no-config --python 3.12 --script "$@"; }
python3 -B ../test_image.py -v
run ../test_compare.py -v
python3 -B test_target.py -v
run arc.py all 2>&1 | tee "$out/acceptance.log"
awk '/^\{/' "$out/acceptance.log" > "$out/samples.jsonl"
python3 -B report.py "$out/samples.jsonl"
run ../pilot.py warp-verify
```
