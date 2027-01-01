# Form Warp

For the separate **[multi-tenant Rust compiler on RTX PRO 6000](rtx/README.md)**, see the measured 16-turn GPU histories, Form admission and fault checks, and the comparison of fused versus tiled code generation. The byte-handler experiments below are a different workload.

Can a GPU service many independent, bounded Form actors more cheaply in time or space than a warm CPU runtime? This experiment measures the **same byte transitions** on both. It does not boot an OS on a GPU, accept guest code, or establish a hostile-tenant boundary.

## Rented hardware: keep state on the GPU

On the [96-core Just Rust machine](C8A.md) the best tested CPU team was 72 threads for mixed suspension, at **53.66M replies/s**. The recorded RTX PRO 6000 did 487.24M/s, 9.08× the throughput and 13.30× the work per dollar at the refreshed quote. This compares one queue in a shared guest against a resident GPU, not exclusive bare-metal throughput. Copying the entire state in and out favored the CPU instead.

On Modal, the **RTX PRO 6000 delivered 12.47× as many mixed suspend-to-reply completions per dollar** as the optimized 16-core CPU, with state already resident. Using bounded ticket scheduling for that same end-to-end test, the RTX still delivered 7.17× the CPU's completions per dollar. L4 was cheapest for all six 1% wake batches. The CPU was cheapest for every single-page restore and beat every GPU when the tested path moved all state onto and off the device for each batch.

These are small Form byte handlers, not AI-agent sessions. See the [rented results and limits](RENTED.md), [raw CPU and CUDA measurements](modal-2026-12-30.jsonl) and [pricing and launcher](HOSTED.md). Read the results without renting anything: `python3 economics.py modal-2026-12-30.jsonl` from this directory.

## Laptop resident results: CPU for small wakes, GPU for some large resumes

With 65,536 actors and 16 messages each, the tuned Arc B390 processed **137.0 million messages/s** against **247.3 million/s** for AVX2 on the Core Ultra X9 388H. These are verified, packed, 256-command messages with replies, not general-purpose sandboxes. The Arc won all six 1% wake comparisons against a fixed 16-thread CPU team but only the counter case once smaller teams were allowed. For a full mixed batch it delivered **19.16 vs 8.42 million completions/s** from checkpoint to materialized reply. Both engines used the same compact representation.

See [resident scheduling and results](RESIDENT.md) for held-out timings, selective wake, LZ4 and Zstandard controls and the [tuned](resident-tuned-arc.jsonl) and [original](resident-arc.jsonl) laptop reports for every sample. The earlier pilot below used different controls and a simpler storage format.

## First pilot: keep the work on device or use the CPU

On this laptop, the GPU beat the best measured one-dispatch CPU control in **both** runs for only one of twelve cases: 65,536 already grouped, resident actors. It lost **every** one-dispatch comparison when we uploaded and downloaded all state. No sorting or layout conversion is charged in either GPU path. Do not extrapolate to an AWS instance.

Two fresh builds of the same experiment (source at `1b77906a5`), 2026-12-30 UTC. Dell XPS 14 DA14260, Intel Core Ultra X9 388H (16 cores), Intel Arc B390 integrated GPU, OpenCL driver 26.40.40196, GCC 16.2.1, Form 0.8.0. [Raw measurements](arc-b390.jsonl) include every sample, including slow ones. Each cell is **run A / run B median wall time in milliseconds**, 11 trials in each run. CPU is the lowest median among single-thread, team and, where applicable, the interleaved counter control, not a per-trial minimum.

| Actors | Workload | CPU | GPU resident | GPU with copies |
|---:|:---|---:|---:|---:|
| 64 | Mixed | 0.046 / 0.082 | 0.199 / 0.328 | 0.366 / 1.227 |
| 4,096 | Mixed | 0.562 / 0.786 | 0.373 / 0.970 | 0.976 / 9.494 |
| 65,536 | Mixed | 3.441 / 3.813 | 1.351 / 10.974 | 13.509 / 24.195 |
| 65,536 | Same work, grouped | 3.797 / 3.472 | **1.050 / 1.815** | 7.496 / 16.519 |
| 65,536 | Counter | 4.705 / 4.201 | 8.723 / 5.178 | 12.322 / 19.226 |
| 65,536 | Source maps | 4.862 / 4.144 | 3.059 / 4.447 | 14.927 / 17.272 |

Grouping the same 5,591,435 commands nearly halved **device** time in both runs (0.760 to 0.385 ms and 0.795 to 0.404 ms). For the grouped batch the **wall** advantage over CPU was 3.62× and 1.91×, but individual GPU wall samples ranged from 0.746 to 17.973 ms. The one-minute system load ranged from 14 to 20 at the measurement boundaries. This is not a tail-latency guarantee. In the separate eight-slice test the grouped GPU batch took 3.187 / 2.371 ms versus 10.712 / 17.942 ms for eight CPU-team calls. That measures repeated scheduling as well as computation.

### Idle-state experiment, 65,536 actors

Wide state is 18 MiB and dense state with packed registers is 16.25 MiB. Both engines produced exactly the same occupied sizes in both runs. Pack and restore columns are GPU wall times in ms, not just device event times.

| Contents | Encoded size | vs dense packed | vs valid bytes + tag | Pack A / B | Restore A / B |
|:---|---:|---:|---:|---:|---:|
| Synthetic sparse | 4.751 MiB | 70.8% smaller | 70.8% smaller | 4.720 / 3.814 | 0.861 / 1.036 |
| Mixed, variable length | 9.217 MiB | 43.3% smaller | 11.7% larger | 4.249 / 15.122 | 0.781 / 1.046 |
| Dense Form source | 16.750 MiB | 3.1% larger | 3.1% larger | 11.076 / 12.348 | 1.827 / 2.622 |

The sparse saving comes from the format, not the GPU. The CPU packed dense source in 4.324 / 4.349 ms. For these inputs, store actual lengths before investing in compression. The next useful test is whether pre-placement survives actor churn without spending the savings on regrouping.

## Reproduce

From a trusted full Form checkout on x86-64 Linux, use the checked-in `form`, Bash, GNU binutils, coreutils, awk, GCC with OpenMP, `uv` and a real little-endian OpenCL GPU with an OpenCL C 1.2 compiler. No KVM, root access, cloud account or GPU simulator is used. The script selects the first available GPU, prints its name, and fails rather than falling back to CPU OpenCL. All actors and input data are public or synthetic. Use an executable scratch filesystem.

```sh
uv run --python 3.12 experiments/warp/run.py --check
uv run --python 3.12 experiments/warp/run.py --rounds 11 > warp-local.json
```

The second command includes all checks. With cached dependencies add `--offline` after `uv run`. Diagnostics go to stderr. JSON on stdout includes per-trial nanoseconds, medians in microseconds, device/driver, load averages and input identities. No installed kernel or production artifact is changed.

## What actually runs

1. [Grant.form](Grant.form) computes `a - (a - b)` with saturating subtraction. `grantCorrect` checks the full register update on the compiler's actual `@image`. [build.py](build.py) stages the transitive Form imports as siblings, requires `--kind form` to pass and checks that a changed second operand fails at `grantCorrect`. A tiny pilot emitter translates just the two checked subtraction records into the common CPU/GPU operation. No handwritten replacement grant or unchecked build is accepted.
2. The normal [FIP builder](../../scripts/kernel/fip/build.sh) checks and links a fresh, disposable native Form binary. The driver observes each possible state and byte from [counter](../../scripts/kernel/fip/AppReply.form) (set, command, query) and [four byte maps](../../scripts/kernel/fip/AppCase.form) (`upper`, `lower`, `rot13`, `mask`). This produces 14 × 256 pairs of next state and output. The independent [oracle](cases.py) checks every pair before using the table. This is a finite specialization of the byte behavior, **not** a GPU port of the FIP scheduler, I/O, inbox or ownership protocol.
3. One work item owns one 256-byte buffer plus four 64-bit words: state, cursor, remaining byte credits and valid length. State 0–9 is the counter digit, 10–13 select stateless maps. Each dispatch processes `min(length - cursor, credits, quantum)` sequential bytes. It replaces consumed bytes with replies, advances the cursor and debits one credit per byte. A stopped actor is inert. That charge is specific to Warp, not FIP's turn budget. Only independent actors run concurrently. Neither role nor input data supplies an address.
4. [pilot.h](pilot.h) is measurement code compiled by GCC (`-O3 -march=native -fopenmp`) and the OpenCL driver. The CPU uses adjacent bytes of one actor, the GPU uses adjacent actors at the same byte position. The two layouts represent the same private data. Compiler translation, native pilot, device code, runtime, isolation and timing are **not formally verified**. Kernel proofs do not transfer to these targets merely because the table came from Form.

## What a cold snapshot contains

At suspension no dispatch is in flight. Store one 32-bit word with widths **4/9/9/9** for the four fields, one 32-bit mask and one 32-bit offset per actor. Omit only all-zero 16-byte blocks. Retain the rest in order, including already emitted bytes. CPU workers compute masks, scan counts, then copy. GPU work items reserve disjoint runs of blocks with atomic addition. Reservation order is immaterial. The next command reads only after producer completion.

For `N` actors and `B` nonzero blocks, occupied bytes are **`4 + 12N + 16B`**, including the allocator counter and directory. Compare against `288N` wide bytes, `260N` bytes with just the register packing, and `4N + sum(lengths)` if one could store only valid bytes without an index. The last comparison exposes savings attributable solely to padding. Packing is not always beneficial. A production policy should retain the cheaper representation. This is zero-block elision, not a general-purpose compressor.

The driver checks the exact tags and masks and sorts nonempty spans to require complete disjoint coverage. It rejects an overlap with a compensating gap even when totals match. It checks every encoded block, copies just the occupied prefix into a new buffer, overwrites the original working state with `0xa5`, restores, and compares every register and byte. It resumes the remaining work and checks against an uninterrupted execution. Empty OpenCL payloads use a one-byte dummy. Tests cover all 65,536 masks, all 257 × 257 combinations of remaining length and credits, all 3,584 actor transitions, zero work, an odd batch, and rejected out-of-range states. This is an in-memory trusted format, not an external checkpoint reader.

## Measurement contract

- Two warmups, rotating order, a full output check outside every timer. CPU controls use one thread and up to 16 threads, with dynamic scheduling and passive OpenMP waiting. The full counter case also times a CPU specialization interleaving eight independent lookup chains per core. All controls include invocation costs. Measurements share the machine with other work.
- `gpu` is wall time from submission to completion with inputs already on device. `gpu_copies` adds blocking upload and download of all fields and pages in GPU-native column layout. Neither includes fixture construction, initial placement/sort, transposition, compilation, allocation or checking. `_kernel` is OpenCL device time alone, never used in place of wall time. At 65,536 actors the `_sliced` controls do the same work with eight ordered quanta of 32, with no host transfers and a single final GPU wait.
- `counter` has sequential state dependence and full buffers. `mixed` draws from five equally probable roles with independent uniform lengths and fuel in 0–256. `grouped` is the same requests pre-sorted by role then granted length. It measures the opportunity from placement, not a free online scheduler. `source` runs maps over repeated bytes from three real Form modules. `sparse` has full valid lengths but independently zeroes 75% of 16-byte blocks before a digit mask. These are not browser, Linux VM or Jcode session traces.
- After a 32-byte turn, pack and restore times include submission, synchronization and GPU counter reset on pack. They exclude validation, allocation, compact-prefix relocation and poisoning. Reported sizes are actual encoded bytes, **not** peak allocation or a measured reduction in process RSS. The pilot also needs live state and worst-case staging space. Host RAM and GPU memory are shared on the test laptop. No discrete VRAM, cloud pricing or utilization conclusion follows.
