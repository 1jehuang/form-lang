# Form Warp

Can a GPU service many independent, bounded Form actors more cheaply in time or space than a warm CPU runtime? This experiment measures the **same byte transitions** on both. It does not boot an OS on a GPU, accept guest code, or establish a hostile-tenant boundary.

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
