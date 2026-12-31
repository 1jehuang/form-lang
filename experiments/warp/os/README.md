# Form OS on the GPU

This pilot runs the stock Form supervisor and its FIP `/init` on a restricted GPU virtual machine. It is separate from the parent directory's byte-handler measurements. One OpenCL work item owns one virtual CPU, 128 MiB of RAM, registers, page translations, an entropy input and guarded output. VMs can share the immutable instruction and address tables. A compilation uses one VM, **not** one per function.

**Keep the CPU sandbox.** The [native Arc follow-up](stream/README.md) runs the Form supervisor and FIP scheduler across post-boot arrivals without interpreting instructions. At four guests and 32 small posts it reached **136.56 verified batches/s vs 149.66 for preloaded KVM**, using 6.83% less process CPU per batch. Both paths use GPU Warp and independent CPU verification. The prebooted reset control is distinct from live residency.

The `pilot.py` interpreter described below remains the differential baseline. After a clean boot checkpoint and bulk stdout copies, it took **461–1,153 ms** per checked batch versus **31–63 ms** for KVM. See the [original matched experiment, hosted CPU control and cost thresholds](SANDBOX.md).

## Interpreter boundary and execution

1. Use a trusted local publisher and stock checkout. `image.py` checks the current build inventory, stock FIP profile and the publisher's nine-file stamp. It copies the checked bytes, validates both ELFs' load segments, work reports, instruction bytes and direct transfers, and lowers **all** linked supervisor and FIP sites. `entry.py` accepts only pinned machine entry windows. The tape is a static instruction table with branch destinations, not a recorded execution. The local publisher record is a trust anchor, not a signature for downloaded files.
2. `pilot.py` uses the Just Rust lab's pinned Form bootstrap and isolated transition checker. [Handoff.form](../Handoff.form) binds the two saturating length differences to the emitted rows. Both must be zero. The compiler uses [Grant](../Grant.form) and [Debit](../Debit.form) for evaluation. `warp-verify` forces new checks, including rejected operand mutants. These proofs are about the Form images. They **do not prove** the Python decoder, OpenCL translation, hardware or emulation equivalent to a native boot.
3. `device.py` initializes a Multiboot module with one `/init`, arguments and bounded stdin. `memory.cl`, `platform.cl` and `run.cl` start at the kernel entry. The supervisor initializes guest memory and loads the FIP. User text must be executable, read-only and equal to the checked ELF through the guest page tables after translation flushes. The real trap handler and FIP procedures schedule the guest. Ordinary user data faults enter the guest's vector 14. The virtual platform implements a fixed integer profile, flat segments, fixed supervisor maps, a virtual instruction clock, one CMOS sample, finite entropy and framed debug/exit ports. There is no general x86, asynchronous hardware timer, DMA, network, disk, arbitrary guest executable or Linux session support. Unsupported operations, exhausted budgets and malformed frames do not publish objects.
4. For compilation the FIP runs `relay`. The host submits fixed 32,768-step slices, `admit`, the cooperative Warp compiler and `retire` to one in-order queue **before** releasing its first boot command. Stopped VMs are inert. There is no application-side readback or decision between boot and retirement. The guest's stdout buffer is the compiler's input. `handoff.cl` checks exit, scheduler activity, length and every byte against the module, poisoning every record length on failure. The compiler is a GPU kernel, **not** a process inside FIP. It lexes, parses, lowers, allocates registers, emits x86-64 ELF and evaluates tables without executing submitted code. One bad tile erases the whole object arena.
5. Only after the terminal event does the host check status, guards and all tile counters. `jr-gpu warp-reference` independently compiles the original request on the CPU. Every output byte must match before stdout is written. The CPU still prepares images, drives OpenCL, waits, transfers data and verifies output. VM state stays in device buffers across slices, not across unrelated batch boots. The integrated Arc shares physical memory with the host.

Use public test fixtures only. The lab shares the existing render lock, requires a real little-endian Intel GPU with `cl_khr_throttle_hints`, and has no CPU fallback. The device process is an unprivileged bubblewrap job with an isolated network, no host home or display node, one render node, read-only inputs and private temporary files. Each device jail is limited to 45 seconds wall, 25 CPU seconds and 4 GiB address space. Only `warp-pairs` connects separate KVM processes to a GPU measurement worker over pipes. Only `warp-restore` and `warp-cohort` reuse a pre-input template within a single public experiment. None of these controls export objects. This is not tenant isolation, a production service or a reason to expose a GPU to customers.

## Physical checks, 2026-12-30 UTC

Intel Arc B390, OpenCL 26.40.40196, Core Ultra X9 388H. The normal Form publisher checked 37,630 linked machine propositions. The tested image stamp was `1b89915b8fb6c0c258856d352365c9193cb16279cbaac882afb909b796fdec44`, with 122,054 supervisor and 3,424 FIP sites. Site counts describe the static programs, not dynamic coverage.

- The `upper | mask` boot printed `HELLO ##` plus a newline and exited 0. It ran 572,375 steps in 18 active slices, with 22 traps, 18 page faults, four syscalls and eight FIP dispatches. CPU and GPU checks used the same expected outputs for this pipeline, a counter service, a weighted first-line pipeline, empty input and a 65,537-byte binary relay.
- Four VMs in one dispatch group produced two independent valid replies, a rejected roster and a rejected damaged RX segment. The staged RAM mutation stopped before any user syscall. Separate tests checked stale inputs, changed mappings, altered instructions, short/changed/overlong relay, slice exhaustion, depleted fuel and a last-tile overflow.
- All 87 valid Warp fixtures matched independent tables and the CPU compiler. All 62 invalid fixtures were rejected. Header, code and last-byte mutations and a missing CPU result blocked acceptance. The 262,144-entry palette matched all 1,050,624 ELF bytes. Both 1,023 × 1,025 and 1,024 × 1,024 succeeded. At the former extreme one VM plus active device buffers totaled 149,965,936 bytes, excluding driver and compiler internals.
- At width 65, the CLI emitted 2,308 bytes for a square function and 4,616 bytes for a two-function batch. Both ELF headers and every table entry matched. Replacing the second expression with `63-i` caused a last-entry underflow, a nonzero exit and **zero** exported bytes.

### End-to-end measurements

Warm medians in **milliseconds** on the shared laptop at `276898008`. The single-function case is the unchanged palette. Larger batches vary both names and arithmetic.

| Functions × entries each | OS slices | GPU compiler | Admit + retire | Upload | Download | CPU check | Checked wall | Process CPU during chain |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 × 262,144 | 1,295.332 | 0.549 | 0.013 | 0.010 | 0.033 | 5.546 | 1,309.822 | 14.487 |
| 256 × 1,024 | 1,686.407 | 0.502 | 1.293 | 0.021 | 0.043 | 7.261 | 1,703.769 | 17.439 |
| 1,024 × 1,024 | 2,932.677 | 2.034 | 18.164 | 0.037 | 0.532 | 23.241 | 2,984.198 | 35.914 |

Checked wall trials in order, ms: `1274.232 / 1309.822 / 1333.861`, `1968.196 / 1703.769 / 1669.796`, `2984.198 / 3436.263 / 2868.761`. Across these workloads, OS event medians were 98.3–99.0% of checked wall medians. The bottleneck is serial guest interpretation, not buffer capacity or compiler arithmetic. These measurements do not establish a cost advantage on rented hardware.

The default in-order queue spent 980 ms of process CPU on one warm 572,375-step boot despite a single wait. With `CL_QUEUE_THROTTLE_LOW_KHR`, two warm direct waits used 16.6 and 15.8 ms of process CPU. The hint did not make the guest run in milliseconds. Process CPU here is the pilot process including driver threads from release to terminal completion, **not** host setup, the later reference process, or whole-system utilization.

`warp-bench` starts a new guest for every trial. It prints the warmup, all three measured trials and per-column medians. OS time sums all boot kernel events, including inert slices. Handoff sums admission and retirement. Upload/download measure host copy events on unified memory, not discrete PCIe transfers. Checked wall includes placement, RAM initialization, submission, driver waits, readback, accounting, the separate four-worker CPU compiler and byte comparison. It excludes the publisher, process startup, OpenCL program build and construction of the batch. Medians need not add.

An early 4.48-second run reported a physically impossible 228-second span **between** OpenCL events. `timing.py` preserves the raw cross-command span and flags incompatible order or duration. The primary device metric always sums **within** events. It refuses negative durations or sums exceeding their enclosing host times, without assuming a wrap period. `chain_wall_us` measures release through the terminal wait on a monotonic host clock.

## Reproduce

Use `~/form-lang` and `~/justrust-clean-room` on Linux with `uv`, cached Python 3.12 script dependencies, bubblewrap, Intel OpenCL and the hosted-built `experiments/gpu/target/release/jr-gpu` from Just Rust `33e879ca5`. If that binary is absent, run `~/.local/bin/justrust build --remote --locked --release` in `~/justrust-clean-room/experiments/gpu`. No local Rust build is needed.

Use the normal `bash scripts/kernel/build.sh form-kernel` publisher in a **private copy** of the reviewed Form inputs if the installed image is stale. Point `FORM_OS_IMAGES` at that copy's `.lake/serverless` directory. Never edit a stamp to force admission. The CPU suite also invokes the trusted publisher's `pack` utility and `form-os` VM adapter. Do not point it at third-party artifacts.

```sh
cd ~/form-lang/experiments/warp/os
export FORM_OS_IMAGES=${FORM_OS_IMAGES:-$HOME/form-lang/.lake/serverless}
python3 -B test_image.py -v
pilot() {
  ~/.local/bin/uv run --offline --no-build --no-config --python 3.12 \
    --script pilot.py "$@" --images "$FORM_OS_IMAGES"
}
pilot smoke
pilot warp-verify
pilot warp-bench
printf '%s' 'const fn square(i: u32) -> u32 { i * i }' | pilot warp-batch 65 > square.o
```

`warp-batch WIDTH` accepts 1 to 1,024 NUL-separated functions of 1 to 1,024 bytes from Warp's bounded `u32` subset. Width is 1 to 262,144 with at most 1,048,576 total entries. The successful output is concatenated fixed-stride ELF objects, each `2048 + 4 * WIDTH` bytes. The largest guarded request is 1,060,928 bytes at 1,024 jobs. The largest request plus reply including the 64-byte guard is 7,382,032 bytes at 1,023 × 1,025 (2,046 groups). These are buffer sizes, not peak memory measurements.

For **offline only** NVIDIA compilation of the same generated profile, checked transitions and Warp sources, use cached NVRTC wheels. All four entries (`boot`, `admit`, `compile_batch`, `retire`) compiled on SM75, SM86, SM89 and SM120. The compiler used 4,620 bytes of shared memory per workgroup and boot had 944 bytes of cumulative stack on each target. This does not execute on an NVIDIA GPU or measure its performance:

```sh
~/.local/bin/uv run --offline --no-config --no-build --python 3.12 \
  --with numpy==2.5.5 --with cuda-bindings==13.5.1 --with nvidia-cuda-nvrtc-cu12==12.9.86 \
  python -B pilot.py cubin --images "$FORM_OS_IMAGES"
```
