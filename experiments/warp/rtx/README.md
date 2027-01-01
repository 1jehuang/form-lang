# Tenant-aware Warp on RTX PRO 6000

**Build the compiler and scheduler together, but don't force a function into a single workgroup.** A single host submission can run multiple ordered GPU kernels. In this pilot, one group per function was competitive for small tables with many tenants. With just eight large functions it cost a factor of **57.4** in resident throughput versus tiling. Keeping the intermediate representation on the device and spreading evaluation over more groups recovered most or all of that loss.

These are **bounded Rust `const fn(u32) -> u32` inputs, not Cargo builds**. Each successful input produces an x86-64 relocatable ELF object containing machine code and a lookup table. No generated code runs. All tenants, inputs and faults are synthetic. This is a single trusted service for fixed mailboxes, not a security boundary for running arbitrary tenant code.

[16-turn raw records](chain.jsonl) · [Scheduling matrix](matrix.jsonl) · [CUDA implementation](epoch.cu) · [Form gate](Gate.form) · [Form vote](Vote.form)

## How much host work remains?

On 2027-01-01 UTC a Modal NVIDIA RTX PRO 6000 Blackwell Server Edition (sm_120, 188 SMs, CUDA driver API 13050) ran the [same preposted history](sequence.py) on both paths. There were 1,024 tenants, 16 successive turns, one distinct function per mailbox and 1,024 table entries per function. The GPU, not the CPU, produced each next authority page. Each chain accepted **15,968** posts and refused **416**: 256 over quota, 64 wrong owners, 32 stale sequences, 32 wrong ports and 32 bad fuel values. A refusal returned zero length and a completely cleared payload. The same owners could succeed on the following turn when still funded.

| Submission per chain | Measured chains | Graph launches | Wall s | Successful objects/s | Launcher CPU s | Worker process CPU s |
|---|---:|---:|---:|---:|---:|---:|
| One joined graph | 4,096 | 4,096 | 14.0145 | 4,666,948 | 0.010 | 0.420 (3.00% of a core) |
| Sixteen ordered graphs | 4,096 | 65,536 | 14.1340 | 4,627,494 | 0.010 | 0.120 (0.85% of a core) |

Each arm issued **one blocking wait per chain**. There was no CPU parser, request-level scheduler, admission, balance update, intermediate readback or CPU validator in the loop. Each graph covered one or more fused turns. The comparison includes initialization of the output buffers and a GPU equality check of the entire 103,284,736-byte history after every chain. Inputs and outputs stayed on the device. Each repetition started from the same pristine 17,186,816-byte input, not fresh customer traffic. The 65,404,928 successful objects per arm are repeated work, not that many unique programs.

[The driver](chain.py) warmed each arm for eight chains, then timed 512 chains per interval in four ABBA blocks. No interval was removed. The joined arm used 0.85% less elapsed time and won all eight adjacent pairs on this worker. **No CPU savings were established.** Both CPU clocks advanced in 10 ms increments. The launch thread registered just one tick per arm, too coarse to compare. Process time includes other runtime threads, not all host or hypervisor work. Its spikes cannot be attributed to compiler stages. The 28.43 s worker run, 51 ms post-run digest packaging and 44.40 s client call are not additive. The client includes staging and scheduling, not local build or independent verification.

## Which compiler layout wins?

[The first study](blackwell.py) used the same sm_120 binary. Rates below are **successful objects / summed wall seconds** over twelve measured windows per cell. Each row gives resident / transfer throughput. A transfer window also uploads the full prebuilt inbox and downloads the full state, receipts, guards and objects to pinned host memory. Neither path includes network delivery. Unlike the chain study, the GPU comparison is outside each matrix window.

| Tenants × posts | Table entries | Reparse 1K | Reparse 8K | Share tape | Fused |
|---|---:|---:|---:|---:|---:|
| 8 × 1 | 262,144 | 22,834 / 15,526 | 9,961 / 8,301 | 22,246 / 15,507 | 398 / 394 |
| 64 × 2 | 65,536 | 151,134 / 84,112 | 144,186 / 84,987 | 176,250 / 91,349 | 24,582 / 21,767 |
| 256 × 4 | 4,096 | 2,830,261 / 1,307,914 | 1,945,487 / 1,035,776 | 2,261,010 / 1,189,150 | 2,008,396 / 1,132,631 |
| 1,024 × 8 | 1,024 | 18,111,052 / 5,071,965 | 17,221,948 / 4,691,424 | 13,089,684 / 4,307,450 | 17,866,548 / 5,130,081 |

- **Reparse** repeats lexing, parsing and lowering per tile, with a separate retirement node. Only tile zero emits the ELF prefix. **Share** parses once, stores a 256-word tape plus status, fans out across 1,024-entry tiles and retires. **Fused** parses once and retains all work in a single 64-lane block per post. The driver captures a fixed graph for each choice, with no runtime host decisions between nodes.
- At 64 tenants, sharing the tape beat 1K replay in 11/12 pairs for each transport (+16.6% resident, +8.6% transfer). At 256 tenants it lost all 12 resident pairs. The two dense reparse cases have the same tile count. Differences that small should not be generalized. The experiment varies both programs and dimensions across rows. These are not isolated tenant-count effects or a comparison to CPU `rustc`.
- Of 432 graph invocations, 384 were timed trials, 32 were excluded warmups and 16 were two-turn fault/replay controls. Methods occupied every position three times within each transport, alternating transport order. All 897,792 successful timed objects were counted. The 10 ms CPU clock quantum is too coarse for individual matrix windows. The chain study above addresses this separately.

## Contracts and limits

1. **Addressing and accounting.** The launcher supplies bounded geometry and separate trusted state. Hardware group indices alone choose the slot, tenant, post, output range and tile. Each owner reserves its entire window's credit and sequence range or none. A malformed post cannot refund, redirect, or reschedule work. No cross-block spin or simultaneous residency is required. This assumes trusted routing to the right mailbox, one authority per tenant and no concurrent host modification. Entry credits are not GPU-cycle quotas or a latency guarantee.
2. **Form integration.** The pinned Form compiler actually emits [Gate](Gate.form) and [Vote](Vote.form) using its typed GPU target. The gate exchanges adjacent lane words, compares offered and required fields and reduces failures across both warps. The vote propagates arithmetic, completion and guard errors before publication. [The local linker](link.py) accepts only the reviewed emitted bytes, rebinds lane I/O and maps the barriers and collectives to CUDA. Grant and Debit come from the checked register images. All four negative controls must fail at their named evidence. This checks Form admission and emission, **not** the semantic correctness of the CUDA translation, Warp parser, generated ELF, isolation, driver or hardware. NVRTC builds the fixed service locally, never the incoming Rust. The compiler and service share a cubin. This is not a full rewrite in Form.
3. **Verification.** One full GPU reference image per workload is retained. Each subsequent result is compared word for word against it on the device, including materialized host-transfer bytes after copying them back. A deliberately corrupted final word tests the comparison. Only after all measurements does the worker digest each reference image for transport. After the attached call returns, an independent hosted-built Rust oracle runs in a no-device, no-network local namespace on original source only. Its objects, combined with a serial model of guards, refusals, state and receipts, must match every whole-image digest. Neither expected results nor the oracle enter the GPU container. This is finite differential evidence, not a formal proof or a hostile multi-tenant sandbox.
4. **Accounting.** Three attached single-use apps stopped with zero tasks. The first completed computation but failed to return a large provider blob. Its counters are not results. Moving to compact post-run digests kept network blocking and restricted workspace access. Modal's per-app GPU, CPU and memory report on 2027-01-01 UTC listed $0.00196247 for that attempt, $0.00554917 for the matrix and $0.03140084 for the chain, **$0.03891248 total**. These are observed line items, not an invoice guarantee. No deploy, persistent volume, customer data or outstanding allocation.

## Reproduce

From this directory, with just Python, no cloud account or GPU:

```sh
python3 -B report.py matrix.jsonl
python3 -B report.py chain.jsonl
```

The measured revisions were `9ece4466f` (matrix) and `9c044ea44` (chain). Both use Form `0645cbca7`, JustRust `33e879ca5` at `~/justrust-clean-room` and the same cubin. The offline tests require those Git objects, the pinned `experiments/gpu/target/release/jr-gpu` reference from a hosted build, an absolute private `JCODE_SCRATCH_DIR`, Linux user namespaces, bubblewrap, prlimit, timeout and the cached Python dependencies. No local Rust builds.

```sh
uv run --offline --python 3.12 --script rent.py
uv run --offline --python 3.12 --with modal==1.6.2 --with numpy==2.5.5 \
  --with cuda-bindings==13.5.1 --with nvidia-cuda-nvrtc-cu12==12.9.86 \
  python -B -m unittest -v test_rtx
```

`rent.py --quote` uses a read-only Modal rate lookup. Paid execution requires explicit funding authorization, `--run` with the same private campaign directory for all attempts, and `--max-estimate-usd` (at most 0.30 per call). `--chain` selects the second study. Only one RTX PRO 6000 is permitted per call. There are no application retries, four reservation slots including failures, a 60 s startup and 180 s execution timeout. The guard is an estimate, not a provider spending limit. Reconcile the tagged billing rows and confirm shutdown after every call.
