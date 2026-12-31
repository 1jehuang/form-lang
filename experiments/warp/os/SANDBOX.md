# Where should the sandbox run?

**Native follow-up:** [live Arc residency vs grouped KVM](stream/README.md) replaces GPU interpretation and amortizes boot on both sides. Preloaded KVM still had higher verified throughput in all 14 configurations. The live GPU path used less process CPU, and a separate preboot-template control won some small cases. The GPU OS numbers below are for the **interpreter**, not this native path.

**Keep tenant execution on the CPU.** With the same inputs, real Form supervisor and FIP, and two fresh independent compilers, KVM took 31–63 ms on the laptop. Restoring a prebooted Form VM on the Arc took 461–1,153 ms, **14.7–18.3× longer** at matched sizes. The GPU compiler itself took only 0.44–1.91 ms in those restores. The dominant cost was interpreting the OS on the GPU.

The useful research direction is a trusted, bounded accelerator behind a CPU sandbox. Keep the CPU verifier and do not give a tenant the render device. There is no measured cost or isolation case for replacing the current service, or even for adding a GPU to ordinary hosted builds on these results alone.

## Matched experiment, 2026-12-31 UTC

Core Ultra X9 388H and integrated Arc B390, OpenCL 26.40.40196. Shared machine. [Samples in execution order within each series](sandbox-2026-12-31.jsonl). The columns are functions × table entries per function. Times below are median milliseconds per batch, not per function. Every row here runs both the original CPU `warp-reference` and the cooperative GPU compiler and compares every object byte, including ELF headers, instructions, padding and tables. No generated code is executed. The three requests contain 1,036 / 265,216 / 1,060,864 bytes and produce 1,050,624 / 1,572,864 / 6,291,456 bytes. These are bounded Rust `const fn` fixtures, not Cargo builds.

| Placement, live verification | 1 × 262,144 | 256 × 1,024 | 1,024 × 1,024 |
|---|---:|---:|---:|
| No Form guest, overlapping compilers (`direct`) | 4.75 | 8.54 | 22.19 |
| Fresh KVM Form relay, then GPU and CPU (`relay`) | 31.32 | 36.83 | 63.11 |
| Fresh KVM Form relay and CPU compiler **inside** VM, then GPU (`inside`) | 54.20 | 59.61 | 139.01 |
| Fresh GPU Form relay, then GPU and CPU (`gpu-boot`) | 1,064.54 | 1,356.98 | 1,793.22 |
| Restored GPU Form relay, then GPU and CPU (`gpu-restore`) | 461.40 | 634.18 | 1,152.98 |
| Cold GPU CLI, including both OpenCL builds and delivery (`gpu-cli`) | 5,596 | 5,656 | 6,189 |

`relay` versus `gpu-restore` isolates the main design choice. Both use the same published programs and 128 MiB guests, then run Warp **outside** the guest in a bounded render jail. KVM boots anew and its actual relay bytes cross the parent and a pipe, with length and content checked. The GPU VM keeps its output on device until retirement. The GPU path also checks device guards and atomically erases a failed batch. `inside` puts the CPU compiler in KVM with the FIP and brings the reference stream back to the GPU worker. `direct` omits guest scheduling altogether. These controls match functionality and verification, **not security equivalence**. A relay is not compiler isolation. The GPU pilot has neither a full instruction set nor a production tenant boundary.

Warm trials exclude publication, worker startup, program build and input construction. They include placement, transfers, OS work, status checks and fresh output comparison. The pairs worker rotates the three single-request modes over nine trials per shape. GPU OS modes use three trials. Each series discards one warmup. `cold.py` takes three separate process starts with no discard, including image admission and delivery through the pipe, with cached Python packages and transition records. This is not a physically cold OS page cache. The additional fixture digest is outside warm live timers and inside cold CLI and CPU-only timers. First cold results also passed an independent integer calculation of every table entry, outside timing.

## What changed on the GPU

* `warp-restore` boots a module with zeroed input of the right length. The device stops at the linked `fpSchedule` site after 288,867 instructions and one page fault, with **zero** syscalls, schedules, turns, dispatches and stdout bytes. Preparation cost 717 / 752 / 696 ms once in this run. Each trial copies the pristine RAM, registers, entropy input and log on device, injects a new request, then runs every scheduler turn, trap and compiler stage. A clean template is not a live multi-tenant service: the boot entropy is repeated, the input shape is fixed, and only related public tests share it. No external snapshot is loaded. The normal export path still boots fresh.
* Copying state took 1.52 / 1.67 / 1.55 ms. But 237,162 / 348,465 / 556,830 guest instructions remained. OS events consumed 96.0–97.1% of restored checked wall medians. A faster copy or a larger persistent allocation cannot address that cost. The next substantial change would have to replace serial interpretation of common guest operations, not skip the real scheduler.
* One such change helped: `platform.cl` handles an in-frame, in-bounds `REP OUTSB` payload a word at a time when aligned. [Handoff.form](../Handoff.form) supplies the checked frame-length differences. Errors and cross-frame spans retain the byte interpreter. Before this change the three restore medians were 457 / 1,187 / 2,076 ms. A separate run of the updated path gave 425 / 631 / 1,189 ms. These runs are not interleaved, so small differences may reflect load. The largest case improved substantially but is still over a second.
* Restore checks include a changed first function, wrong input length, a last-entry underflow with whole-arena erasure and then the original valid batch. Fresh and restored instruction, trap, fault, syscall and scheduler counters and trace must agree. All 20,480 output-path comparisons against the byte interpreter passed, along with the [existing guest, mutation and compiler checks](README.md). Evidence for OpenCL, translation and isolation is experimental, not a proof of equivalence. NVIDIA compilation remains offline only.

## Four at a time

Both controls run four VMs simultaneously, then use one ordered GPU compiler queue and four separate four-worker CPU comparisons in sequence. Each throughput figure is **12 successful batches / total measured seconds** over three four-request windows, not four divided by a median latency. On the Arc the four guests use separate RAM, register, output and compiler regions. A separate mixed trial required three distinct correct streams despite a final-tile fault and zero surviving object bytes in the second VM. The measured trial inputs are identical across peers.

| Four-way live comparison | 1 × 262,144 | 256 × 1,024 | 1,024 × 1,024 |
|---|---:|---:|---:|
| KVM relay (`relay4`), batches/s | 52.86 | 40.65 | 20.34 |
| GPU restore (`gpu-four`), batches/s | 6.85 | 4.54 | 2.75 |
| KVM advantage | 7.72× | 8.95× | 7.40× |
| KVM throughput vs one KVM relay | 1.76× | 1.53× | 1.31× |
| GPU throughput vs one restored guest | 3.20× | 2.94× | 3.14× |
| KVM median process CPU ms / four | 67.31 | 121.76 | 347.23 |
| GPU median process CPU ms / four | 57.89 | 95.87 | 277.44 |

There is a real tradeoff: about **14–21% less process CPU per group** on the GPU path, but much lower throughput. Single-batch process CPU took 16.9 / 28.2 / 76.1 ms for KVM relay versus 20.7 / 33.1 / 77.7 ms restored. This is timed process CPU plus reaped children, including the independent compiler, not system load or energy. Active OpenCL buffers were 137–143 MiB fresh, 265–271 MiB with a pristine template and 652–676 MiB for four restores including the template. These are allocations, not driver RSS. CPU controls record Linux child RSS high-water marks, neither a sum over processes nor comparable to device allocations.

## Existing CPU sandbox and cost

**Different verification contract.** These CPU-only experiments compare the complete delivered object stream with a fixed SHA-256 known answer. They cannot independently verify arbitrary new source this way. Input hashes are also pinned. Nine measured trials after one warmup. Each CPU job uses four compiler threads at most. Refusal of the late-underflow case must produce no bytes.

| CPU-only median ms per batch | 1 × 262,144 | 256 × 1,024 | 1,024 × 1,024 |
|---|---:|---:|---:|
| Already-running Just Rust EPYC account VM, new inner jail (`epyc`) | 6.31 | 13.70 | 40.46 |
| Laptop, fresh no-device jail (`jail`) | 13.78 | 16.42 | 36.49 |
| Laptop, admitted release, fresh Form KVM, FIP and compiler inside (`kvm`) | 44.90 | 52.82 | 117.79 |
| Same public input four times in one Form KVM guest (`reuse`, group time / 4) | 20.48 | 29.78 | 88.95 |
| Full `form-os` adapter and fresh VM per request (`adapter`) | 256.67 | 269.13 | 325.91 |

The actual warm account VM exposed 96 EPYC 9R45 CPUs under KVM. A low-priority process in that VM timed the compiler, fresh private namespaces, input/output pipes and digest. No network round trip, account VM boot, queue wait, source sync or artifact download is included. The guest disallowed mounting a private `/proc`. Rather than expose its process tree or change `jr-gpu`, a hosted-built fixture driver called the same `batch` implementation with only four exact allowlisted inputs and **no** `/proc` at all. `fixed-local` in the samples is that same binary on the shared laptop, not the general `jail` executable. This is an application benchmark in an existing account, not a fleet saturation test.

Four simultaneous jails in the EPYC guest delivered 427.65 / 241.92 / 76.00 known-answer batches/s. Charging this one group the [entire host at $5.17296/h](../C8A.md) gives approximately **297,612 / 168,361 / 52,892 batches per dollar** at sustained measured rates. Do not multiply by 96.

At the previously quoted $0.8048/h for an L4 system, matching those batches per dollar requires `0.8048 / 5.17296` = **15.56%** of measured CPU throughput, or **66.53 / 37.64 / 11.82 batches/s**. That assumes the same verification requirement and that the hourly prices cover all required host capacity. Extra verifier or host costs raise the threshold. A comparison under live dual compilation would need new hosted measurements under that contract. These are targets, not L4 performance or current quotes. No rented GPU was measured. The integrated laptop has no comparable hourly price.

## Repeat

Use the [lab prerequisites](README.md#reproduce) plus `/dev/kvm`. The measurement uses Warp `33e879ca5`, the Form publication from `167195eb8` (stamp `1b89915b8fb6c0c258856d352365c9193cb16279cbaac882afb909b796fdec44`) and the `experiments/warp/os` harness through `ec5acdfdd`. Kernel sources advanced between runs. To keep the source inventory and publisher matched, create a private archive with only the new experiment overlaid. Keep the original compiler and render lock:

```bash
lab=$(mktemp -d "${JCODE_SCRATCH_DIR:?}/warp.XXXXXXXX")
(
  set -euo pipefail
  umask 077
  mkdir -p "$lab/form-lang" "$lab/justrust-clean-room/experiments"
  ln -s "$HOME/justrust-clean-room/experiments/gpu" "$lab/justrust-clean-room/experiments/gpu"
  cd "$HOME/form-lang"
  git archive 167195eb8 | tar -x -C "$lab/form-lang"
  git archive ec5acdfdd experiments/warp/os | tar -x -C "$lab/form-lang"
)
```

Install the matching **trusted local** `.lake/serverless` publication under `$lab/form-lang`, including its `form-os` and `pack` tools, or publish there normally. Do not edit the stamp or copy it into a newer source tree. `warp-pairs` requires the checkout's own publisher. Keep the private home scoped to the experiment, not to hosted builds:

```bash
(
  set -euo pipefail
  uv="$HOME/.local/bin/uv"
  export UV_CACHE_DIR="$("$uv" cache dir)" UV_PYTHON_INSTALL_DIR="$("$uv" python dir)"
  export HOME="$lab" JCODE_SCRATCH_DIR="$lab" TMPDIR="$lab"
  export FORM_OS_IMAGES="$lab/form-lang/.lake/serverless"
  cd "$lab/form-lang/experiments/warp/os"
  run() { "$uv" run --offline --no-build --no-config --python 3.12 --script "$@"; }
  python3 -B test_image.py -v
  run test_compare.py -v
  for mode in jail kvm reuse adapter; do python3 -B compare.py "$mode" --rounds 9; done
  for mode in warp-verify warp-pairs warp-bench warp-restore warp-cohort; do
    run pilot.py "$mode"
  done
  run cold.py
)
```

For the fixed CPU-only control, `python3 -B stage_cpu.py NEW_DIRECTORY` creates a standalone test package. In that new directory use `~/.local/bin/justrust build --remote --release` only. On an authorized CPU test machine run `python3 -B compare.py fixed --gpu NEW_DIRECTORY --rounds 9` with only the public example and the resulting `target/release/warp-fixture` in that layout. No GPU is required for this control.

The 63 sample groups contain 423 measured windows, excluding `warmup_wall_ms`. `wall_ms` and `cpu_ms` cover the entire group. Compute batches/s as `1000 * parallel * repeat * len(wall_ms) / sum(wall_ms)`. `kernel_ms` is only GPU compiler work. `os_ms` sums validated per-command VM events. Extra `*-byte-io` and `*-replica` rows are earlier control runs, not mixed into the final medians.
