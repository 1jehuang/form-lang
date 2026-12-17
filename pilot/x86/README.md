# x86-64 leaves, Rust comparisons and timing

Run from the checkout on Linux x86-64 with the project Lean/Lake toolchain, `justrust`,
Python 3, cc, binutils and `taskset`. Set `CPU` to an allowed logical processor for
local timing. Use a checkout authorized for hosted builds: `strict/run.sh` explicitly
requests a remote build.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 pilot/x86/check_bytes.py --self-test
pilot/x86/run.sh
pilot/x86/strict/run.sh
pilot/x86/race/run.sh  # requires AVX2
```

These are user-space SysV experiments. The checks compare complete linked symbols with
Lean declarations before timing. Trust the ELF reader, restricted instruction
interpretations, ABI, clear DF, valid stack and stable, nonfaulting, nonwrapping memory.
Neither native execution nor elapsed-time optimality follows. Rust and handwritten byte
search are test controls.

## Compare the contracts

* **Wrapping `u64` sum.** [Scalar and SSE2](../../FormLang/Experiments/SimdPairSum.lean)
  consume exactly `n` cursor words. Pair loads plus an odd tail need `n/2 + n%2` input
  loads, minimal only with at most two words per load. At 512 words: 512 vs 256 loads. A
  widened oracle checks every prefix through 1024 at both alignment phases.
* **Disjoint 4096-byte copy.** [FramePilot](../../FormLang/FramePilot.lean) recognizes
  the exact eight-byte `mov ecx,4096; rep movsb; ret` and specifies all memory. Expect
  rejection of a trailing instruction and of 4097 (also fails padded canaries).
  `FnEvidence` proves 4096 writes, but its prefix-copy lower bound is zero unless the
  last byte differs. The full-grade gate **must reject** it.
* **Two-register add.** [StrictX86Sum](../../FormLang/Experiments/StrictX86Sum.lean)
  needs one computation excluding RET. MOV then ADD is correct but not optimal. Both
  accepted Form and Rust linked as `48 8d 04 37 c3` (LEA then RET), median 0.735 ns/call
  over 20 alternating rounds of five million dependent calls.

On a Core Ultra X9 388H, CPU 0, 12 rotating hot rounds × 8192 calls, sum medians were
482.20 ns scalar, 263.22 SSE2, 123.09 optimized Rust for 512 words. A separate Rust/assembly
comparison measured copy at 28.12/28.45 ns and first-byte search at 3.69/3.77 ns for a
first-position hit versus 1013.11/1023.96 ns absent (returns length). Hosted copy may
use libc.

[Author trials](trials/) timed first write without proofs: Rust 12.18 s, assembly 12.97
s, both passing 75 cases. `first` selects that pair. Overlapping submissions are not
replicates or a productivity ranking.

## Instruction fusion

Triple a wrapping 64-bit value from the checkout root:

```sh
scripts/check-proof.py FormLang/Experiments/X86TripleFusion.lean
obj=$(mktemp)
as --64 experiments/x86-triple/triple.s -o "$obj"
objdump -d -Mintel "$obj"
rm -- "$obj"
```

[The model](../../FormLang/Experiments/X86TripleFusion.lean) proves equal
System V AMD64 RAX results for every RDI input, including overflow.
**Use the fused LEA only when arithmetic flags are dead**: ADD writes them,
LEA preserves them. In [triple.s](../../experiments/x86-triple/triple.s), including RET, the separate
sequence is `48 8d 04 3f 48 01 f8 c3` (3 instructions, 8 bytes), the fused
one `48 8d 04 7f c3` (2, 5). This checks neither binary decoding nor latency
or global optimality.

## AVX2 race

Only length 512 gets the specialized Form slice path, otherwise scalar. Eight
accumulators break the dependency chain. When not 32-byte aligned, four edge words leave
127 aligned vector loads. Lean proves
[fixed arithmetic and cursor cost](../../FormLang/Experiments/AvxRaceSemantics.lean) and
[peeled coverage](../../FormLang/Experiments/AlignedSumRace.lean). Tests include 8200
slice cases, 2048 one-hot checks and `objdump` AVX2 checks for tuned Rust.

[Recorded](race/results/) hot ns/call including overhead, same CPU, median of three
processes each interleaving eight variants for 24 measured rounds × 16,384 calls. Both
dispatchers specialize length 512. Offset is bytes from a 64-byte boundary.

| Offset | Default Rust | AVX2 Rust dynamic | AVX2 Rust dispatch | Form slice |
|---:|---:|---:|---:|---:|
| 0 | 32.847 | 15.147 | 12.635 | 13.316 |
| 8 | 32.839 | 19.759 | 19.776 | 13.476 |
| 16 | 32.868 | 19.986 | 19.778 | 13.533 |
| 24 | 32.816 | 19.653 | 19.671 | 13.531 |

Rust dispatch won aligned, Form won at the other offsets. Neither result authorizes release.

## Replay the timing experiments

The race profile predicts repeated calls on 512 hot words by
ELF digest, routine and alignment. It is a lookup table for one Core Ultra X9 388H
(6/204/2, microcode `0x11c`, Linux 7.2.11-arch1-1, CPU 0, powersave), not a simulator.
Picoseconds are rounded median units, not clock resolution.

```sh
cd pilot/x86/timing &&
python3 profile.py score results/test*.txt &&
python3 score_unseen.py results/unseen*.csv &&
python3 cores.py score &&
python3 -m unittest test_decision &&
python3 recommend.py --cpu 0 --words 512 --offset 8 --workload race-dispatch \
  --cache hot --microcode 0x11c --artifact ff842f2955a4ce5baeed6ec3c4a951d1f951a319478ddef561860b7d8eb47dcd
```

`profile.py fit` uses three runs of six leaves. Wrappers inherit predictions without
fitted overhead. Earlier wrapper data were visible but excluded. For fresh runs first
match the ELF against [profile.json](timing/profile.json), then save
`taskset -c 0 ../race/target/release/form-sum-race` output and score it.

* Three test processes, 96 repeated cases: constant/leaf/leaf+alignment mean absolute
  errors **4222/1038/25 ps**. Alignment got all 12 wrapper winners, wrapper MAE 43 ps.
  From repo root
  `lake build FormLang.Experiments.TimingError && python3 pilot/x86/timing/certify.py`
  checks lower total error and the observed 346 ps ceiling in Lean, not measurement
  fidelity.
* With a prospective ±500 ps radius, pick only strictly disjoint intervals. Reversing
  add order in two unseen schedules gave 9/9 correct calls and 3 abstentions, worst
  error 253.5 ps. Across 16 cores, leaf-to-wrapper transfer got 36/36 calls with 28
  abstentions but missed the tolerance on seven cores (worst 1537 ps). `recommend.py`
  excludes those cores and untested conditions. It cannot attest the host or bound
  future errors. Identical inputs with differing times force at least half their spread
  as worst error for any point prediction.

## Cycles, throughput and dependent loads

Still in `pilot/x86/timing`, use Linux headers, cc, binutils and `taskset` for fresh
probes:

```sh
python3 machine/collect.py
(cd throughput && python3 query.py --cpu 0 --chains 7 --workload hot-register-vpaddq-ymm-120 &&
 python3 interpolation.py score && python3 -m unittest test_model)
(cd memory && ./run.sh rerun && python3 summarize.py rerun/raw.csv > rerun/summary.csv)
```

* [Inventory](timing/machine/observed.json) counted user cycles on CPUs 0..3 (`cpu_core`) and
  4..15 (`cpu_atom`) with equal running/enabled times. Use the applicable PMU, not TSC
  or converted ns. [Cycle batches](timing/results/) on CPUs 0,4,12 include calls and loops. For
  scalar vs SSE2 on this hybrid host, from root
  `lake build FormLang.Experiments.ScalarSimdRelease` then
  `python3 pilot/x86/timing/scalar-sse2/check.py /new/path.csv`. CPU 0, four offsets, 15
  paired rounds × 16,384 calls. Excluding scalar conditionally still needs global
  correctness and justified common-case bounds. Samples cannot certify SSE2.
* [Register throughput](timing/throughput/) measures 120 AVX2 adds per iteration, no loads,
  nine warmed samples per case. Fit chains 1 and 15 only: `max(serial/chains,saturated)`
  failed the predeclared 5% worst-error limit on eight held-out counts for CPUs 0/4/12
  (24.08/30.98/30.41%). Mean model errors were 10.40/8.04/8.03%, versus LLVM
  18.75/36.24/36.29% without loop bookkeeping. Separate frozen interpolation at
  7,9,11,13,14 missed by at most 0.827/0.006/0.116% near saturation, not necessarily
  near transitions.
* [Pointer chase](timing/memory/observed/) needs CPU 12, 64-byte lines, 4 KiB pages and a new
  output directory. Seven rotated sweeps of warmed shuffled cycles measured 1.641/6.845
  ns per dependent load at 32/64 KiB and 10.610/52.683/160.756 at 2/4/128 MiB. Reported
  L1D is 32 KiB, shared L2 4 MiB. Timings include translation, contention and
  descheduling, not isolated DRAM cost or streaming bandwidth.
