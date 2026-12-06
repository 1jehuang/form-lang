# x86-64 assembly authoring pilot

This is a user-space Linux SysV experiment, not a kernel deployment or the portable `asm!` macro. The default sum and copy now execute bytes emitted from proof-carrying FormLang declarations. Only byte search remains handwritten GAS (`native/src/leaf.S`). All are measured beside optimized Rust in the same release executable. Run `pilot/x86/run.sh` from the repo (Linux x86-64, `justrust`, `lake` on PATH, Python 3, taskset). Hosted builds can return executables for local timing. `CPU=...` selects a logical processor. `python3 pilot/x86/check_bytes.py --self-test` additionally tests trailing-symbol rejection.

## What passed, and what is not proved

* Wrapping u64 sum, first-byte search (length when absent), and disjoint 4096-byte copy: reference and boundary comparisons for both implementations. Copy varies both offsets and checks padded neighboring bytes. A deliberate 4097-byte build must fail the canary without accessing unmapped memory.
* The initial pilot certified only the copy. Its low-level check remains available: extract the **entire linked function** `form_copy` and check it in Lean against `FormLang/FramePilot.lean`. The theorem describes every destination byte and every address outside the destination. The 4097-byte linked function also fails this certificate. The grammar recognizes the exact eight-byte `mov ecx,4096; rep movsb; ret` routine, not arbitrary equivalent implementations.
* Assumptions: valid disjoint non-wrapping spans, clear DF, ordinary stable memory, no interference or faults, valid return stack. The proof models the data-memory projection, not a full ISA, fault handler or ABI verifier. No proof of minimal latency or instruction count. Search and the Rust comparator are tested, not formally certified. The new sum/copy contract gate is described below.

## Native timing

12 measured rounds, 8192 calls per implementation per round after warm-up, alternating order. Same inputs and ABI; hot data. Host Intel Core Ultra X9 388H. On one pinned release run (CPU 0), Rust sum of 512 words took 112.41 ns/call vs 440.47 for assembly. Disassembly of `rust_sum` shows SIMD `paddq`; `form_sum` is scalar. The 4096-byte copy took 28.12 vs 28.45 ns/call. First/middle/last/absent byte search was 3.69/510.64/1024.76/1013.11 ns for Rust vs 3.77/510.86/1032.52/1023.96 for assembly. These are observed medians, not guarantees. No cold-cache workload, feature sweep, kernel transition, or confidence intervals. A Rust copy may use hosted libc: this is not a freestanding-kernel comparison.

## Agent authoring pilot

The timed task was narrower than the native benchmark: author a fixed-size copy against a shared ABI and memory contract, without a proof. The first pair of fresh same-model sessions produced frozen submissions in **12.18 s (Rust)** and **12.97 s (assembly)** from task delivery to first write. Each passed the same independent 75-case oracle without repair. The time includes tool overhead, excludes coordinator testing and proof time, and is not a productivity ranking. Two overlapping dispatches also produced candidates, retained and tested separately; don't count them as independent timing replicates. `trials/` builds all four variants. The original pair is selected by the `first` feature.

Next experiment: randomized, separate sessions and output locations; repeat across tasks and agents; timestamp task delivery, first passing test and first accepted proof separately. Compare implementations at the **same proof obligation** before claiming a language advantage.

## FormLang contract-enforced run

`run.sh` rebuilds the Lean declarations, verifies that their emitted assembly bytes match the build input, checks each complete linked sum/copy symbol and audits the applicable declarations for nonstandard axioms **before timing**. The byte-search routine is still a raw control. The opcode interpretation, ELF reader, ABI and valid nonfaulting memory are trust boundaries; these are fragment models, not a general x86 verifier.

* `FormLang/Experiments/X86SliceSumFn.lean`: the sum is authored in `x86sum!`, decoded by a restricted recognizer, and packaged as a `Fn iface .full`. The function returns the wrapping sum and consumes the entire input. Cost and lower bound are both `n` input words read in the modeled cursor interface. This is **not an optimality claim about elapsed time, or about unrestricted x86 or SIMD**. For 512 words one pinned run measured 134.15 ns for checked scalar assembly and 36.75 ns for vectorized Rust. The generated instructions deliberately match the old scalar loop.
* `FormLang/Experiments/X86CopyFn.lean`: an evidence-only `FnEvidence` declaration proves behavior and 4096 destination-byte writes. Within the prefix-copy model the lower bound is 4096 when the last byte differs, and 0 otherwise. No all-input zero-gap claim: the strict contract gate must reject this copy; the benchmark keeps it only as a correctness control.
* `pilot/x86/strict/run.sh`: a separate two-register wrapping sum must meet its lower bound of one register computation (return excluded). `MOV; ADD; RET` is proved correct **and not optimal** in this fragment. The accepted `LEA; RET` and optimized Rust have identical linked bytes. See `strict/README.md`.

## Scalar versus SSE2, same wrapping sum

`run.sh` checks both linked sum symbols before timing Rust, scalar assembly and a two-lane SSE2 implementation in a single ELF. The SIMD loop loads unaligned pairs, adds lanes modulo 2^64, combines them and consumes a scalar odd tail. Tests use an independent u128 oracle for every prefix through 1024 words and both 8-byte alignment phases. Native time is a hot-buffer observation, not a theorem.

`SimdPairSum.lean` proves both consume exactly `n` words under the same full-grade cursor-and-sum contract. In the input-load trace model, the scalar uses `n` load instructions and the pair loop uses `n/2 + n%2`, minimal among traces covering the slice with at most two words per load. At 512 words that is **512 vs 256 input loads**, not total instructions or cycles. `X86PairSum.lean` pins the full linked symbol to a reviewed whole-routine interpretation, not a proof from a general x86 ISA semantics; wider-vector competitors are outside the load lower bound.

Observed on a Core Ultra X9 388H (Linux CPU 0, 512 hot words, 12 rotating-order rounds × 8192 calls): median ns/call **scalar 482.20, SSE2 263.22, optimized Rust 123.09**. SIMD was about 1.83× faster than our scalar code; Rust was faster than both. Timing varies with clock and system load. No new axioms or production instructions were introduced.

For the subsequent FormLang-generated AVX2 implementation, same-ISA Rust controls, and raw timing results, see `race/README.md`.
