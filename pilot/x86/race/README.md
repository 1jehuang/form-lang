# Hot 512-word wrapping sum: native race

`pilot/x86/race/run.sh` builds the Lean proofs, reproduces the emitted x86 assembly, builds an optimized Rust ELF via justrust, independently compares the three complete FormLang symbols to reference assembly output, and runs locally. Requires Linux x86-64 with AVX2. The generic FormLang entry retains the slice ABI, dispatches size 512 to the vector leaf and uses the original scalar fallback otherwise. We only optimized/timed 512. No cache of answers, input mutation or extra alignment precondition.

Median ns/call on Core Ultra X9 388H, logical CPU 0, hot buffer. Each cell is the median of three process medians. Each process warms up then interleaves eight implementations over 24 timed rounds, 16,384 calls per sample. Offsets are from a 64-byte boundary. Both tuned Rust functions use AVX2 (`objdump` check); Rust-dispatch gets the same length specialization as FormLang. The original Rust source uses the build's default ISA. These are elapsed times including call overhead, not cycle bounds.

| Offset | Original Rust | AVX2 variable-length Rust | AVX2 length-specialized Rust | FormLang slice |
|---:|---:|---:|---:|---:|
| 0 | 32.847 | 15.147 | **12.635** | 13.316 |
| 8 | 32.839 | 19.759 | 19.776 | **13.476** |
| 16 | 32.868 | 19.986 | 19.778 | **13.533** |
| 24 | 32.816 | 19.653 | 19.671 | **13.531** |

Eight independent vector accumulators replace the scalar dependency chain. Where the pointer isn't 32-byte aligned, handle four edge words separately so the 127 interior vector loads are aligned. This beat the strongest Rust control for those three offsets in every paired round; Rust won at the already aligned address on median. Rust could implement the same technique. Raw output in `results/`. The result is for one workload and machine, not all input lengths or all Rust programs.

Lean proves the base fixed schedule's symbolic arithmetic for arbitrary word values and its 512-word cost under a logical cursor contract. For each peeled schedule Lean proves exact in-bounds word coverage. The assembled variants passed widened-reference checks (8,200 slice cases) and 2,048 one-hot tests. Comparing emitted bytes does not verify x86 hardware semantics, and no proof here establishes fastest hardware runtime. This is a development experiment, **not** an admitted per-input runtime release.
