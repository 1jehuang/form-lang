# Strict SysV wrapping-add leaf

Run `pilot/x86/strict/run.sh` with `lake`, `justrust`, binutils, Python and `taskset` on PATH. The script emits the assembly include from the Lean declaration, builds a release ELF on hosted, checks the linked `form_strict_sum` against its Lean contract, inspects both symbols, and pins the returned ELF locally. Set `CPU` to choose an allowed logical CPU.

Observed on an Intel Core Ultra X9 388H, CPU 0, hosted run `20261205-234909834-144805`, ELF SHA256 `2486934c7755c5eee98cfad7ed2867ccb5815cf2dc5a732cb841072d405fc741`:

| Implementation | Complete linked bytes | Median ns/call | Min..max |
|---|---|---:|---:|
| Strict FormLang | `48 8d 04 37 c3` | 0.735 | 0.734..1.246 |
| Optimized Rust | `48 8d 04 37 c3` | 0.735 | 0.735..1.585 |

Both compute `RAX = RDI + RSI` modulo 2^64 with `lea`, then `ret`. Each passed 49 edge pairs and 100,000 deterministic pseudorandom pairs against a widened reference. After warmup, each sample made 5,000,000 dependent calls through the same indirect-call loop; the 20 rounds alternated which implementation ran first. These numbers include loop and call overhead, not just instruction latency. Identical linked code and equal rounded medians are observations for this two-argument leaf, not a conclusion about array reduction or optimal elapsed time.
