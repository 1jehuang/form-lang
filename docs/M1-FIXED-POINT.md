# Native self-hosting: acceptance at `5f907fb`

The executable input is `bootstrap/native.elf`. The compiler source is
`bootstrap/native.txt`, the checked-in textual form of the Sys program
`Stage2.NativeBootstrap.program`. Neither the Lean definitions that construct
that source nor the proof checker are needed to rebuild it. Editing the Sys
generator does not silently change the committed text: run the reference gate
to detect a stale source or seed.

```bash
scripts/bootstrap.sh out
cmp bootstrap/native.elf out/native2.elf
cmp out/native2.elf out/native3.elf
python3 scripts/check-lean-free.py
scripts/bootstrap.sh --check-reference
scripts/check-kernel-compiler.sh
```

Use a new output directory. Requires Bash, GNU coreutils, `cmp`, Python 3 and
`qemu-system-riscv64` (`QEMU` can name the executable). Only the last two
commands use Lean/Lake. The isolated kit contains neither a host parser nor
Lean files. It boots the seed on QEMU `virt`, then boots its output on the
same source. The third compiler also rebuilds the older `bootstrap/seed.elf`
from **different** source. The earlier Form image and serialization checks
remain mandatory. The `--replay` mode of the legacy Form VM accepts only
pinned bootstrap fixtures. Its independent `--text` parser is a test control.

## Observed results
Both the isolated kit and the full reference gate passed from a fresh
`git archive 5f907fb` with no workspace build cache or uncommitted files.

* The 30,566-byte compiler source compiles to 3,390 Form instructions and
  5,555 RV64 words including ECALL. The complete file is 42,700 bytes.
  Seed, native2 and native3 SHA-256:
  `a8c632f7b0836f6eca21422a04bba9933cd98acd2027ab6b1fd52dd4dc8af1b4`.
* A separate replay of 5,229,597 Form instructions checked addition overflow,
  data addresses and UART exclusion on self-input. The replay reproduced
  both the executable Form instructions and the native file. This is one
  trace, not a proof that every run satisfies `ReachableSafe`.
* The reference gate regenerated both native and earlier seeds. It compared
  five non-self ELF images, checked 644 literal cases, a maximal text span,
  16 native rejection controls and 16,518 legacy prefix decisions. The handler
  gate checked 1,984 bytes and nine negative controls.
* `scripts/NativeAudit.lean` checked the transitive axioms of 6,413 declarations
  in 90 imported FormLang modules, including private helpers. The allowlist
  is `propext`, `Classical.choice`, `Quot.sound`. Counts are snapshot-specific.

## What the proofs cover

Names below are in `FormLang.Stage2` unless otherwise qualified.

| Question | Evidence |
|---|---|
| Does the printer emit admissible source? | `NativeBootstrap.source_parse`, `source_words`, `source_nul_free`, `source_length` prove round-trip parsing, bounded numerals and text fit for the actual compiler. |
| Who parses the input? | `Validated.check_spec` proves read-only Sys validation. `NativeBootstrap.load_text` and `agreement` cover byte framing and the fetched compiler. Malformed input clears both cursors. Accepted input reaches the translator with `assemble (compile p)`. |
| Can the worklists and output fit? | `Resource.pipeline_checked`, `Resource.handoff`, `NativePass.layout` cover live stack, serialization, output and reuse of dead scratch space. |
| Are native words computed dynamically? | `NativeLiteral.emit_run`, `NativePass.pass_correct`, `NativeReloc.codegen_run`, `NativeWordBounds.lowerA_bound` cover the literal stack, layout, B/J patching and 32-bit instruction bounds. `NativePass.loop_correct` handles the long conditional exit at the linked instruction level. |
| Does it write a whole ELF? | `NativeElf.package_elf` and `image_eq` connect the header, monitor, page tables and payload to the independent RV64 image builder. `NativeBootstrap.reference_elf` composes this for parsed, word-fitting input with successful ordinary lowering and a fitting native payload. |
| Does the compiler compile itself? | `NativeBootstrap.self_reference` proves that fetched Form execution on its own text writes exactly the reference ELF bytes, for arbitrary initial registers and RAM containing that text. `reproduce` and `two_native_generations` lift this to RV64 instruction-list execution under the conditions below. |

## Interface and trust boundary

`scripts/native-build.py SRC OUT` transports one snapshot of 1 to 131,072
non-NUL bytes to word `0x80000`, with a zero terminator. The guest validates
and compiles it. Form output starts at `0x200000`, the relocation table at
`0x400000`, and native output at `0x500000`. An exclusive cursor immediately
before each output identifies its length. Zero signals rejection. The host
checks cursor bounds, narrows each guest-generated ELF cell to a little-endian
32-bit word and atomically replaces one artifact. It does not supply any ELF
header or payload bytes. `scripts/compile-image.sh` selects Form output, for
which an empty program is valid even though an ELF also needs ECALL.

Native output uses registers 0 through 26, 64-bit literals, word loads/stores,
add, truncated subtract, fence, and in-range branches/jumps. Sub-word operations
and the reference backend's virtual zero register are not part of this guest
contract. Native payloads are limited to `0xEC000` bytes including ECALL.

## Reloading the compiler from its own bytes

`NativeBootstrap.boot_twice` takes one explicit premise: `checkCold fuel = true`.
It produces two RV64 payload executions. The second input is the first run's
extracted ELF file, not a predecoded instruction list supplied by the caller.

* `NativeLoader.load_compilerImage` checks the single-segment ELF layout and
  actual length. `read_words` reconstructs little-endian words, rejecting partial
  cells. `NativeDecode.lowerA_decode` and `decoded_steps` cover every emitted
  instruction, including the signed LUI alias that has two source spellings.
* `self_initial_rel` establishes the concrete zeroed Form register file, GP,
  text memory and window size at payload entry. `NativeMapping.translate_word`
  proves the static Sv39 table walk matches `wordPA` for ordinary data words.
  The UART page is handled separately, not modeled as ordinary physical RAM.
* `body_transport`, `NativeElf.cells_fit` and `cold_commit` establish both
  cursor checks, lossless narrowing of **all** ELF cells and exact publication.
  `NativePublication.finish_exact` and `preserve` model a successful readback
  and atomic rename, or the original file on failure.
* `checkCold_sound` proves the executable safety check implies `ReachableSafe`.
  The reference gate compiles and runs `lake exe nativeSafeCheck` on self-input
  with fuel 5,229,597. It also loads the seed and both rebuilt files, checks
  all 5,555 words per file, and rejects damaged headers, truncation and an
  invalid instruction. These diagnostics do not add a Lean axiom. The large
  Boolean result itself is **tested, not kernel-proved**. Neither this run nor
  the independent Python trace is a universal safety proof for arbitrary input.

The modeled loader validates the ELF envelope, then skips the boot segment to
start at the payload. It does not emulate privileged boot instructions, live
TLB behavior, physical devices, QEMU or monitor execution after ECALL. Booting
both generations is tested on QEMU. Python, exact RAM extraction, the OS,
private staging directory and atomic local rename remain trusted. There is no
claim of power-loss durability, directory transactions or release approval.
