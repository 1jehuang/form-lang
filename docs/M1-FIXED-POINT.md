# Native self-hosting: acceptance at `9024131`

This is the historical RV64/QEMU acceptance record. The current development
command is `./form --bootstrap NEW_DIRECTORY`. See [Form host](FORM-HOST.md)
for the script-free path and the separate independent reference gate.

**Kernel result:** `NativeBootstrap.self_hosted first second` proves two
complete generations from ELF bytes in the modeled RV64 machine. Its only
arguments are the two initial retired-instruction counter values. It assumes
neither a trace nor a Boolean safety test. The theorem is not a claim that
QEMU, physical hardware or the operating system implements the model.

The executable input is `bootstrap/native.elf`. The compiler source is
`bootstrap/native.form`, the checked-in textual form of the Sys program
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
commands use Lean/Lake. The isolated kit contains neither a host Sys parser nor
Lean files. It boots the seed on QEMU `virt`, then boots its output on the
same source. The third compiler also rebuilds the older `bootstrap/seed.elf`
from **different** source. The earlier Form image and serialization checks
remain mandatory. The `--replay` mode of the legacy Form VM accepts only
pinned bootstrap fixtures. Its independent `--text` parser is a test control.

## Observed results
Both the isolated kit and the full reference gate passed from a fresh
`git archive 9024131` with no workspace build cache or uncommitted files.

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
* `scripts/NativeAudit.lean` checked the transitive axioms of 7,601 declarations
  in 130 imported FormLang modules, including private helpers. The allowlist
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

`NativeBootstrap.machine_compiled` proves cold boot through **complete Form
code generation and handoff to native translation** on the printed compiler
source without a trace or safety premise. The earlier 512-step
`machine_prefix` remains a separate finite control. The stronger result uses
induction over remaining text and worklist weight, not a fixed trace length.

* `Validated.safe_check` proves arithmetic and memory-window safety for every
  framed input, including every digit of an overflowing numeral up to rejection.
  `SafeLink.Run.link` transfers the executed path into the actual compiled
  instruction list. `validator_safe` isolates the remaining `ReachableSafe`
  obligation precisely at the first instruction after validation.
* For self-input the validator exits at Form PC 473 with status zero and the
  original data memory. Instrumenting the Form replay at `validatedPC` observed
  1,608,088 instructions before this boundary. The count is a measurement,
  not a hypothesis or conclusion of the theorem.
* `FrontSafe.front_safe` carries the remaining numeral bounds and write cursor
  through the streaming loop, including padding writes and the final flush.
  `serialized_safe` links the validator's successful branch to that loop for
  any admitted source. `machine_serialized` proves that decoded RV64 execution
  leaves exactly `ser program` in memory and the correct exclusive end in x7.
  On self-input the replay reached Form PC 820 after 3,116,665 steps with
  17,810 serialized words. These numbers are observations. The proof ends at
  the semantic boundary before the serialized-span guard, regardless of fuel.
* `StageSafe.guard_safe` checks the serialized span. `StageSafe.work_safe`
  proves that every live stack pop, subtree dispatch, and jump emission is
  safe. Each iteration consumes work and can push at most three three-word
  items. `StageSafe.stack_slack` proves the nine-word reserve from the existing input
  limit, with no added restriction on tree shape. `StageSafe.compiled_safe`
  links the result and the final length store to the actual compiler.
* `NativeBootstrap.entry_safe` covers every admitted source through the
  handoff. `machine_compiled` proves that the decoded self-build writes exactly
  `assemble seedCode` at `OUT`, publishes its end at `LENW`, and clears the
  stale ELF cursor. The suffix beginning at `entryPC` is handled by
  the native backend safety proof below.
* On self-input, the replay reached Form PC 1307 (RV64 instruction index 2081)
  after 4,579,550 Form instructions. All 13,560 output words matched the Form
  compiler image. This count is measured, not required by the theorem.
* `machine_reject` covers every span-admitted byte list that fails parsing or
  word bounds. It proves decoded execution from boot through ECALL and monitor
  dispatch with both cursors zero and preservation of the previous artifact in
  the file model. No full-trace certificate is required. Backend-only rejection
  of a well-formed but unrepresentable program is a different case.

## Full native execution

`NativeBootstrap.self_safe` discharges `ReachableSafe` by composition, not by
running a 5.2-million-step computation in the kernel. `safety_certificate`
proves there exists sufficient fuel for the arithmetic and window checker.
`self_hosted` uses that structural safety proof directly. `machine_twice`
remains a separate, conditional way to derive the same conclusion.
The second boot consumes the first run's extracted bytes with fresh registers
and a separately chosen counter. No predecoded instruction list is an input.

* `NativeLiteral.emit_safe` bounds the signed decomposition and three saved
  digits. `NativeRuntime.dispatch_safe` covers basic instructions.
  `NativePass.pass_safe` tracks the table and at most eight output cells per
  record. `SafeLink.Replace.far` transfers the loop to its actual jumps.
* `NativeReloc.codegen_safe` covers branch patches and `NativeElf.package_safe`
  covers the entire accepted ELF writer. `NativeBootstrap.compile_file`
  generalizes decoded payload execution to arbitrary admitted files with
  successful ordinary lowering and fitting payloads, not just self-input.
* `relocation_exit` covers failed relocation after admissible first-pass
  records, even after earlier patches. A nonzero status leaves the publication
  cursor zero. `guarded_oversize` rejects excessive record spans. These results
  are not a completeness proof for every unsupported backend instruction.
* `NativeLoader.load_compilerImage` checks the single-segment ELF layout and
  actual length. `read_words` reconstructs little-endian words, rejecting partial
  cells. `NativeDecode.lowerA_decode` and `decoded_steps` cover every emitted
  instruction, including the signed LUI alias that has two source spellings.
* `reload_boot`, `reload_handler` and `reload_tables` recover the boot stub,
  trap handler and page table words from the loaded file. `NativeBootStub.boot_correct`
  executes the actual 60-word stub under the model's reset and CSR rules.
  `Ready.entry` establishes the exact payload register file starting from
  zeroed registers, including GP, and proves preservation of input memory.
* `self_initial_rel` establishes the concrete zeroed Form register file, GP,
  text memory and window size at payload entry. `NativeMapping.translate_word`
  proves the static Sv39 table walk matches `wordPA` for ordinary data words.
  `cold_access` ties the guarded Form trace to that layout: every reached
  data load or store maps to eight consecutive RAM bytes outside the UART page.
  This is not a model of live TLBs or implicit page-table walks.
* `NativeMonitor.handler_dispatch` executes seven monitor words, selecting the
  success path for supervisor ECALL and the fault path for other causes.
  `report_separation` checks report confinement. `NativeReport.success`
  proves the decimal UART store trace and poweroff request (`0x5555`) on
  the success path. Device acceptance of these requests is not modeled.
* `body_transport`, `NativeElf.cells_fit` and `cold_commit` establish both
  cursor checks, lossless narrowing of **all** ELF cells and exact publication.
  `NativePublication.finish_exact` and `preserve` model a successful readback
  and atomic rename, or the original file on failure. `NativePhysical` proves
  aligned little-endian load/store correspondence under the static mapping.
  `machine_file` connects a corresponding stopped snapshot to the descriptor
  protocol, including readback checks and failure preservation.
* `mapped_sound` and `checkCold_sound` prove the stronger executable checker implies `ReachableSafe`.
  The reference gate compiles and runs `lake exe nativeSafeCheck` on self-input
  with fuel 5,229,597. It also loads the seed and both rebuilt files, checks
  all 5,555 words per file, and rejects damaged headers, truncation and an
  invalid instruction. It detects mutations to the boot stub, trap vector code
  and page tables. These diagnostics do not add a Lean axiom. The large
  Boolean result at that exact fuel is **tested, not kernel-proved**.
  In particular, MMIO exclusion is separate from `self_safe`, which proves
  arithmetic safety and the GP-relative window bound. Neither this run nor
  the independent Python trace is a universal safety proof for arbitrary input.

The machine model assumes uninterrupted boot from the initialized RAM image,
writable boot CSRs with the specified reset state, the emitted PMP/Sv39 settings
and supervisor ECALL delivery to the machine trap handler. The virtual-memory
execution model is not a proof of real CPU, cache, interrupt, firmware or QEMU
behavior. Device responses and exact host RAM extraction are trusted.
The [host publication contract](M1-IO.md) describes directory pinning, exclusive
staging, verified descriptor readback, atomic local rename and nine additional
fault and namespace tests. Python and OS implementation correctness remain
outside Lean. There is no claim of power-loss durability or release approval.
