# Dynamic native output: current M1 contract

The `FormLang.Stage2.NativeEncoding`, `NativeFormat`, `NativeCompiler` and
`NativeProof` modules construct RV64 instruction words from runtime Form
instruction records. This is not a precomputed compiler image or a host
assembler substituted for the translator.

## What is proved

* `NativeEncoding.word_run` proves arithmetic field packing for arbitrary
  runtime operands whose registers do not alias the accumulator/scratch.
* `word_exec` and `pack_exec` prove compiled Form ISA execution of those
  constructors with their exact modeled instruction costs.
* `NativeFormat.rType_arith` and `iType_arith` justify additive field packing
  against the existing backend's disjoint bit encoders.
* `NativeProof.template_correct` universally identifies each supported
  instruction's template output with `Backend.Rv64.lowerB` encoding.

The runtime translator supports natural-word records for short `li` constants
0 through 2047, register homes 0 through 26, add, truncated subtraction,
doubleword load/store and fence. It validates register and canonical unused
fields. Successful translation appends the native monitor `ecall` instruction.
Input cursor is r1, output cursor r2, record count r10, status r12. A nonzero
status leaves a partial prefix which MUST NOT be executed or published.
The caller must supply readable complete records and nonoverlapping storage.

`NativeRuntime.translator_fetched` in `Stage2/NativeLoop.lean` covers the
whole supported stream, including empty input. It uses the same entry as the
ELF emitter. Starting with the runtime count at 8191 and records at 8192,
the fetched Form program writes exactly `Backend.Rv64.lower` at 16384,
including ECALL. It publishes the exclusive end at 16383 and success at
16382, writes at most four words per record plus one, and preserves all
memory outside that region. At maximum input length the two publication
words overlap the end of the input, but publication follows the final read.
The proof uses separate code fetch and data memory as in `StepsF`.

`NativeRuntime.total` in `Stage2/NativeReject.lean` handles arbitrary initial
word memory when the record count fits the layout (0 through 2048). The
runtime either succeeds on the whole span or stops at the first invalid
record. `accepted_iff` identifies the accepted fields with canonical encodings
of supported basic instructions. On rejection, `translator_rejects` proves
status one, consumption through the offending record, the exact retained
output prefix and no appended ECALL. The count is in records: an adapter must
still reject truncated byte/word input before exposing memory to this ABI.
These theorems concern the Form-to-RV64 translator, not the text parser.

## What is observed

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Stage2.NativeReject
lake env lean --run scripts/NativeCompiler.lean test "$JCODE_SCRATCH_DIR/native-output"
scripts/check-native-compiler.sh "$JCODE_SCRATCH_DIR/native-source-path"
```

The gate rejects nonstandard transitive axioms, compares 186 dynamic cases to
the production RV64 backend, tests empty input and 15 invalid/partial controls,
and runs runtime-produced native words under QEMU. Its 44-record payload
prints `NATIVE` via the actual UART and returns to the existing monitor.
The monitor and ELF shell are still produced by the trusted host backend.
The initial differential gate runs the translator through the host's sound
Form interpreter (`Sys.run`). The source-path gate additionally lowers the
translator itself to RV64, boots it in QEMU with the compiled Form records in
memory, extracts native output through checked status/end fields, and compares
all output words. It then runs the extracted payload and checks the UART.
Native reject paths at the first and a later record preserve the prior artifact.
The input count, record framing and nonaliasing are checked before execution.
These are emulator observations, not proofs of QEMU or the loader.

The second gate compiles actual text using the pinned RV64 compiler seed, feeds
its Form output records to the runtime Sys native translator, checks the native
bytes match independently translated input, and executes them in QEMU. The file
translation entry does not invoke the reference backend to generate or check
payload words. It rejects incomplete records, unsupported opcodes, malformed
records after valid prefixes and input/output aliasing before publishing output.
On rejection the prior payload is left unchanged and no new ELF is written.

## Still required for original M1

The fetched Form theorem does not establish native CPU execution of the
translator itself or prove that the host suppresses publication on failure.
Branch relocation, arbitrary 64-bit constants, native ELF construction in Sys,
self-reproduction of the native compiler ELF, total malformed-byte parsing,
and the host/loader/hardware proof chain remain open. Do not equate generation
of a working native payload with completion of original self-hosting.
