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

## What is observed

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Stage2.NativeProof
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

The template theorem is not yet an invariant for the complete runtime
read/dispatch/counted loop. The runtime proof lane is closing that separately.
Branch relocation, arbitrary 64-bit constants, native ELF construction in Sys,
self-reproduction of the native compiler ELF, total malformed-byte parsing,
and the host/loader/hardware proof chain remain open. Do not equate generation
of a working native payload with completion of original self-hosting.
