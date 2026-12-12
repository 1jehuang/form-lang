# M1 frontend port and validation boundary

This follow-up strengthens the original M1 evidence. It does not replace the
original milestone contract with a smaller development gate and does not claim
that all five milestones, or all of M1, are complete.

## Delivered

`FormLang/Stage2/ValidationSys.lean` constructs the streaming frontend with the
high-level `Sys` API: explicit runtime register arguments, arithmetic updates,
loads and stores, `ifZero`, and `whileNz`. It is not `Sys.emit Front.front` and
is not a generic embedding of an existing `Stmt`. `setLoad` is the single
primitive in-place load absent from the existing API. Explicit block sequencing
retains the grouping of the verified implementation.

* `frontend_code` proves the complete generator state, for every starting
  register allocator position, not just a concrete generated example.
* `frontend_gen` proves `Sys.gen frontend = Front.front`.
* `frontend_image` proves exact equality of assembled ISA words.
* `frontend_correct` proves agreement with Lean's parser on **every accepted
  bounded NUL-free input**, retaining the original machine's assumptions.
* `frontend_total` states the streaming behavior on arbitrary bounded NUL-free
  character streams. Naturals outside the byte range are included in this model.

This supplies a genuine high-level Sys construction for original M1 item 6.
Production pipeline selection is handled separately by the bootstrap integration
owner. Since generated code is exactly equal, selecting this construction does
not require changing seed bytes or weakening any existing accepted-input theorem.
It does not construct a separately validated AST or a rejecting parser.

`FormLang/Stage2/Validation.lean` adds reusable boundary results:

* `front_total`: the real frontend terminates and emits exactly `fin` on every
  bounded NUL-free stream, even when parsing would reject the input.
* `parse_reject_fence_suffix`: the reference rejects every nonempty token suffix
  following a complete fence statement, regardless of its character spelling.
* `nums_reject_short` and `parseN_reject_short_assembly`: every truncated assembly
  payload is rejected, not just one test case.
* `malformed_rejected`: the reference rejects `F F`.
* `malformed_compiles`: for **any** machine compiler satisfying `CompilerSpec`,
  the real frontend followed by that compiler nevertheless terminates on `F F`
  and emits the compiled first fence. This is a machine evaluation theorem for
  all correctly loaded initial states, not a Python runner observation.

Consequently, a general malformed-input rejection theorem for the current
unmodified frontend/pipeline would be false. Existing accepted-input correctness
proofs cannot be advertised as all-byte validation.

## Reproduce

From the repository root, with the repository's Lake toolchain on PATH:

```bash
lake build FormLang.Stage2.ValidationSys
lake env lean --run scripts/M1Validation.lean
```

The regression script kernel-checks 12 accepted/rejected source cases, including
empty input, incomplete statements, trailing statements, short assembly payloads,
invalid assembly opcodes and padding, legitimate empty output, and the reference
lexer's deliberate treatment of unknown characters as whitespace. It performs a
transitive `collectAxioms` audit of 12 public evidence roots, allowing only
`propext`, `Classical.choice`, and `Quot.sound`. It also runs the actual generated
Sys frontend on nine streams, comparing every emitted word and the exact output
cursor to the transducer, including malformed streams.

No `sorry`, custom axioms, `native_decide`, reference artifact substitution, or
host-only rejection claim is used by these proofs.

## Runtime span guard follow-up

`FormLang/Stage2/SysValidate.lean` adds an actual runtime Sys guard, not a host
precheck. It saves the frontend's exact emitted end in register 21, invokes the
high-level Sys prefix scanner, and compares its consumed end against that saved
end. Register 23 is the status: zero means exact span consumption. The guard
reserves registers 21 through 24 and does not write memory.

* `guard_spec` proves, for **every** statement `s` and arbitrary suffix, that
  input `ser s ++ suffix` with the correct exclusive end terminates with status
  exactly `suffix.length`, the exact consumed and saved ends, and all memory
  unchanged. Scanner registers 1 through 6 cannot clobber the saved span.
* `guard_accept` and `guard_reject_suffix` derive success for an empty suffix
  and failure for every nonempty suffix after a valid serialized prefix.
* `Validation.front_total_with_end` retains the frontend's exact output cursor,
  including on malformed text. No host-supplied expected image length is used.
* `checkedFrontend_accept` proves that **every** source accepted by the reference
  parser passes the actual frontend-plus-guard with unchanged serialized output.
* `checkedFrontend_reject_malformed` proves that `F F` returns nonzero runtime
  status for every correctly loaded initial state.
* `checkedFrontend_reject_isa` lifts that rejection to `Steps` of the actual
  compiled Form ISA image. This is not a proof of the RV64/QEMU/host chain.

Reproduce the additional checks with:

```bash
lake build FormLang.Stage2.SysValidate
lake env lean --run scripts/SysValidate.lean
```

The script audits nine proof roots transitively and executes 15 streams using
both the source interpreter and the **compiled Form ISA instruction interpreter**.
It checks identical statuses, preservation of every serialized word and the
saved frontend cursor, and RV64 lowering admissibility. It includes eight valid
programs, six malformed/trailing programs that return nonzero status, and one
explicit remaining-gap regression: `A 1 255 0 0 0` still passes this span check,
even though the reference parser rejects its invalid opcode.

The exact limitation matters: this is not a full syntax validator. Invalid raw
assembly opcodes and other malformed serialized prefixes are not covered by the
valid-prefix suffix theorem. The unbounded scanner's termination contract still
requires a valid serialized prefix. Production branch wiring and native seed
regeneration are separate bootstrap-integration changes, not claimed here.

## Original scope still open

This change does not supply complete native rejection of arbitrary malformed
byte streams, a native ELF replacement compiler, verified host file I/O, a
verified RV64/QEMU execution chain, a general call-stack peak bound, or elimination
of Lean from artifact generation. The original M1 acceptance audit's other open
requirements and the original M2 through M5 contracts remain independently in
force. In particular, the streaming frontend Sys port must not be described as
a full parser/AST validation port merely because its valid-input image agrees.
