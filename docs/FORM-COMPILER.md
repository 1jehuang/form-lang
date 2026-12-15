# Checked Form statement compiler

These are native proof terms for the statement language of `Compiler.lean`,
the machine of `Isa.lean` (not `ISA.lean`), and the contracts of
`SelfHost.lean`. They do not use a Lean oracle or establish a correspondence
between the kernels. To check the proof roots and their imports locally:

```sh
for m in NamedCopy ReflectedCopy ReflectedSys SysRetire CompilerLoadExact IsaWireBasic IsaByte SelfHost SelfHostExact; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

## Scalar translation

The author or agent chooses the implementation. The development compiler
does not search for a cheaper equivalent one. It checks the declarations
you supply and emits the program without the proofs. A successful build
alone does **not** establish optimality. Plain programs need no theorem.

For example, save this as `copy.form`:

```text
registers x y
x = x
theorem kept : out0 = in0 by affine
theorem cleared : out2 = 0 by affine
```

`./form --kind form copy.form copy.bin` checks both claims and emits
these two records, each four little-endian 64-bit words:

```text
0 2 0 0    # load zero into r2, the first unnamed register
1 0 0 2    # write r0 + r2 into r0
```

The self-copy used to disappear. Now it uses the ordinary copy rule, even
as the only statement. The declared value stays the same, but the scratch
write and the instruction cost are observable. Deleting a statement is a
source change, and it is only valid if the specification permits it.

1. `bootstrap/registers.form` numbers names in declaration order. A scalar
   expression uses fixed slots above those names, starting over at each
   statement. Each literal, load and arithmetic operator emits a record.
   The last operation of a register assignment writes the destination
   directly. A bare copy uses the two records above. Insufficient scratch
   space rejects the program instead of adding spills. Labels name record
   positions. The result is one Sys `A` block. Raw Sys skips this frontend.
2. The Sys compiler lays out control flow and emits Form ISA records.
   `--kind serialized` instead gives the prefix representation of the Sys
   statement. Proof terms do not add runtime instructions. `by affine`
   checks the actual Form ISA image for its supported instructions.
   Dependent proofs can use `@image` to refer to it too. An unrelated
   `by term` theorem is not a certificate for that image.
3. `./form copy.form copy.elf` emits a bootable RV64 ELF. Form register
   `r` maps to `x(5+r)`. Here the payload is `addi x7,x0,0`, `add x5,x5,x7`,
   then the terminal `ecall`. In general one record can take multiple RV64
   words. For example saturating subtraction takes four. Jump displacements
   use the expanded sizes, so a skipped instruction still occupies space.

## Integer SIMD

```sh
./form examples/simd.form simd.elf
./form --kind form examples/simd.form simd.bin
qemu-system-riscv64 -M virt -m 256M -bios none -nographic \
  -cpu rv64,v=true,vlen=128,elen=64 -kernel simd.elf
python3 scripts/test-simd-native.py -v
```

The example stores `11, 21, 31, 41, 51, 61, 71, 81` at word indices 32
through 39. The monitor prints the retired instruction count, not the
result. The test reads the actual stopped RAM and checks the values.

Declare `vectors a b c` on the line after `registers ...`. There may be
zero to 26 named scalar registers and one to 16 distinct vector names.
Names cannot overlap. A scalar or label called `vectors` still works.
All four lanes start at zero. Use explicit vector operations, not implicit
loop vectorization. A vector assignment executes one operation. Split a
longer expression into assignments. Destinations can alias either input.

| Statement | Effect on four 64-bit lanes | Form opcode |
|---|---|---|
| `vectors a b c` | Initialize the declared groups once before labels | 16 |
| `c = a`, `c = ~a` | Copy, bitwise complement | 17, 18 |
| `c = x`, `c = 42` | Broadcast a scalar register or decimal word | 19 |
| `c = [p + 4]`, `[p] = c` | Read or write four consecutive words, low lane first | 20, 21 |
| `c = a + b`, `c = a - b`, `c = a * b` | Wrap modulo 2^64, unlike saturating scalar subtraction | 22, 23, 24 |
| `c = a & b`, `c = a \| b`, `c = a ^ b` | Bitwise AND, OR, XOR | 25, 26, 27 |
| `c = a << b`, `c = a >> b` | Logical shifts by the low six bits of each corresponding count | 28, 29 |

Both operands of a binary operation must be vectors. Addresses, conditions
and loop control are scalar. Addresses use the ordinary scalar expression
grammar. Transfers require a word index, not a byte address or a multiple
of four. All four words must be RAM: the starting index must be in
`0..4092` or `4608..16777212` inclusive. A single invalid literal is
rejected during assembly. Every executed transfer checks the computed
index before scaling it by eight, then traps via `ebreak` on a bad span.
This checks the Form range and UART exclusion, not allocation ownership
or physical faults. Address expressions themselves use scalar semantics.

The target is the existing bare-metal RV64 environment with RISC-V V 1.0,
64-bit integer lanes, VLEN at least 128 and writable `sstatus.VS`. Setup
requests exactly four lanes at `e64,m2`, checks the returned length, and
clears the declared groups. Vector `i` starts at `v(2*i)`. No operation
uses masked execution or observes tail elements. The bounds use `x1` and
`x2`, outside the scalar register bank. Scalar-only programs do not need V.
This target does not turn the Linux x86-64 host into an AVX2 code generator.

**Artifact contract.** A named program still serializes as one assembly
node (`4`, row count, rows). Its compact ISA uses four little-endian u64
fields per row, in order: opcode, destination vector, left vector, right
vector. For setup the second field is the group count. For moves and NOT
the third field is the source. For broadcasts and transfers the third field
is a scalar register. For a store the second field is the source vector.
Unused fields are zero. Scalar rows keep their usual tags. Control offsets
count compact rows. Raw scalar Sys, the legacy scalar replay interpreter and
`by affine` are not vector consumers. Term proofs can quote the final rows
with `@image` and the actual little-endian RV64 payload with `@payload`.

`registers.form` reserves one internal fence row per target word: ten plus
the vector count for setup, eight per guarded transfer and one per other
vector instruction. These count against the ordinary assembly limits. The
scalar compiler resolves all jumps including over variable-length constants.
`simd.form` checks each span against the relocation table and substitutes
the same number of words. It recomputes the public Form branch offsets
and rejects targets inside a reserved span. Neither proofs nor output
receive placeholders. A plain Sys fence bypasses this pass.

**Evidence.** `FormLang.Simd` proves the lane, register, memory and block
contracts with resolved addresses. `FormLang.Simd.Rvv` proves binary word
decoding for every operand combination, active-lane agreement under
`Config.ready`, and the unsigned guard's equivalence to `Mapped` when RAM
is available. The reference gate runs the same source through both hosts,
checks exact image and payload quotes, and exercises the emitted ELF at
VLEN 128, 256 and 512 under QEMU. Those are observations, not an end-to-end
proof of the assembler, patching pass, full vector machine or timing. The
scalar `compile_faithful` theorem does not cover the patched ELF.

## Image reflection

A root with a nonempty program can use three term atoms in definitions,
theorem statements and witnesses. Each describes the current invocation,
including for `--check` and for every output kind. There is no external
quotation argument. Imported libraries must take the values as parameters.

| Atom | Exact contents | Library and decoder |
|---|---|---|
| `@source` | Normalized program before named assembly, not the original file with imports and proofs | `ByteFold`, `foldBytes` |
| `@image` | Complete Form ISA rows, including unused fields | `ImageWords`, `imageWords` |
| `@payload` | Little-endian bytes at ELF offset `0x5000` through EOF, including the final ECALL, not the header or monitor | `ByteFold`, `foldBytes` |

```text
def ImageFold : Type4 := forall (W : Type2) (I : Type3),
  (W -> W) -> (W -> W) -> W -> (W -> W -> W -> W -> I -> I) -> I -> I
def ByteFold : Type4 := forall (B : Type2) (L : Type3),
  (B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L
```

The parser produces a closed term with seven binders `W I even odd z row nil`.
Each word is the shortest unsigned binary representation: zero is `z`,
two is `even (odd z)` and five is `odd (even (odd z))`. The outermost bit
is the low bit. Rows have exactly four words in order, including unused
fields. The first row is outermost and the last has tail `nil`. Thus the
representation retains every bit, row boundary and the instruction count.
An image costs 43 term actions plus 10 per row and two per significant
word bit. A byte fold uses the same binary coding with a single byte per
cons, first byte outermost. Zero bytes are retained. It costs 34 actions
plus four per byte and two per significant bit. The parser counts each
atom as one surface expression. The expanded term still consumes kernel
resources. Name it once with `def` if reused.
Use the binary fold directly for large literals rather than normalizing
an enormous unary `Count`.

### A checked copy from text to execution

Run `./form FormLang/ReflectedCopy.form copy.elf`. The following are three
views of the **same build**, checked by [explicit Form proofs](../FormLang/ReflectedCopy.form):

```text
@source   registers src dst\ndst = src             (one LF, no final LF)
@image    (0, 2, 0, 0) (1, 1, 0, 2)               (two four-word rows)
@payload  93 03 00 00  33 83 72 00  73 00 00 00   (ADDI, ADD, ECALL)
```

* `reflected_source`, `reflected_syntax` and `reflected_payload` check
  the three quotations against independent specifications. `NamedSyntax`
  covers two distinct three-letter lowercase names and one assignment,
  with exact separators and references bound by declaration order. For
  this grammar the text determines unique rows, even for self-copies.
* `reflected_chain` constructs the Form instruction memory from those rows
  at any natural base in any prior memory. It gives a run and a unique
  state and cost for every completed run. The RV64 model fetches four
  bytes at a time from the quoted suffix and decodes the instructions.
  If Form slot 0 and x5 initially contain the same natural value, slot 1
  and x6 agree on that value after the copy. Slot 2 and x7 are zero.
  The other registers are preserved. Both arithmetic steps add zero,
  so agreement does not rely on a general wraparound correspondence.
* `reflected_build` constructs a modeled 20,492-byte file, including the
  [reference ELF prefix](FORM-ELF.md), and a fresh successful stage given
  source availability, successful I/O and rename. `reflected_publish`
  covers arbitrary modeled stages with the specified prefix length and
  metadata premises. Success gives exact file contents, a suffix read
  and the chain for **every** such read. Failure preserves the prior file.
* `reflected_world` covers all finite traces starting at payload PC 0.
  Hidden state and delay counts are unrestricted. Delays must preserve
  the observed PC and register file. Retirements must project to the
  byte fetch, decode and local register rules in `RvCopyStep`. Each trace
  is a valid prefix. If every enabled instruction admits a finite extension
  by one retirement, a maximal execution exists and **every** finite maximal
  execution has the specified register file at PC 2 after two retirements.
  Here PCs count words. ECALL is fetched, not retired. Maximal means no
  such extension remains, not merely no immediate step. `RvCopyDelay`
  constructs a model with a delay before each instruction. This proves
  neither scheduler fairness nor a cycle bound.

### Which checks support this?

* **Form proof:** `NamedCopy.form` proves that the two literal rows and the
  modeled assembly have the same eight words (`copy_rows`). `copy_binary`
  constructs execution from those rows and fixes the result and cost of
  every completed run. `copy_frame` allows source and destination to
  coincide. Given a unique natural source value and a distinct scratch
  slot, it proves the copy, zero scratch and preservation of other known
  register and memory reads. The cost is two Form ISA instructions, not
  two cycles. The general statement and binary theorems below start after
  named syntax. [Optimality transfer](FORM-MATH.md) additionally needs a
  source optimum and coverage of the allowed lower-level competitors.
* **Lean proof:** `FormLang/Stage2/NativeTranslation.lean` proves
  `compile_faithful` for the modeled scalar RV64 guest, assuming valid
  input, parsing, word fit, successful lowering and image fit. Reading its
  committed ELF back yields the prescribed expansion of each Form record
  in order, one to eight 32-bit words apiece, followed by one `ecall`.
  This is a layout theorem, not an execution-time bound.
* **Integration checks:** `scripts/test-form-source.py` compares named
  and explicit Sys outputs on the Linux CLI. `scripts/check-form-bootstrap.py`
  checks independently specified records and RV64 bytes, including an
  overwritten sum and a jump over a two-word literal. Run
  `python3 scripts/test-reflected-copy.py` to compare both ELF outputs
  and the full five-page prefix, inspect loaded bytes and all 32 integer
  registers at the three PCs in QEMU (cold and primed), and reject a
  changed spelling, a stale payload and a one-bit candidate change without
  replacing the output. These are observations, not proofs of the host.

For a second live program, [the checked Sys ADD](FORM-RETIRE.md) proves
the complete character parse, the Form record, the emitted ADD and ECALL,
and a matching execution with exactly one retirement. The same test also
checks that substituting a shift, despite equal length and arithmetic
result, blocks publication.

These checks validate specific translations, not the host's parser or
compiler for arbitrary input. The [Linux host](FORM-HOST.md) must quote the right buffers, the
checker must be sound, and the OS, loader and processor must implement
their stated contracts. The prefix construction does not verify boot
execution. There is no hardware optimality claim. The [release contract](RUNTIME-RELEASE.md)
is separate from development compilation.

## Source, machine and cost

* `CompilerStmt.form` defines `Stmt`, `IsStmt` and `Eval a s t x`. The
  constructors are `basic`, `sequence`, `ifz`, `whilenz` and `asm`.
  `Eval` is the least big-step relation, not the terminating-by-construction
  `Core.Prog` fold. A skipped arm needs syntax, not evaluation. A nonzero
  loop iteration requires the body result and a loop derivation from it.
* `Isa.form` and `IsaSteps.form` represent a flat `Code` by its `span` and
  indexed `Cell` graph. `Image` gives induction by empty, singleton and
  concatenation. `CodeAt F p d` includes every cell at its shifted address
  in fetch relation `F`. It does not assert uniqueness. `IsaFetch` and
  `IsaDense` prove that `fetch d` for an `Image` is unique, covers exactly
  the in-bounds natural indices and has no instruction at the end.
* `Edge F` requires a fetch, a decision matching the actual guard, and a
  transition from `base + startI` to `base + endI`. Thus `back n` jumps
  by `-(n+1)`. Negative **destinations** are not represented as machine
  states. `Steps F a s b t x` is the least reflexive, step-closed relation.
  `MRun d s t x` starts at zero and ends at `pc (span d)` (the length,
  normalized by adding zero). Getting stuck elsewhere is not success.
* `Vec` retains instructions, loads, stores, branches and flushes. `brC`
  charges one instruction and one branch for each test or jump. `Same`
  transports any predicate of the whole state and vector. `LeV` compares
  only the five resource projections, componentwise. These are abstract
  charges, not hardware cycle estimates.

`CompilerCode` computes `compileStmt`. An `ifz` lays out the test, nonzero
arm, forward jump and zero arm. A loop emits a test, body and backward jump.
`Compiler.compile_correct` takes `Eval a s t x` to `Steps` at **any** natural
position with `CodeAt F p (compileStmt a)`. `compile_run` specializes this
to `MRun (compileStmt a) s t x`, with the same `t` and `x`. `link` composes
two runs. `language_complete` embeds any `Image d` via `asm d` with both
implications. None of these requires a jump-safety condition.

`IsaDet.steps_det` needs unique fetch and a halting endpoint.
`CompilerDet.machine_eq_source` compares any completed machine run with a
**given** source run. `eval_det` follows. Agreement on existing runs alone
cannot recover a missing source evaluation.

## Word graphs and binary execution

`Count`, statements and code are Church encodings. Numeral induction needs
`IsCount`, not just membership in `Count`. `Word` is a predicate of a result
and `Regs` is a graph of reads. `bank f` embeds singleton reads of a function.
An arbitrary `MSt` is not assumed to be a pair of total natural-valued banks.
`NZReg` negates the zero read, not an existential positive read on an
arbitrary graph. `Basic` also admits arbitrary state transformers paired
with charges and records. The semantic compiler proof works at this level.

`IsaBasic` supplies the actual `li`, `addI`, `subI`, `ld`, `st`, `fence`,
`ldw`, `stw` graphs. `IsaWord`, `IsaSub`, `IsaQuotient` and `IsaByte` prove
single natural results for composition, powers of two, saturating subtraction,
positive-divisor Euclidean division and remainder, and `getB`/`putB` on
generated operands. Byte address `x` selects byte `x % 8` of word `x / 8`.
Arithmetic is unbounded. This is not a fixed-width processor model.

| Interface | Checked boundary |
| --- | --- |
| `WireBasic`, `WireInstr`, `WireStmt` | Concrete constructors with width tags 0, 1, 2 for 1, 2, 4 bytes, `IsCount` for backward magnitudes' predecessors, and `Packed` assembly. Not every operand requires `IsCount`. `compile_wire` yields `Packed (compileStmt a)`, an `Image` with wire instructions in every cell. |
| `decode1_encode` | For each `WireInstr i` and predicate `P`, decoding the four fields of `encode i` is propositionally equal to `P i`. Not the reverse round trip for arbitrary input words. Padding may be ignored. |
| `assemble`, `At`, `fetchW` | Assembly is four **words** per instruction, not ELF or a host executable. `At m base xs` requires each covered word to be present and unique. `fetchW` bounds-checks the instruction index, reads four fields at `base + 4*pc + j`, and decodes them. The instruction memory is fixed and distinct from the evolving data state. |
| `fetchW_load_exact` | Given `Packed d` and `IsCount base`, overlaying `assemble d` on arbitrary memory by `loadImg` yields fetch equivalence at every index, including out of bounds. `load_frame` preserves outside reads. |
| `machine_to_binary`, `binary_to_machine` | `Packed d` and `At m base (assemble d)` suffice for both directions between `MRun d s t x` and `BinaryRun m base d s t x`. `source_to_output` uses `WireStmt` and `At` for forward execution. `source_to_binary` constructs the overlay on `mem s` at a natural base. `binary_eq_source` still takes an existing `Eval`. |

## Optimality and self-application

`CompilerOptimal.optimal_on_isa` maps `SOptimal post a` to
`MOptimal post (compileStmt a)`. Correctness here includes a terminating
run satisfying `post` on **every** input. Rivals are all `WireStmt` sources
or all `Packed` images meeting that same total specification. `asm`
supplies the machine rival's source witness. The theorem transfers a given
lower bound, not an algorithm for finding an optimal program.

`SelfHostData.ser` is prefix source order, tags 0 through 4. `asm` carries
an instruction count followed by its assembled words. `CompilerSpec src dst p`
requires a terminating `Eval p s t c` producing `OutputAt dst a t` for every
`WireStmt a` and every `s` satisfying `InputAt src a s`. `HostABI` describes
the addresses 2^20 and 2^21, but the transfer theorems are parametric.

* `bootstrap_fixpoint` specializes this premise to `a = p` given `WireStmt p`
  and its input. The covered words must equal stage zero's output, not just
  decode to a program with similar behavior. Other memory is unconstrained.
* `self_hosted_correct` gives build witnesses and forward execution from
  the actual output memory. `two_generations` uses a self-build as the next
  machine compiler's instruction memory. `self_hosted_cost` compares two
  given build derivations, not build cost with execution cost.
* `self_hosted_binary_optimal` additionally uses source optimality and
  transfers it to binary reads of the build's final memory.

These are generic conditional transfers. [Stage1](FORM-STAGE1.md) supplies
`stage1_spec` for the concrete compiler. In [BootBuild](FORM-SELFHOST.md),
`boot_ready` constructs the input, runs the self-build and uses its output
to compile admitted Sys text. [Backward simulation](FORM-BACKWARD.md) needs
assembly confinement. None of these results identifies a file written by an
external build or verifies the Linux loader.
