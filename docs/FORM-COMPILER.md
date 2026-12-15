# Checked Form statement compiler

These are native proof terms for the statement language of `Compiler.lean`,
the machine of `Isa.lean` (not `ISA.lean`), and the contracts of
`SelfHost.lean`. They do not use a Lean oracle or establish a correspondence
between the kernels. To check the proof roots and their imports locally:

```sh
for m in CompilerLoadExact IsaWireBasic IsaByte SelfHost SelfHostExact; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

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

These are conditional transfers. They do not by themselves exhibit a
compiler satisfying `CompilerSpec`, or prove that an external build or
loader produced the specified words.
