# Programs and proofs in Form

From a trusted checkout on Linux x86-64, run `./form --check FILE.form`
to check a module without writing a binary. Use `./form FILE.form OUT.elf`
to check a program and emit a bare-metal RV64 image. A successful build
can replace the output. See the [host guide](FORM-HOST.md) for other output
formats and resource limits.

[Registers](#registers) · [SIMD](#four-lane-integer-simd) · [Arithmetic](#arithmetic-proofs) · [Proof terms](#dependent-types-and-proof-terms) · [Instructions](#proving-properties-of-emitted-instructions) · [Logic](#logical-deductions) · [Ledgers](#finite-ledger-induction)

## Registers

List the registers in order, starting at register 0. Here `out2` is the
final value of `result`, and `in0` and `in1` are the initial values of `x`
and `y`. Save this as `sum.form` and try `./form --check sum.form`:

```text
registers x y result
result = x + y
theorem commuted : out2 = in1 + in0 by affine
```

In this notation `+` wraps, `-` saturates at zero, and expressions associate
left. `[address]` loads a word or stores it on the left of `=`. Labels take
the form `loop:`. Use `goto loop` or `if x != 0 goto loop`. Comparisons are
unsigned. Unnamed registers above the declared list are compiler scratch.
[The term checker](../bootstrap/term.form) is a complete example.

The scalar compiler expands what you wrote. It keeps `x = x` and emits
both literals and the add for `x = 3 + 4`. Write `x = 7` if that is the
implementation you want, then check the properties that matter, including
any observed scratch registers. See [scalar translation and its proof
boundaries](FORM-COMPILER.md#scalar-translation).

### Prefix notation

The same program can be written in Sys prefix notation:

```text
P 2 0 1
theorem commuted : out2 = in1 + in0 by affine
```

`P` writes a sum, `L` loads a constant, and `S` sequences two statements.
After the Sys program, put each declaration on its own line. Indent
continuation lines. `#` starts a comment.
Run `./form examples/double.form double.elf` to check two theorems and
compile a [longer example](../examples/double.form).

## Four-lane integer SIMD

Put `vectors` directly after `registers` to use four unsigned 64-bit lanes
per vector. For example, this adds five to four consecutive words:

```text
registers p
vectors values bias
p = 16
values = [p]
bias = 5
values = values + bias
[p] = values
```

`./form` emits RISC-V V 1.0 instructions directly, with no compiler flag.
You need a V-enabled target to **run** the ELF, not to compile it. Arithmetic
wraps per lane, including subtraction. See [the loop example](../examples/simd.form)
and [operators, memory checks and proof scope](FORM-COMPILER.md#integer-simd).

## Arithmetic proofs

Use `by affine` for equalities like `commuted` above.

`in0` through `in26` denote arbitrary initial register values. `outN` denotes
the final value. The right side is a sum of inputs and unsigned 64-bit literals.
All declared theorems must pass before publication. Plain Sys programs have
no proof obligations. Run `python3 scripts/test-form-source.py` for controls.

`bootstrap/affine.form` checks equalities for straight-line immediate loads and adds
modulo 2^64, not Lean naturals. These instructions preserve affine expressions
in the initial registers. Evaluation at zero determines the constant, and
each unit vector determines one coefficient after subtracting that constant.
Thus agreement at all 28 points implies agreement on every input. Other
instructions are rejected for this proof rule, not approximated.

This checks the Form instruction image from the same compiler run as the
output, not the ELF independently. See [why the comparisons suffice](FORM-AFFINE.md).

## Dependent types and proof terms

```text
def Id : forall (A : Type), A -> A := fun (A : Type) (x : A) => x
theorem keep : forall (P : Prop), P -> P by term fun (P : Prop) (h : P) => h
```

Run `./form --check FormLang/Equality.form` for a complete
definition of equality with reflexivity, symmetry, transitivity, congruence
and a dependent function example. A `def` is a transparent, nonrecursive
definition. A `theorem` needs a proposition as its target. Both can refer to
earlier explicit declarations. `forall (x : A), B` is a dependent function
type. `A -> B` is the nondependent case. Space applies a function, left to
right. Use parentheses around arguments containing binders or applications.

The Form kernel checks the declared types and witnesses, normalizes beta
redexes with capture-avoiding substitution, and compares canonical terms.
`Prop` is impredicative. `Type`, `Type1`, ..., `Type30` are successive
universes, not silently interchangeable. There are no axioms, recursive
definitions, implicit arguments, eta conversion or proof irrelevance in
this fragment. Resource exhaustion rejects the module. Definitions and
proofs are erased, not compiled into runtime functions. A dependent proof can
use `@source` for the normalized program, `@image` for the Form ISA rows and
`@payload` for the RV64 instruction bytes from the same build.

For module reuse, put `import Equality` at the beginning of a sibling
`.form` file. Imports are checked together in dependency order. Each file is
read once, cycles are rejected and imported files must contain only explicit
definitions, term proofs and their imports. All declarations share the same
namespace. Individual sources are limited to 128 KiB. Checking and emitting
an ordinary module both allow 768 KiB of source across its import closure.

`./form --check FormLang/Core.form` checks the equality
library and state-threaded cost semantics, including the exact sequencing
law. `bootstrap/parse.form` resolves term names and binders into a postfix
stream for `bootstrap/term.form`. The Python term parser is a test oracle
only. Run `python3 scripts/test-parse-native.py` to compare the streams.

## Proving properties of emitted instructions

Try `./form --check examples/image.form`. In a copy of [the example](../examples/image.form),
change `x + y` to `y + x` and check it again.
The sum theorem still holds, but `exact_row` fails because the two register
operands are in the wrong order. `@image` denotes every instruction field,
including padding, not a digest or a user-supplied description.

Run `./form FormLang/ReflectedCopy.form copy.elf`. The [copy proof](FORM-COMPILER.md#image-reflection)
binds the named program to two Form instructions and the 12-byte RV64
payload. It proves destination agreement, staged file readback and two
retirements before ECALL under explicit machine assumptions. This is not
a cycle count or a proof that a particular processor conforms. Only a root
with a nonempty program can use the three atoms. Libraries take the folds
as parameters.

For an example where equal results and equal instruction counts are **not**
enough, [the checked Sys ADD](FORM-RETIRE.md) doubles a register.
It requires `ADD x6,x5,x5`, not a shift by one. The proof connects the
actual source, Form row and RV64 bytes to a matching one-retirement
execution under explicit input and machine conditions.

## Logical deductions

```text
theorem swap : A & B -> B & A by logic intro; cases 1; split; exact 3; exact 2
```

The [logic checker](../bootstrap/logic.form) checks proofs over abstract propositions. `&` binds
more tightly than `->`, both associate right, and parentheses override this.
Use `intro` to assume the premise of an implication. Hypotheses are numbered
from 1 in introduction order. `cases N` appends the two parts of hypothesis N
to the context. `split` proves a conjunction left first, with separate scopes.
`exact N` closes a matching goal. `apply N` uses an implication whose conclusion
matches the goal and leaves its premise to prove. `mp N M` derives and appends
the conclusion of implication N from a matching hypothesis M. Start a proof
with `use NAME;` to introduce an earlier logical theorem as a hypothesis.
Imports are ordered, with no forward references or cycles. `bootstrap/module.form` prefixes
the earlier statement as an implication premise and inserts `intro`. Both
the imported proof and its consumer must pass the checker. All goals must be closed
with no extra steps. Each proof is limited to 8192 steps and formula parsing
to 128 nested levels.

### Quantified predicates

```text
theorem map : (forall i. P[i] -> Q[i]) -> (forall i. P[i]) -> forall j. Q[j] by logic intro; intro; generalize x; at 1 x; at 2 x; apply 3; exact 4
```

`generalize x` introduces a fresh, arbitrary index for a `forall` goal.
`at N x` specializes universal hypothesis N at that in-scope index and
appends the result. A `split` shares the parent indices but not indices
introduced in a sibling proof. In particular, an empty index type is valid.
`bootstrap/logic_source.form` interns unary predicate applications and constructs substitution
tables. The Form checker verifies the quantifier rules and scope. Only one
index binder can be active in a formula. `Holds[...]` is reserved for ledgers.
`FormLang/BoundLedger.form` uses these rules with competitor programs as the
indices. Its predicates are abstract, not measurements or proofs of a
particular program's cost.

### Finite ledger induction

`Holds[X,Y]` means that every proposition in the concatenation of finite
ledgers X and Y holds. `Holds[]` is true. Start a logical proof with
`induction X; split;` to prove the empty case and then the step from an
arbitrary tail to that tail with one fresh proposition prepended. X must
occur first and only once in every ledger expression mentioning X. Use
imports in a separate theorem. `bootstrap/logic_source.form` constructs
both obligations and keeps the fresh head separate from user identifiers.
The Form checker verifies both deductions. Proof-only modules need no placeholder program.
Run `./form --check FormLang/Ledger.form` to check the module
without emitting an executable. The module proves
both directions of the append law and uses it to weaken a claim. This is
a conjunction model, not a translation of Lean's list membership proof.
Abstract propositions do not assert properties of the executable.

## Trust boundary

The [kernel proofs](FORM-RAM-LINK.md) derive typing for the rows of
a successful numerical checker trace. They do not derive that trace from
an executable success bit. The checker for explicit terms receives syntax,
not inferred types or reduction answers. Trust the starting sources and
monitor or seed, parser and implementation links, runtime, hardware, and
on Linux the OS and filesystem. The Lean development is an independent
reference. Passing this library does not establish consistency of the
calculus or equivalence of the two kernels.
