# Programs and proofs in Form

From a trusted Linux x86-64 checkout, `./form FILE.form OUT.elf` checks
all declarations before writing a bare-metal RV64 image. Use a fresh output
name. `./form --check FILE.form` requires declarations and writes no binary.
A program without proofs can compile. See [formats and limits](FORM-HOST.md).

## Registers

Save this as `sum.form` and run `./form --check sum.form`:

```text
registers x y result
result = x + y
theorem commuted : out2 = in1 + in0 by affine
```

Names map to registers from 0 in declaration order. `inN` and `outN` mean
initial and final values. Unnamed registers are scratch. Expressions group
left. `+` wraps, `-` saturates at zero, comparisons are unsigned. `[p]`
addresses a word: `x = [p]` loads it, `[p] = x` stores it. Use `loop:`,
`goto loop` or `if x != 0 goto loop` for control flow. The compiler keeps
self-copies and does not fold `3 + 4` into `7`. See [translation](FORM-COMPILER.md#scalar-translation).

The same sum in [Sys prefix notation](FORM-COMPILER.md#checked-sys) is
`P 2 0 1`. `L` loads a constant and `S` sequences two statements. See
[double.form](../examples/double.form). Put declarations after the program,
one per line. Indent continuations. `#` starts a comment.

## Four-lane integer SIMD

Declare vectors just after registers. Each operation acts on four unsigned
64-bit lanes. Arithmetic wraps, including subtraction.

```text
registers p
vectors values bias
p = 16
values = [p]
bias = 5
values = values + bias
[p] = values
```

This adds five to words 16–19. Compile the [loop example](../examples/simd.form)
with `./form examples/simd.form simd.elf`. It has no declarations to check.
Running the ELF requires a V-enabled target. See [operators and memory checks](FORM-COMPILER.md#integer-simd).

## Choose a proof

### Arithmetic

`by affine` checks straight-line immediate loads and adds modulo `2^64`.
The right side sums inputs `in0` through `in26` and unsigned literals.
Zero determines the constant and 27 unit vectors determine the coefficients,
so these 28 evaluations suffice for all inputs. Unsupported instructions
are rejected. This checks the compiled Form image, not an independent ELF
decode. Try changing the assignment above to `result = x + x`.

### Dependent terms

```text
def Id : forall (A : Type), A -> A := fun (A : Type) (x : A) => x
theorem keep : forall (P : Prop), P -> P by term fun (P : Prop) (h : P) => h
```

A `def` is transparent and nonrecursive. A theorem needs a proposition.
`forall (x : A), B` binds `x` in `B`. `A -> B` is nondependent. Application
by whitespace groups left. Parenthesize compound arguments. `Prop` is
impredicative. `Type` through `Type30` are distinct levels. The kernel
normalizes by capture-avoiding substitution. The fragment has no axioms, implicit arguments,
eta conversion or proof irrelevance. Terms and proofs are erased.

Start a sibling module with `import Equality` to use [Equality.form](../FormLang/Equality.form).
Imports contain only other imports, explicit definitions and term proofs.
Each is read once per closure. Cycles, forward references and duplicate names
fail. Run `./form --check FormLang/Core.form` for a client.

### Emitted instructions

Only a root with a program can quote its normalized source (`@source`),
Form ISA fields including padding (`@image`) and RV64 payload bytes
(`@payload`). Libraries can take these values as parameters. Try the
[operand swap](../README.md#quickstart), then `./form FormLang/ReflectedCopy.form copy.elf`.
The [copy proof](FORM-COMPILER.md#image-reflection) checks two rows and
12 bytes including ECALL. The [Sys ADD](FORM-ELF.md#checked-sys-add) rules
out a shift despite identical results and instruction counts.

### Logical deduction

```text
theorem swap : A & B -> B & A by logic intro; cases 1; split; exact 3; exact 2
```

`&` binds tighter than `->`. Both associate right. Hypotheses start at 1.

| Tactic | Effect |
| --- | --- |
| `use NAME` | At the start, bring in an earlier logic theorem. |
| `intro` / `cases N` | Assume the premise / append both parts of a conjunction. |
| `split` | Prove conjuncts left first in separate scopes. |
| `exact N` / `apply N` | Close the goal / reduce it to an implication's premise. |
| `mp N M` | Append the consequence of implication N applied to M. |
| `generalize x` / `at N x` | Introduce a fresh index / specialize a universal hypothesis. |

```text
theorem map : (forall i. P[i] -> Q[i]) -> (forall i. P[i]) -> forall j. Q[j]
  by logic intro; intro; generalize x; at 1 x; at 2 x; apply 3; exact 4
```

One index binder may be active in a formula. Sibling goals share only parent
indices. Close every goal without extra steps (8192 steps, 128 nesting levels).
`Holds[X,Y]` conjoins two finite ledgers. `Holds[]` is true. Start with
`induction X; split;` for the empty and fresh-head cases. X must be first
and occur once in each expression that mentions it. See [Ledger.form](../FormLang/Ledger.form).

Logic over abstract propositions alone says nothing about emitted code.
See [kernel guarantees](FORM-KERNEL.md) and [remaining trust](FORM-HOST.md#follow-a-proof).
Run `python3 scripts/test-form-source.py` for positive and negative examples.
