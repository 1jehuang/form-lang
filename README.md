<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/form-mark-dark.png">
  <img src="assets/form-mark.png" alt="Form's nested Platonic solids" width="152">
</picture>

# form-lang

**Prove what code does and what it costs.**

Form is a self-hosted systems language. Proofs can inspect the [RISC-V bytes](docs/FORM-RETIRE.md) the compiler emits.

[Website](https://jcode.sh/form-lang) · [Guide](docs/FORM-LANGUAGE.md) · [Proofs](docs/FORM-SELFHOST.md) · [Self-hosting](#self-hosting)

</div>

## Quickstart

On **Linux x86-64**, build a bare-metal RV64 image from a trusted checkout. No installation required.

```sh
cp examples/image.form sum.form
./form sum.form sum.elf
```

The [example](examples/image.form) adds two registers. Here’s the program and its first proof:

```text
registers x y result
result = x + y

theorem sum : out2 = in0 + in1
  by affine
```

`sum` proves that register 2 holds the sum of registers 0 and 1 for **every pair of 64-bit inputs**, including wraparound.
The second proof, `exact_row`, checks the operand order in the emitted Form instruction.

Now swap the operands in `sum.form`:

```diff
- result = x + y
+ result = y + x
```

Run `./form sum.form sum.elf` again. **`sum` passes, but `exact_row` fails.**
The answer is the same, but the instruction changed. Form leaves the original `sum.elf` untouched.

## What does a snapshot cost?

In Form’s [memory model](docs/FORM-SNAPSHOT.md), one page-table entry covers a whole workspace.
Taking a snapshot marks that entry read-only and flushes the translation cache (TLB). **No pages are copied.**

| Resource | [Exact cost](FormLang/Snapshot.form) | [Lower bound](FormLang/SnapshotBound.form) |
| :--- | ---: | ---: |
| Instructions | 4 | 2 |
| Cache lines touched | 1 | 1 |
| Loads | 0 | 0 |
| Page-table writes | 1 | 1 |
| TLB flushes | 1 | 1 |

If the entry must change and the TLB holds its old value, every correct implementation in this model needs a write and a flush.
The two extra instructions set up the address and value. These counts say nothing about CPU cycles.

Check the proof with `./form --check FormLang/SnapshotBound.form`.

## Self-hosting

The [compiler and proof checker](bootstrap/) are written in Form. Rebuild with an empty `PATH` and a fresh directory name:

```sh
PATH='' ./form --bootstrap build
PATH='' ./build/form3 --audit
```

`--bootstrap` builds two generations and checks that all three executables match byte for byte.
`--audit` checks the [proof library](FormLang/) with the rebuilt compiler. Neither needs Lean, Python or a system compiler.

To start without the bundled executable, use the [Linux cold start](docs/FORM-COLD.md) or [bare RV64 monitor](docs/FORM-BARE.md).

---

Form is experimental and [source-available](LICENSE). Builds check the proofs you supply. [Release certification](docs/RUNTIME-RELEASE.md) is separate.

[Examples](examples/) · [Compiler guide](docs/FORM-COMPILER.md) · [Development kit](docs/FORM-PACKAGE.md) · [Lean reference](docs/LEAN-REFERENCE.md) · [Roadmap](docs/COMPLETION.md)
