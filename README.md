<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/form-mark-dark.png">
  <img src="assets/form-mark.png" alt="Form's nested Platonic solids" width="152">
</picture>

# form-lang

**Prove what code does and what it costs.**

Form is a self-hosted systems language. Proofs can inspect the [RISC-V bytes](docs/FORM-ELF.md#checked-sys-add) the compiler emits.

[Language](docs/FORM-LANGUAGE.md) · [Compiler](docs/FORM-COMPILER.md) · [Proofs](docs/FORM-HOST.md#follow-a-proof) · [Design goals](https://jcode.sh/form-lang)

</div>

## Quickstart

From a trusted checkout on **Linux x86-64**, build a **bare-metal RV64** image. No installation required.

```sh
work=$(mktemp -d)
cp examples/image.form "$work/sum.form"
./form "$work/sum.form" "$work/sum.elf"
```

[The example](examples/image.form) computes `result = x + y`. Its `sum` theorem proves the answer for every pair of 64-bit inputs, including wraparound. `exact_row` also checks operand order in the emitted instruction.

Swap the operands and rebuild against the same output:

```sh
sed 's/result = x + y/result = y + x/' "$work/sum.form" > "$work/swapped.form"
./form "$work/swapped.form" "$work/sum.elf"
```

Expect a failed build:

```text
checked sum by affine
declaration exact_row failed type checking
```

The answer stayed the same, but the instruction changed. Form leaves the original `sum.elf` untouched.

## What does a snapshot cost?

In Form’s [memory model](docs/FORM-MATH.md#snapshot-cost), one page-table entry covers a workspace. Mark it read-only and flush the translation cache (TLB). **No pages are copied.**

| Resource | [Exact cost](FormLang/Snapshot.form) | [Lower bound](FormLang/SnapshotBound.form) |
| :--- | ---: | ---: |
| Instructions | 4 | 2 |
| Cache lines touched | 1 | 1 |
| Loads | 0 | 0 |
| Page-table writes | 1 | 1 |
| TLB flushes | 1 | 1 |

If the entry must change and the TLB holds its old value, every correct implementation in this model needs a write and a flush. The other two instructions set up the address and value. These are not CPU cycles.

Check the bound with `./form --check FormLang/SnapshotBound.form`.

## Self-hosting

The [compiler and proof checker](bootstrap/) are written in Form. Rebuild on an executable filesystem with an empty `PATH`:

```sh
d=$(mktemp -d)
PATH='' ./form --bootstrap "$d/build"
PATH='' "$d/build/form3" --audit
```

Bootstrap compares three generations byte for byte. The audit checks every top-level `FormLang/*.form` and its imports. Allow several minutes. Neither needs Lean, Python or a system compiler. To start without `form`, use [Linux](docs/FORM-COLD.md) or [bare RV64](docs/FORM-BARE.md).

Form is experimental and [source-available](LICENSE). Builds check the proofs you supply. [Release certification](docs/RUNTIME-RELEASE.md) is separate.

[Examples](examples/) · [CLI and kit](docs/FORM-HOST.md) · [Lean reference](docs/LEAN-REFERENCE.md) · [Kernel demos](docs/SERVERLESS.md) · [Roadmap](docs/COMPLETION.md)
