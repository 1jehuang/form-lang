<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/form-mark-dark.png">
  <img src="assets/form-mark.png" alt="Form's nested Platonic solids" width="152">
</picture>

# Form

**Write low-level code. Prove what it does and what it costs.**

[Download](https://github.com/1jehuang/form-lang/releases/tag/v0.4.0) · [Language](docs/FORM-LANGUAGE.md) · [Compiler](docs/FORM-COMPILER.md) · [Proofs](docs/FORM-MATH.md) · [Form Kernel](docs/RESIDENT.md#linux-applications) · [Design goals](https://jcode.sh/form-lang)

</div>

Form is an experimental, [source-available](#license) systems programming language for writing low-level code and mathematical proofs together. Our goal is software that is correct by construction and as fast as the hardware allows.

**In Form, the abstraction is a proof.** You choose the registers, memory accesses and branches. Once you prove that [four instructions implement a snapshot](#what-does-a-snapshot-cost) in a memory model, you can reason about snapshots instead of registers. That abstraction adds no instructions to the program.

**Form 0.4.0 requires a proof linked to executable input by default.** A theorem can refer directly to the normalized source (`@source`), Form instructions (`@image`) and RISC-V payload bytes (`@payload`) [from the current build](docs/FORM-COMPILER.md#image-reflection). Change the code, and Form checks the proof against the new code. If the proof no longer holds, the build fails.

The compiler’s main job is to check the mathematics. Most `.form` files in the [library](FormLang/) contain only definitions and proofs, with no binary to emit. When you do build an executable, Form translates your code without an optimization pass and erases the proofs.

## Quickstart

On **Linux x86-64**, the compiler runs directly from the development kit or a trusted checkout. You don’t need Lean, Python or a system compiler to check your first proof.

**Development kit:** Download the [Form 0.4.0 archive](https://github.com/1jehuang/form-lang/releases/download/v0.4.0/form-0.4.0-linux-x86_64.tar.gz) and [SHA256SUMS](https://github.com/1jehuang/form-lang/releases/download/v0.4.0/SHA256SUMS) into a fresh directory. Verify the checksum before unpacking:

```sh
sha256sum -c SHA256SUMS && tar -xzf form-0.4.0-linux-x86_64.tar.gz
cd form-linux-x86_64
./form --version
```

**Full checkout:** For Form Kernel and the Lean reference proofs, use this repository instead. From its root, run `sha256sum -c bootstrap/form.sha256` and `./form --version`. Checksums detect changed files, not who published them. See [release scope and reproducibility](docs/FORM-HOST.md#language-version-and-release).

### Check a proof

Here’s a program and a proof about it:

```text
registers x y result
result = x + y

theorem sum : out2 = in0 + in1 by affine
```

Form numbers registers from zero. `in0` and `in1` are the initial values of `x` and `y`. `out2` is the final value of `result`. The `affine` checker proves that the emitted Form instruction puts the sum in `result` for **every pair of 64-bit inputs**, including wraparound.

The [full example](examples/image.form) adds a second theorem, `exact_row`, that specifies the instruction down to the order of its operands. Check both proofs without installing anything or writing a binary:

```sh
./form --check examples/image.form
```

### Do the proofs change the binary?

Build a **bare-metal RV64** executable, then remove both proofs. The plain source would be rejected by default. For this comparison alone, `--unverified` allows the missing proof link and skips the RV64 translation check. `--reference` requires the two files to match byte for byte.

```sh
work=$(mktemp -d)
./form examples/image.form "$work/sum.elf"
printf 'registers x y result\nresult = x + y\n' > "$work/plain.form"
./form --unverified --reference "$work/sum.elf" "$work/plain.form" "$work/plain.elf"
```

The files are identical. The proofs add no runtime code.

### What if the answer is right but the instruction is wrong?

Swap the operands and rebuild:

```sh
sed 's/result = x + y/result = y + x/' examples/image.form > "$work/swapped.form"
./form "$work/swapped.form" "$work/sum.elf"
```

The build fails:

```text
checked sum by affine
declaration exact_row failed type checking
```

Addition commutes, so `sum` still holds. But `exact_row` compares the expected instruction with `@image` from **this build**. The operands changed places, so the proof fails and Form leaves the original `sum.elf` untouched.

The [register copy proof](FormLang/ReflectedCopy.form#L5-L22) connects all three representations to a mathematical model of execution. This prevents the code and the model from silently drifting apart: if you change the implementation but keep the same theorem, you must still prove that the new code satisfies it.

An unrelated theorem is not enough. Use a checked result equation, a whole-image proof or a strict [architecture 2 contract](docs/FORM-LANGUAGE.md#checking-a-system-against-an-architecture). See the [admission rules](docs/FORM-KIT.md#what-form-accepts). Each guarantee depends on what the theorem states and assumes.

Before writing a default scalar RV64 executable or a direct x86-64 object, Form also [checks the emitted bytes](docs/FORM-HOST.md#checking-emitted-code) against the instructions it checked. This does not prove the compiler itself correct or cover external assembly and linking.

## What does a snapshot cost?

Performance can be part of the specification. You can prove how much work an implementation does, then ask whether any correct implementation could do less.

In Form’s [memory model](FormLang/MemoryIsa.form), one page-table entry covers a workspace. The snapshot implementation sets up the address and value, marks the entry read-only and flushes the translation cache (TLB). **It copies no pages.**

Suppose the entry must change and the TLB holds its old value. Every correct implementation in this model needs at least one write and one flush. The table compares the implementation with the proven lower bounds for that case.

| Resource | [Exact cost](FormLang/Snapshot.form) | [Lower bound](FormLang/SnapshotBound.form) |
| :--- | ---: | ---: |
| Instructions | 4 | 2 |
| Cache lines touched | 1 | 1 |
| Loads | 0 | 0 |
| Page-table writes | 1 | 1 |
| TLB flushes | 1 | 1 |

Can we close the gap between four instructions and two? When the registers already hold the address and value, a [second implementation](FormLang/SnapshotClients.form#L95-L172) skips setup and reaches the **two-instruction minimum**. The model counts operations, not CPU cycles.

The [caller proof](FormLang/SnapshotCaller.form) treats the original four instructions as a single operation with the same cost. A [loop](FormLang/SnapshotClients.form#L62-L93) checks twice whether the entry is zero. Starting from zero, the first iteration sets the entry to one, so the second skips the work. The loop pays for exactly one snapshot.

```sh
./form --check FormLang/SnapshotBound.form
./form --check FormLang/SnapshotClients.form
```

## Run Linux programs in Form Kernel

[Form Kernel](docs/RESIDENT.md#linux-applications) runs unmodified x86-64 Linux programs in a disposable VM. Build it from the **full checkout** with GNU binutils on Linux, using KVM or QEMU TCG. No Lean installation is needed.

```sh
scripts/kernel/build.sh form-kernel
.lake/serverless/form-kernel -- /usr/bin/echo hello
.lake/serverless/form-kernel --file /form ./form --tree /examples "$PWD/examples" -- /form --check /examples/image.form
```

The builder requires all 41 supervisor modules to [implement the same pinned architecture](docs/RESIDENT.md#what-the-builder-requires). Each of the 270 procedures needs both effect bounds and a checked computation model or result equation. For example, changing a page copy from 4,096 to 4,095 bytes can satisfy the same permissions but fails the model check, even after updating the source hash. Try `./form --check scripts/kernel/Pages.form` in the full checkout.

This checks source behavior up to a return or loop boundary, not every syscall guarantee, termination or the emitted x86. The 26 raw machine interfaces in `Entry.form` remain trusted.

The second job runs Form itself in the guest. The [application tests](docs/RESIDENT.md#what-runs-and-what-is-checked) also run build tools and Jcode against a local scripted provider. Use trusted programs and public data only. The ABI is partial and this is not a production isolation boundary.

To check a [ported pair of systems proofs](docs/LEAN-REFERENCE.md#port-a-theorem-inventory) without Lean, run `./form --check FormLang/ResidentAgenda.form`.

## Self-hosting

The [compiler and proof checker](bootstrap/) are written in Form. Rebuild on an executable filesystem with an empty `PATH`:

```sh
d=$(mktemp -d)
PATH='' ./form --bootstrap "$d/build"
PATH='' "$d/build/form3" --audit
```

Bootstrap compares three generations byte for byte. The audit checks every top-level `FormLang/*.form` and its imports. Allow several minutes. Neither needs Lean, Python or a system compiler. To start without `form`, use [Linux](docs/FORM-COLD.md) or [bare RV64](docs/FORM-BARE.md).

## Contributing

See [Contributing](CONTRIBUTING.md) for the checks to run and what to include in a pull request. Please [report security concerns privately](SECURITY.md).

## License

Form is source-available under the [FormLang Community License 1.0](LICENSE). Evaluation, learning, research, development and testing outside production are permitted regardless of valuation. Production use has eligibility requirements, including a US$200 million valuation threshold that also applies to controlling parents. See the license for the full terms.

[Release certification](docs/RUNTIME-RELEASE.md) is separate from proof checking and licensing.

[Examples](examples/) · [CLI and kit](docs/FORM-HOST.md) · [Lean reference](docs/LEAN-REFERENCE.md) · [Form Kernel](docs/RESIDENT.md) · [Paired demo](docs/SERVERLESS.md) · [Roadmap](docs/COMPLETION.md)
