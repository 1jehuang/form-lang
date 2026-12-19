<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/form-mark-dark.png">
  <img src="assets/form-mark.png" alt="Form's nested Platonic solids" width="152">
</picture>

# Form

**Write low-level code. Prove what it does and what it costs.**

[Quickstart](#quickstart) · [Download](https://github.com/1jehuang/form-lang/releases/tag/v0.4.0) · [Language](docs/FORM-LANGUAGE.md) · [Compiler](docs/FORM-COMPILER.md) · [Proofs](docs/FORM-MATH.md) · [Form Kernel](#run-linux-programs-in-form-kernel) · [Website](https://jcode.sh/form-lang)

</div>

Form is an experimental, [source-available](#license) systems language. You write programs and mathematical proofs in the same `.form` file. The compiler checks the proofs and erases them before emitting code. Much of the [library](FormLang/) consists of proofs alone.

## Design principles

A function should tell its callers what it does and how much work it takes for each input and starting state. Our goal is to catch an unnecessary copy as reliably as a wrong answer.

### Make cost part of the contract

Can you take a snapshot of a workspace without copying a single page? In Form’s [memory model](FormLang/MemoryIsa.form), one page-table entry covers the workspace. The [snapshot](FormLang/Snapshot.form) marks it read-only and flushes the translation cache (TLB). **Four instructions, zero pages copied.** The proof covers taking the snapshot, not the cost of later writes.

### Prove what work is unavoidable

Suppose the entry must change and the TLB holds its old value. Every correct program in this model needs a write to change the entry and a flush to clear the stale translation. How close does the snapshot get to each minimum?

| Resource | [Exact cost](FormLang/Snapshot.form) | [Lower bound](FormLang/SnapshotBound.form) |
| :--- | ---: | ---: |
| Instructions | 4 | 2 |
| Cache lines touched | 1 | 1 |
| Loads | 0 | 0 |
| Page-table writes | 1 | 1 |
| TLB flushes | 1 | 1 |

The two extra instructions set up the address and value. When the registers already hold both, a [second implementation](FormLang/SnapshotClients.form#L95-L172) skips setup and reaches **all five lower bounds** with just a store and a flush. These are [modeled operations](docs/FORM-MATH.md#snapshot-cost), not CPU cycles.

### Use proofs as abstractions

You choose the registers, memory accesses and branches. Form [doesn’t run an optimizer](docs/FORM-COMPILER.md) over them. A [caller](FormLang/SnapshotCaller.form) can reason about one snapshot instead of four instructions. The proof preserves the cost without adding a wrapper.

For example, a [loop](FormLang/SnapshotClients.form#L60-L93) checks twice whether the entry is zero. The first iteration changes it from zero to one. The second sees the new value and skips the work. Two iterations cost exactly one snapshot in this model.

### Tie proofs to the implementation

**Form 0.4.0 requires a linked proof for executable input by default.** An unrelated theorem won’t do. A proof can inspect the normalized source (`@source`), Form instructions (`@image`) or RISC-V payload bytes (`@payload`) [from the current build](docs/FORM-COMPILER.md#image-reflection). The [quickstart](#quickstart) shows how swapping two operands preserves the answer but breaks a proof about the instruction.

### State what you still trust

The [snapshot model](docs/FORM-MATH.md#snapshot-cost) charges nothing for testing a condition. On a real processor, checking whether the registers are ready might cost more than the two instructions you save. That’s why the [assumptions travel with the proof](docs/FORM-MATH.md#transfer-a-cost-claim). A safety guarantee shouldn’t depend on a timing estimate.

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

The [register copy proof](FormLang/ReflectedCopy.form#L5-L30) goes further: it connects the source, instructions and payload from one build to a model of execution.

For [proof linkage](docs/FORM-KIT.md#what-form-accepts), use a checked result equation, a whole-image proof or a strict [architecture 2 contract](docs/FORM-LANGUAGE.md#checking-a-system-against-an-architecture). `@source` or `@payload` alone is not enough. `--unverified` never excuses a failed proof.

Before writing a default scalar RV64 executable or a direct x86-64 object, Form also [checks the emitted bytes](docs/FORM-HOST.md#checking-emitted-code) against the instructions it checked. This does not prove the compiler itself correct or cover external assembly and linking.

### What does a snapshot cost?

Check the [cost table](#prove-what-work-is-unavoidable) and the program that reaches the lower bound:

```sh
./form --check FormLang/SnapshotBound.form
./form --check FormLang/SnapshotClients.form
```

Look for `snap_rival_exact` and `snap_rival_tight`. Together they show that the shorter version meets the bound when the registers are ready. The [counterexamples](FormLang/SnapshotClients.form#L17-L28) show why neither the write nor the flush suffices on its own.

## What runs today

### Run Linux programs in Form Kernel

[Form Kernel](docs/RESIDENT.md#linux-applications) runs unmodified x86-64 Linux programs in a disposable VM. Build it from the **full checkout** with GNU binutils on Linux, using KVM or QEMU TCG. No Lean installation is needed.

```sh
scripts/kernel/build.sh form-kernel
.lake/serverless/form-kernel -- /usr/bin/echo hello
.lake/serverless/form-kernel --file /form ./form --tree /examples "$PWD/examples" -- /form --check /examples/image.form
```

The builder requires all 41 supervisor modules to [implement the same pinned architecture](docs/RESIDENT.md#what-the-builder-requires). Each of the 270 procedures needs both effect bounds and a checked computation model or result equation. For example, changing a page copy from 4,096 to 4,095 bytes can satisfy the same permissions but fails the model check, even after updating the source hash. Try `./form --check scripts/kernel/Pages.form` in the full checkout.

The second job runs Form itself in the guest. The [application tests](docs/RESIDENT.md#what-runs-and-what-is-checked) also run build tools and Jcode against a local scripted provider. Use trusted programs and public data only. The ABI is partial and this is not a production isolation boundary.

To check a [ported pair of systems proofs](docs/LEAN-REFERENCE.md#port-a-theorem-inventory) without Lean, run `./form --check FormLang/ResidentAgenda.form`.

### Native performance

The [edit-distance benchmark](experiments/levenshtein/README.md) compares native x86-64 implementations that count the edits needed to turn one string into another. A measurement tells you which version ran faster on that workload. It can’t tell you whether a faster version exists.

### Self-hosting

The [compiler and proof checker](bootstrap/) are written in Form. Rebuild on an executable filesystem with an empty `PATH`:

```sh
d=$(mktemp -d)
PATH='' ./form --bootstrap "$d/build"
PATH='' "$d/build/form3" --audit
```

Bootstrap compares three generations byte for byte. The audit checks every top-level `FormLang/*.form` and its imports. Allow several minutes. Neither needs Lean, Python or a system compiler. To start without `form`, use [Linux](docs/FORM-COLD.md) or [bare RV64](docs/FORM-BARE.md).

## What remains open

The kernel’s source checks stop at a return or loop boundary and trust 26 raw interfaces in `Entry.form`. A separate [Lean proof](FormLang/Machine/FullImage.lean#L89-L110) connects accepted supervisor images to a model CPU. It covers runs of arbitrary length if every step meets the stack depth and memory access conditions. It doesn’t establish every syscall guarantee or isolation on physical hardware.

[Release certification](docs/RUNTIME-RELEASE.md) goes beyond an ordinary build. It requires proof of correctness, memory safety and optimality for the exact bytes under a reviewed contract. Only a toy copy task has passed. No Form instruction set or physical CPU is approved for production certification.

## Contributing

See [Contributing](CONTRIBUTING.md) for the checks to run and what to include in a pull request. Please [report security concerns privately](SECURITY.md).

## License

Form is source-available under the [FormLang Community License 1.0](LICENSE). Evaluation, learning, research, development and testing outside production are permitted regardless of valuation. Production use has eligibility requirements, including a US$200 million valuation threshold that also applies to controlling parents. See the license for the full terms.

[Examples](examples/) · [CLI and kit](docs/FORM-HOST.md) · [Lean reference](docs/LEAN-REFERENCE.md) · [Form Kernel](docs/RESIDENT.md) · [Paired demo](docs/SERVERLESS.md) · [Roadmap](docs/COMPLETION.md)
