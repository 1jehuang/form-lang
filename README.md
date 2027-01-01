<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/form-mark-dark.png">
  <img src="assets/form-mark.png" alt="Form's nested Platonic solids" width="152">
</picture>

# Form

**Write low-level code. Prove what it does and what it costs.**

[Quickstart](#quickstart) · [Download](https://github.com/1jehuang/form-lang/releases/tag/v0.7.0) · [Language](docs/FORM-LANGUAGE.md) · [Compiler](docs/FORM-COMPILER.md) · [Proofs](docs/FORM-MATH.md) · [Form Kernel](#run-linux-programs-in-form-kernel) · [Updates](https://jcode.sh/form-lang/updates) · [Website](https://jcode.sh/form-lang)

</div>

Form is an experimental, [source-available](#license) systems language. You write programs and mathematical proofs in the same `.form` file. The compiler checks the proofs and erases them before emitting code. Much of the [library](FormLang/) consists of proofs alone.

[Form in practice](#pixel-addresses) is an offline visual guide. Trace a pixel in the Form mark, compare two x86-64 builds and explore three checked flowcharts.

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

**Form requires a linked proof for executable input by default.** An unrelated theorem won’t do. A proof can inspect the normalized source (`@source`), Form instructions (`@image`) or RISC-V payload bytes (`@payload`) [from the current build](docs/FORM-COMPILER.md#image-reflection). The [quickstart](#quickstart) shows how swapping two operands preserves the answer but breaks a proof about the instruction.

You can specify **the result without writing a price**. In
[ResultSum](FormLang/ResultSum.form), the proof says what the complete
state should be after `result = x + y`. Form uses the actual lowered
instructions for both the [proof](docs/FORM-LANGUAGE.md#executable-semantics)
and the [static work report](docs/FORM-HOST.md#inspect-work-without-running-a-program).
If the price is also a requirement, prove an [exact bill](FormLang/ProgramSum.form).
You can also set [one ceiling for different paths](docs/FORM-LANGUAGE.md#set-one-budget-for-different-paths).
Form derives the work from the actual program, including [repeated visits](FormLang/BoundLoop.form).
[Target costs](docs/MACHINE-PROOFS.md#costed-program-transfer)
are separate: the same two Form instructions can cost 16 or 38 x86-64
instructions depending on [register placement](docs/FORM-HOST.md#sysv-leaf-objects).

### State what you still trust

In this checkout, ordinary Form dependencies work as before. A checked
system rejects a raw entry without an [explicit contract](docs/FORM-LANGUAGE.md#external-contracts-v2).
For example, if a memory cell holds `10` and the kernel clock returns under
its no-write contract, [Form proves](scripts/kernel/EntryContract.form) that
the cell still holds `10`. The clock following that contract remains a
reported assumption, not a proof about the hardware.

The [snapshot model](docs/FORM-MATH.md#snapshot-cost) charges nothing for testing a condition. On a real processor, checking whether the registers are ready might cost more than the two instructions you save. That’s why the [assumptions travel with the proof](docs/FORM-MATH.md#transfer-a-cost-claim). A safety guarantee shouldn’t depend on a timing estimate.

## What's supported

Use the **same `./form`** to check proofs, compile, and inspect work. Its
[sources](bootstrap/) rebuild the checked-in executable. The Linux kit
contains that compiler and the top-level `FormLang/*.form` library. Use the
full checkout for the [development kernel](#run-linux-programs-in-form-kernel),
its linked-code checks, and the [cross-procedure example](examples/flow/composed/).
The proof checker and the operating system are different things.

**[GPU kernels](docs/FORM-GPU.md)** use typed Form operations for lane
identity, shared tiles, barriers, subgroup and workgroup collectives, and
scoped atomics. Try `./form --kind opencl FormLang/GpuExample.form group.cl`
in this checkout. The compiler checks the shared-memory protocol and emitted
OpenCL source. Building that source for a device and launching it are separate.

The [fixed resident](docs/RESIDENT.md#fixed-resident-service) and
[paired demo](docs/SERVERLESS.md) are separate research targets, not other
editions of Form Kernel. `pilot/` and `experiments/` are not build inputs for
the compiler. Lean is frozen reference material, not a second language to
maintain. A library theorem is not a product guarantee unless the actual
build checks the connection described in its scope.

## Four levels, one release contract

These are ways of working with Form, not four mandatory compiler stages.

| Level | Purpose | What you can use today |
| --- | --- | --- |
| **3 · Integration** | Bring Form into an existing codebase incrementally. | Call [SysV leaf objects](docs/FORM-HOST.md#sysv-leaf-objects) from Rust or C. This is an ABI boundary, not a Rust frontend. |
| **2 · Native** | Write systems **and applications** in Form. Build abstractions by composing proofs, not by switching languages. | [System procedures, layouts and contracts](docs/FORM-LANGUAGE.md), registers and [Sys](docs/FORM-COMPILER.md#checked-sys). |
| **1 · Assembly** | Choose instructions directly, for a whole program or an inline block. | [Form ISA records](docs/FORM-COMPILER.md#checked-sys), [assembly notation in the frozen reference](FormLang/Asm.lean) and target-specific `machine` code with explicit trust boundaries. |
| **0 · Super** | Search for better implementations of a specification. | [Search experiments](experiments/levenshtein/). GPU-accelerated superoptimization is a design goal, not a required or trusted compiler pass. |

**A runtime certificate concerns the final bytes, not how they were written.** Every spec requires [a proof that those bytes implement its architecture](docs/RUNTIME-RELEASE.md#architecture-correspondence). On each enabled input, execution must be possible and every completed execution must meet the specified transition. This applies to artifacts from any repository, including foreign code and in-scope adapters.

Native and Assembly face the same [additional gates](docs/RUNTIME-RELEASE.md#review-obligations): exact specification scope, functional correctness, memory safety, boundary and resource accounting, Pareto optimality, zero-cost safety and, when required, minimum modeled runtime. A search result or a benchmark cannot replace a proof.

An ordinary build checks its source proofs. **Certified publication also requires an approved spec and a proof about the actual bytes.** A release spec fixes the task, allowed environments, competitors and costs. This checkout’s [registry](config/runtime-policies.json) covers seven exact images under six specs: the toy copy, [wrapping addition in either operand order and doubling](docs/RUNTIME-RELEASE.md#one-add-two-surfaces), an [RV64 copy payload](FormLang/ReleaseCopy.form), and [inline and callable AVX2 updates](docs/LEVENSHTEIN-RELEASE.md). These are component certificates, not approvals of a processor or an entire application.

## Quickstart


On **Linux x86-64**, the compiler runs directly from the development kit or a trusted checkout. You don’t need Lean, Python or a system compiler to check your first proof.

**Development kit:** Download the [Form 0.7.0 archive](https://github.com/1jehuang/form-lang/releases/download/v0.7.0/form-0.7.0-linux-x86_64.tar.gz) and [SHA256SUMS](https://github.com/1jehuang/form-lang/releases/download/v0.7.0/SHA256SUMS) into a fresh directory. Verify the checksum before unpacking:

```sh
sha256sum -c SHA256SUMS && tar -xzf form-0.7.0-linux-x86_64.tar.gz
cd form-linux-x86_64
./form --version
```

**Full checkout:** The repository can advance beyond the 0.7.0 kit. Use the compiler and bootstrap files from the same revision. Use this repository to build Form Kernel and verify the linked images. From its root, run `sha256sum -c bootstrap/form.sha256` and `./form --version`. Checksums detect changed files, not who published them. See [release scope and reproducibility](docs/FORM-HOST.md#language-version-and-release).

The examples below use the **0.8.0 checkout**. With the 0.7.0 kit, follow
its included `README.md` instead. The default output and proof requirements
have changed.

### Build a verified Form program

Here is the complete [examples/add.form](examples/add.form):

```text
implements "form-isa/add-u64/v1"
registers x y sum
sum = x + y
```

```sh
./form --check examples/add.form
./form examples/add.form add.bin
```

The second command writes one 32-byte Form ISA record, not a Linux or
RV64 executable. Both commands check a registered proof against those exact
bytes. Replace `x + y` with `x + x` and the result is wrong. Repeat the assignment and
the result is right but the price is wrong. Both edits fail and a failed
build leaves the previous output in place.

For a program outside the registry, [ProgramSum](FormLang/ProgramSum.form)
shows how to supply a full-state specification and a proof about the actual
instructions. [ResultSum](FormLang/ResultSum.form) lets Form derive the
price. [Program admission](docs/FORM-LANGUAGE.md) cannot be disabled with
`--unverified`. The component checks below establish narrower claims.

### Inspect the work before running the program

```sh
./form --model FormLang/ResultSum.form
./form --check FormLang/AccountSum.form
./form --cost FormLang/ResultLoop.form
./form --cost --object leaf --return 6 --homes 6:rax,7:r10 FormLang/ProgramLeaf.form
./form --cost --object leaf --return 6 --homes stack FormLang/ProgramLeaf.form
```

The first command shows one Form instruction and the four words that encode
it. [AccountSum](FormLang/AccountSum.form) proves the result for every input
and derives the bill and register uses from that same instruction. Change
`x + y` to `x + x`: it still costs one instruction but fails the result proof.

For a countdown from input `n`, [ResultLoop](FormLang/ResultLoop.form) costs **7 + 8n instructions and 2 + 3n branches**. Neither `ResultSum` nor
`ResultLoop` needs a handwritten resource contract. The [optional exact-price
proof](FormLang/ProgramLoopCost.form) checks that formula for every input.
The two object reports include ABI work and stack traffic. Counts describe
successful paths, not elapsed time. For more complex control flow Form can
show ranges or per-row costs instead of claiming a finite bound.

### Check a component proof

Here’s a program and a proof about it:

```text
registers x y result
result = x + y

theorem sum : out2 = in0 + in1 by affine
```

Form numbers registers from zero. `in0` and `in1` are the initial values of `x` and `y`. `out2` is the final value of `result`. The `affine` checker proves that the emitted Form instruction puts the sum in `result` for **every pair of 64-bit inputs**, including wraparound.

The [full example](examples/image.form) adds a second theorem, `exact_row`, that specifies the instruction down to the order of its operands. Check both proofs without installing anything or writing a binary:

```sh
./form --check --kind rows examples/image.form
```

### Do the proofs change the binary?

Build a **bare-metal RV64** executable, then remove both proofs. The plain source would be rejected by default. For this comparison alone, `--unverified` allows the missing proof link and skips the RV64 translation check. `--reference` requires the two files to match byte for byte.

```sh
work=$(mktemp -d)
./form --kind elf examples/image.form "$work/sum.elf"
printf 'registers x y result\nresult = x + y\n' > "$work/plain.form"
./form --kind elf --unverified --reference "$work/sum.elf" "$work/plain.form" "$work/plain.elf"
```

The files are identical. The proofs add no runtime code.

### What if the answer is right but the instruction is wrong?

Swap the operands and rebuild:

```sh
sed 's/result = x + y/result = y + x/' examples/image.form > "$work/swapped.form"
./form --kind elf "$work/swapped.form" "$work/sum.elf"
```

The build fails. In the checkout the error includes the source path and line:

```text
checked sum by affine
…/swapped.form:15: declaration exact_row failed type checking
```

Addition commutes, so `sum` still holds. But `exact_row` compares the expected instruction with `@image` from **this build**. The operands changed places, so the proof fails and Form leaves the original `sum.elf` untouched.

The [register copy proof](FormLang/ReflectedCopy.form#L5-L30) goes further: it connects the source, instructions and payload from one build to a model of execution.

A checked result equation or a whole-image equality can link a [component](docs/FORM-KIT.md#what-form-accepts) to its source. Neither proves whole-program behavior. Systems use [architecture 2 contracts](docs/FORM-LANGUAGE.md#checking-a-system-against-an-architecture). `--unverified` never excuses a failed proof.

Before writing a checked scalar RV64 ELF or a direct x86-64 object, Form also [checks the emitted bytes](docs/FORM-HOST.md#checking-emitted-code) against the instructions it checked. This does not prove the compiler itself correct or cover external assembly and linking.

### Does writing assembly change the release requirements?

No. Here the entire assembly program is one record: opcode 1, destination 2, inputs 0 and 1. It emits exactly the same 32 bytes as the register example:

```sh
d=$(mktemp -d)
printf 'A 1 1 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n' > "$d/add.form"
./form --kind rows examples/image.form "$d/native.bin"
./form --kind rows "$d/add.form" "$d/assembly.bin"
cmp "$d/native.bin" "$d/assembly.bin"
./form --check FormLang/SysRelease.form
```

The last command checks the [Form proof](FormLang/SysRelease.form): portable Sys and assembly can produce the same set of releasable artifacts under the same translation and contract. In the [worked ADD model](docs/RUNTIME-RELEASE.md#one-add-two-surfaces), either operand order is optimal and needs a proof for its own bytes. **Doing the same addition twice is correct but fails the model’s optimality test**: it takes an extra instruction and twice the space.

To certify both programs, run the following in the same shell. The ZIPs match because they certify the same bytes.

```sh
PATH='' ./form --build examples/image.form "$d/sum.zip" \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
PATH='' ./form --publish "$d/assembly.bin" "$d/replay.zip" \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
cmp "$d/sum.zip" "$d/replay.zip"
```

Run [the release checks](docs/RUNTIME-RELEASE.md#reproduce-the-release-checks) with `bash scripts/check-release.sh`. The native checker refuses altered bytes, a weaker theorem or a mismatched runtime requirement before replacing the output.

### What does a snapshot cost?

Check the [cost table](#prove-what-work-is-unavoidable) and the program that reaches the lower bound:

```sh
./form --check FormLang/SnapshotBound.form
./form --check FormLang/SnapshotClients.form
```

Look for `snap_rival_exact` and `snap_rival_tight`. Together they show that the shorter version meets the bound when the registers are ready. The [counterexamples](FormLang/SnapshotClients.form#L17-L28) show why neither the write nor the flush suffices on its own.

## What runs today

### Pixel addresses

[![A magnified stroke in the Form mark. At pixel (407, 239), the first byte is at 371,200 + 3 × 407 = 372,421. The next two bytes are at 372,422 and 372,423.](assets/form-in-practice.png)](docs/FORM-IN-PRACTICE.html)

[Offset24.form](FormLang/Offset24.form) computes the address of a pixel in a packed RGB row. Its proof checks the actual instructions for every input, with 64-bit wraparound. The caller checks bounds before reading memory.

Open [Form in practice](docs/FORM-IN-PRACTICE.html) in a browser from the full checkout. Pick a pixel, then change the last operand. At column 407 the new address is 407 bytes too early. At column zero the answer is unchanged, but Form still rejects the build because the proof must hold for every column.

### Render a Mermaid flowchart to checked SVG

From the full checkout on Linux x86-64:

```sh
./form --filter FormLang/DiagramRender.form examples/mermaid/retry.mmd > retry.svg
```

![Form rendering of the retry loop](examples/mermaid/retry.svg)

[Form](FormLang/DiagramRender.form) parses the flowchart, selects the first
minimum among legible ranked proposals and writes SVG. If none qualifies,
it uses a fallback proved to meet the same legibility rules. The host rechecks
the exact bytes before printing. For Retry and Build, separate proofs rule out
a better score even outside the ranked search. No browser, Python or external
layout engine is needed. See the [supported subset and proof boundary](docs/MERMAID.md), the
[layout objective and search limits](docs/DIAGRAM-LAYOUT.md) and the separate
[JSON-to-Mermaid generator](docs/MERMAID.md#generate-mermaid-text-from-json).

### Run Linux programs in Form Kernel

[Form Kernel](docs/RESIDENT.md#linux-applications) runs unmodified x86-64 Linux programs in a disposable VM. Build it from the **full checkout** with GNU binutils on Linux, using KVM or QEMU TCG. No Lean installation is needed.

```sh
scripts/kernel/build.sh form-kernel
.lake/serverless/form-kernel -- /usr/bin/echo hello
.lake/serverless/form-kernel --file /form ./form --tree /examples "$PWD/examples" -- /form --check --kind rows /examples/image.form
```

The builder requires every supervisor module to [implement the same pinned architecture](docs/RESIDENT.md#what-the-builder-requires). Each ordinary procedure needs both effect bounds and a checked computation model or result equation. For example, changing a page copy from 4,096 to 4,095 bytes can satisfy the same permissions but fails the model check, even after updating the source hash. Try `./form --check scripts/kernel/Pages.form` in the full checkout.

For ordinary x86-64 system code, the compiler uses the same [instruction
recipes](docs/FORM-COMPILER.md#from-a-system-statement-to-a-work-graph) to
choose the assembly operations, check the behavior of each statement and
charge its instructions. The build checks the [linked x86 instructions](docs/RESIDENT.md#verify-the-linked-supervisor)
against that choice and the declared effects. It publishes the
[work report](docs/RESIDENT.md#inspect-kernel-work) and the corresponding
instruction map as `.lake/serverless/form-kernel.work` and `form-kernel.model`.
For example, `nsLen` costs **22 + 12k** emitted instructions for `k` choices
of its repeat edge, with a 48-byte stack bound. The report includes calls
and both branch alternatives. Where a numeric bound isn't available it
prints the graph and says `symbolic`. It does not give a wall-clock time or
a single price for running the OS.

The second job runs Form itself in the guest. By default a job has one CPU, temporary storage and no external network. On KVM you can [bound tasks, use two CPUs, persist a private volume or grant individual TCP destinations](docs/RESIDENT.md#job-limits-and-grants). For example:

```sh
volume=$(mktemp -d)
.lake/serverless/form-kernel --kvm --tasks 4 --volume "$volume" -- /bin/sh -c 'echo retained > /persist/example'
.lake/serverless/form-kernel --kvm --volume "$volume" -- /usr/bin/cat /persist/example
```

To run a set of programs together, [boot a Linux userspace image](docs/RESIDENT.md#boot-a-linux-userspace-image) with `--initramfs`. The [nested desktop example](docs/RESIDENT.md#run-the-nested-jstack-desktop) runs Niri, Waybar and Foot, has Jcode build and run a Form program with a local scripted provider, and compares the guest screenshot with Linux.

Run `./browser/run` on Linux or press **Alt+W** on the [live Niri desktop](docs/NIRI-DESKTOP.md) to try the experimental [Form Browser](browser/README.md). The HTML, CSS, layout, painting and local script interpreter are written in Form. `./browser/run --snapshot page.png` renders the same start page without a display.

With ordinary unpaired file bindings, `/dev/console` reads the stdin snapshot and writes to stdout. With `--initramfs`, only guest root can open it for I/O. Reads return EOF and writes go to stderr. `--report` merges both streams.

See the [Arch bootstrap instructions](docs/RESIDENT.md#boot-and-check-the-arch-bootstrap) and [application limits](docs/RESIDENT.md#what-runs-and-what-is-checked). Use trusted programs and public data only. This is not a production isolation boundary.

The same build publishes [Form OS](scripts/kernel/fip/README.md). Its native application model is a group of checked Form-isolated processes (FIP) inside the guest. Programs transfer ownership of buffers, not arbitrary pointers. Applications that need the Linux ABI stay in separate address spaces. This is a development runtime, not a desktop image or a hostile-tenant boundary.

```sh
os=.lake/serverless/form-os
"$os" list
printf 'hello 42\n' | "$os" upper mask          # HELLO ##
printf '++?\n' | "$os" call counter             # 122
"$os" linux -- /usr/bin/echo ordinary          # ordinary
```

The separate [tenant stream monitor](scripts/kernel/tenant/README.md) requires independent endpoints and a trusted parent. It is not an execution sandbox.

The [Jcode sandbox runbook](scripts/sandbox/README.md) describes a disabled single-account KVM candidate, its offline release tests and stopped-volume recovery. It is not a production qualification.

The [Linux syscall policy](docs/LINUX-SYSCALLS.md) lists the supported x86-64 routes and important limits. Form Kernel is not a Linux replacement. The kernel checks the exact set and the refusal path. Running ordinary Linux binaries does not mean every flag, device or operating-system service is implemented. Unless denied by a per-thread syscall filter, unlisted numbers return `-ENOSYS`.

The [fixed serial service](docs/RESIDENT.md#reproduce) and [paired demo](docs/SERVERLESS.md) are separate kernels. Run `./form --check --kind rows FormLang/KernelReset.form` to prove in Form that their [reset loop](docs/FORM-MATH.md#reset-a-range-of-words) clears exactly the requested words in `5 + 5n` Form instructions. Lean independently checks the [emitted Form instructions](docs/LEAN-REFERENCE.md#kernel-programs-and-their-proofs) against behavioral contracts, and each complete x86 object must match its reference. To check a [ported pair of systems proofs](docs/LEAN-REFERENCE.md#port-a-theorem-inventory) without Lean, run `./form --check FormLang/ResidentAgenda.form`.

### Try an interactive desktop or EFI boot

Run as an ordinary user in a graphical session on a prepared x86-64 Arch
host with KVM. Both commands open a **guest** window. Neither installs an
OS, uses an existing home directory as guest input or changes the boot menu.

```sh
# After scripts/kernel/build.sh form-kernel, on the Jstack desktop test host:
python3 -B scripts/kernel/niri_desktop.py

# Separate KVM/OVMF guest. Builds and checks a fresh supervisor first:
python3 -B scripts/xps/arch_console.py --run
```

* [Live Niri](docs/NIRI-DESKTOP.md) runs Waybar and Foot. Try `nano note`,
  `form --check --kind rows /double.form` or `lynx` for local HTML. **Alt+Enter** opens
  another terminal, **Alt+J** opens Jcode and **Alt+B** opens help.
  The default session is temporary.
  With a [private `--volume`](docs/NIRI-DESKTOP.md#optional-private-workspace),
  type `save` to checkpoint files and Git history under `/persist`.
  The host can use OpenGL to display the guest's software-rendered frames.
  [Playback and page import](docs/NIRI-DESKTOP.md#optional-page-import-and-audio)
  require explicit grants. `--audio` enables playback only. `--https` lets
  **Ctrl+Alt+H** import one page through a separate guest, not a general
  network connection. It cannot be combined with `--volume`.
* [EFI Arch console](docs/XPS-ARCH.md) starts from firmware. Click **Start
  guest** and wait for the warning. **T** runs a preflight and returns to
  firmware after a keypress. Restart the guest for a fresh prompt. To boot,
  press **R** then **Enter**. **Esc** cancels. Try `niri-desk` for Niri and
  Foot (**F12** returns to text), `desk` for a single terminal or
  `form --check --kind rows /demo.form` for Form. Even Git commits here are temporary.

These windows open test shells. A [separate KVM test](docs/FORM-LOGIN.md)
runs an interactive PAM session at the guest's existing UID and GID.
Stock Arch `login` still fails when it tries to clear supplementary groups.

For a separate [file-backed Btrfs project](docs/XPS-STORAGE.md), run
`python3 -B scripts/xps/btrfs_session.py --new "$HOME/form-notes"` with a
new directory. At `form>` only `exit` publishes a generation, not `sync`.
Omit `--new` to reopen it. This is not a Niri volume or the installed root.

[Form Workbench](docs/XPS-WORKBENCH.md) builds a returning x64 UEFI
application without installing it. It exercises firmware processors,
video readback and read-only NVMe. [Form Native](docs/XPS-NATIVE.md)
leaves firmware services for a RAM console on its own stack. Isolated VM
tests cover PS/2 mouse and keyboard input, direct NVMe reads and file-captured HDA output.
The [Linux compatibility comparison](docs/XPS-LINUX.md) runs separately.
None of these qualify the kernel for installation on a laptop.

### Native performance

The [edit-distance benchmark](experiments/levenshtein/README.md) compares native x86-64 implementations that count the edits needed to turn one string into another. A measurement tells you which version ran faster on that workload. It can’t tell you whether a faster version exists.

### Self-hosting

The [compiler and proof checker](bootstrap/) are written in Form. Rebuild on an executable filesystem with an empty `PATH`:

```sh
d=$(mktemp -d)
PATH='' ./form --bootstrap "$d/build"
PATH='' "$d/build/form3" --audit
```

Bootstrap compares three generations byte for byte. The audit checks every top-level `FormLang/*.form` and its imports. Allow time for a full library replay. Neither needs Lean, Python or a system compiler. The native build checks its Form proofs. The remaining Lean sources are frozen legacy being ported, and no new Lean is accepted (`scripts/check-lean-frozen.py`). To start without `form`, use [Linux](docs/FORM-COLD.md) or [bare RV64](docs/FORM-BARE.md).

## What remains open

The [linked-image proofs](docs/MACHINE-PROOFS.md#linked-work-evidence) show
how the [Form encoder](FormLang/SystemEncoder.form) generates the ordinary
instructions from the recipe choices and linked operand data. Raw machine
blocks still supply their own bytes. This is **not** synthesis of the kernel
from a single OS specification.
For example, the [two-run proof](FormLang/SystemLowImage.form) shows that
changing hidden bytes cannot affect public execution under a guarded access
policy and explicit raw-code and interrupt contracts. It does not prove the
kernel’s page tables and devices enforce those contracts.

[Form’s execution model](FormLang/SystemAccount.form) relates register use,
byte traffic, live space and dependency charges to the same finite history,
including faults. This is not a proof that every loop terminates. The kernel's
source checks still trust raw interfaces in `Entry.form`. Their instructions
are accounted for, but permissions, device behavior, interrupts and work
performed by the environment need explicit inputs. A [settled total](FormLang/SystemSettlement.form)
requires proof that no dependency was cut off.

A separate, frozen [Lean proof](FormLang/Machine/FullImage.lean#L89-L110) connects accepted supervisor images to a model CPU. It covers runs of arbitrary length if every step meets the stack depth and memory access conditions. It doesn’t establish every syscall guarantee or isolation on physical hardware.

[Release certification](docs/RUNTIME-RELEASE.md) applies only within each listed spec. The [kernel reset proof](docs/RUNTIME-RELEASE.md#what-the-kernel-reset-proof-covers) covers a 288-byte image, including every reachable store and a minimum number of single-word writes when all target words start nonzero. This is a component proof, not release approval. Neither the whole kernel nor the compiler has passed all release gates, and instruction counts are not hardware timings.

## Contributing

See [Contributing](CONTRIBUTING.md) for the checks to run and what to include in a pull request. Please [report security concerns privately](SECURITY.md).

## License

Form is source-available under the [FormLang Community License 1.0](LICENSE). Evaluation, learning, research, development and testing outside production are permitted regardless of valuation. Production use has eligibility requirements, including a US$200 million valuation threshold that also applies to controlling parents. See the license for the full terms.

[Examples](examples/) · [CLI and kit](docs/FORM-HOST.md) · [Legacy Lean (frozen)](docs/LEAN-REFERENCE.md) · [Form Kernel](docs/RESIDENT.md) · [Paired demo](docs/SERVERLESS.md) · [Roadmap](docs/COMPLETION.md)
