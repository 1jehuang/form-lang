# What Form hosts itself

From a trusted checkout or the unpacked Linux x86-64 kit, choose a new
output directory. The commands below do not invoke a shell as a build
step, a system compiler, Python, Git, Lean or an external emulator.

```sh
PATH='' ./form --bootstrap build
PATH='' ./build/form3 --check FormLang/BootBuild.form
PATH='' ./build/form3 --check FormLang/ElfExec.form
PATH='' ./build/form3 --check FormLang/SysRetire.form
PATH='' ./build/form3 --check FormLang/RamKernelLinked.form
PATH='' ./build/form3 --audit
```

The first command reconstructs the Linux host from the Form sources and
resource table. It starts a byte-checked second generation, which produces
the third. It also checks the register assembler, two RV64 compiler images,
the textual compiler and the serialized Stage1 compiler. A changed pin or
a mismatched generation is a failure. The [host guide](FORM-HOST.md) lists
the exact comparisons and the Linux facilities required. This installed
path derives the raw assembler and both historical RV64 images from source.
It can omit `bootstrap/registers-seed.form`, `bootstrap/native.elf` and
`bootstrap/seed.elf`. Each must match exactly if present. A symlink or read
failure does not count as an absent witness.

The audit checks each top-level Form library source with its own transitive
imports, without a proof cache. It requires the integration roots listed in
`bootstrap/host.txt`. A newly added root is checked even if it is not on that list.
Checking one module does not substitute for the audit. Rebuilding the
compiler itself needs only the trusted `form` and `bootstrap/`, not even
`FormLang/`. The library is required for checking proofs that import it.

## Starting without a Form executable

The [Linux cold start](FORM-COLD.md) runs a 1,240-byte monitor on the
compiler texts. The [bare RV64 start](FORM-BARE.md) uses a 2,084-byte
monitor and the same texts in RAM, without a guest OS or filesystem.
Neither takes an existing compiler executable or ELF template. **Both**
start with a trusted textual assembler: 1,831 instruction records in
`bootstrap/registers-seed.form`. The named source must reproduce that
text exactly. The monitors themselves are machine code, not Form.

The bare monitor can also run the newly built compiler in its Form ISA
representation to check or compile one application. An installed host can
prepare both memory inputs without external tools. Use fresh filenames:

```sh
PATH='' ./build/form3 --cold-input tools.bin
PATH='' ./build/form3 --bare-request --kind check FormLang/RamKernelLinked.form checker.bin
```

The second command exports the source and its imports, **not** a proof
verdict. To observe the target checking them in QEMU, run
`python3 scripts/test-cold-virt.py tools.bin --request checker.bin --timeout 1800`
in a checkout. The observer can also pack the texts independently.

For a [native development kit](FORM-PACKAGE.md), run
`PATH='' ./form --snapshot kit.sha256`. Review the sorted file names and
hashes, including any local changes, before running
`PATH='' ./form --package kit.sha256 form-linux-x86_64.tar.gz`.
Form reads its archive back, boots and audits the extracted snapshot in an
empty environment, then publishes to a **new** path only. This packages a
tested development tree, not a certified hardware release.

## Reproduction record

Observed at `c4ea851`, not assumed by the proofs:

* The cold inputs were 40 texts (315,598 bytes packed). Both monitors
  reconstructed the same 1,521,840-byte Linux host, SHA-256
  `394505da49ef2062fc79faa3a84e4aaabf779c80ba1c8b16d74162508d9e4a99`.
  The bare build also reproduced the 42,700-byte RV64 compiler. An
  independent RV64 compiler build in QEMU agreed on the Linux bytes.
* With the three historical witnesses removed and `PATH` empty, the
  installed host reproduced three identical generations, the target
  fixed points and the toy certificate evidence. All 522 native proof
  roots passed. The independent Lean check replayed 8,999 distinct explicit
  declarations (4,761 theorems) across 520 modules. It checked the 13
  non-term claims in two other modules separately.
* The bare target in QEMU checked all 670 declarations in the import
  closure of `RamKernelLinked.form` from a 345,049-byte application request.
  Eight smaller applications agreed with Linux. False affine, logic and
  term proofs, stale reflection, a missing import and an empty proof set
  failed without output.

At `5535f66` the 586-file standalone kit reproduced itself byte for byte
in an empty environment (6,353,911 bytes, SHA-256
`45d2abbe5c9fdf7f642324d6bfd66cf682518f7e26b6075d7eabe2fd26485dbf`).
These digests identify the tested files, not their origin or authority.

## What is proved by the Form terms

### A compiler builds the compiler that builds an application

In [BootBuild.form](../FormLang/BootBuild.form), `boot_ready` gives
`BootReady src dst (stage1 src dst)` for any two generated natural
addresses. This is a dependent eliminator: a client can use any predicate
of the **literal Stage1 statement** that follows from `BootRun`. Take the
predicate to be `BootRun src dst` itself to recover the direct statement.
The eliminator lets a client use a smaller projection without normalizing
the compiled program in every type. No axiom or special checker rule is
involved. Here is an importing client for the standard word addresses
2^20 and 2^21. Place it next to the imports in a private copy.

```text
import BootBuild
theorem client : forall (src : Count) (dst : Count), HostABI src dst -> BootReady src dst (stage1 src dst)
  by term fun (src : Count) (dst : Count) (abi : HostABI src dst) => boot_ready src dst (abi_src src dst abi) (abi_dst src dst abi)
```

1. Starting with arbitrary registers and memory, construct a serialized
   copy of the compiler, run the actual [Stage1 program](FORM-STAGE1.md)
   on it and obtain its assembled words at the output address. No input
   memory witness or `CompilerSpec` is an extra premise.
2. Use **that output memory** for instruction fetch. It implements a
   compiler for every wire statement, including itself. Its data state
   for a new build may differ from its instruction memory.
3. For every [admitted Sys payload](FORM-SYS.md) obtain one parse witness,
   serialization, size bounds, word ranges and input placement. Admission
   uses generated codes, the decimal threshold, nonzero bytes, a 128 KiB
   limit and a complete checked parse. These are Sys bytes, not the named
   register language, import reader or proof syntax.
4. The compiler's source evaluation and its rebuilt binary run use the
   same input, final state and five-component cost. A supplied application
   evaluation transfers to the emitted application words with its own cost.
   [Assembly confinement](FORM-BACKWARD.md) gives the reverse implication.
   Unrestricted assembly can jump past a block, as `BackwardEscape.form`
   demonstrates. No application termination is assumed or promised.

This is the [Form word machine](FORM-COMPILER.md), with unbounded natural
arithmetic. The checker rejected scratch changes to the compiler image,
output address, execution cost, serialization cursor, self-build memory,
Stage1 arguments and the assembly guard. Those observations test these
proof terms, not the impossibility of proving other statements.

### Scalar RV64 and bytes

[ElfExec.form](FORM-ELF-EXEC.md) derives a stopped trace reading the
[constructed ELF](FORM-ELF.md) and any successful consumer reload of that
image. It uses an evaluation, [placement and arithmetic safety](FORM-RV64.md),
initial synchronization, byte radix and payload capacity. The exact count
is retired instructions in the model, not hardware cycles. This is not a
proof of the Linux host, cold privileged boot, arbitrary RV64 extensions
or every numeric precondition of the real compiler compiling itself.
[HandoffReboot](FORM-HANDOFF.md) separates file observations and effects
from successful installation, readback and preservation on rejection.

[SysRetire](FORM-RETIRE.md) uses the accepted character stream and the
scanner's 64-bit threshold for this execution and its retirement count.
`ReflectedSys.form` additionally checks the real compiler's three
observations for a concrete ADD and constructs the placement and tally.

### Proof checking and host execution

* The [term kernel](FORM-KERNEL.md) and [rewrite rules](FORM-REWRITE.md)
  give typing and reduction contracts. The [RAM rules](FORM-RAM-KERNEL.md)
  and [linked result](FORM-RAM-LINK.md) derive typed rows and input
  consumption from a layout and a successful numeric block trace.
  `ram_kernel_linked` uses the [numeric rewrite paths](FORM-RAM-REWRITE.md),
  not a callback soundness assumption. See also [interning](FORM-RAM-INTERN.md),
  [heap compaction](FORM-TERM-HEAP.md) and [relocation](FORM-RAM-COLLECT.md).
  An executable reporting success is **not** enough to supply that trace.
* [Affine checking](FORM-AFFINE.md) covers wrapping LI/ADD operations,
  including aliasing. The unbounded interpretation needs sample-fit
  evidence. [Logic checking](FORM-LOGIC.md) proves soundness for decoded
  tactic traces, not parser correctness.
* [Linux lowering](FORM-LINUX.md) and [packed emission](FORM-EMIT-LINUX.md)
  relate admitted modules to a restricted trace under explicit arithmetic
  and memory conditions. They do not verify the entire emitter loop or
  native x86 execution. [File publication](FORM-FILES.md) proves read,
  staging and handoff properties under syscall and stable-path contracts.

### Library and release proofs

* [Costs, refinement, optimality and assumption ledgers](FORM-MATH.md),
  [resource bounds and tradeoffs](FORM-RESOURCES.md), [design](FORM-DESIGN.md)
  and [finite statistics](FORM-STATISTICS.md).
* [Failure and ranked progress](FORM-PROGRESS.md), [first-fault copy](FORM-USERCOPY.md),
  [tenancy](FORM-TENANCY.md) and [snapshot costs](FORM-SNAPSHOT.md).
* [Rolling-row distance](FORM-DISTANCE.md) and [nine-word materialization](FORM-NINE.md):
  36 queries and nine rounds are optimal under the stated fresh-binding
  protocol. These are not processor cycles.
* The only approved [native release profile](FORM-RELEASE.md) is
  `demo-copy/toy-v6/exact-scope` for bytes `01 00`. The [AVX2 review](FORM-VERTICAL.md)
  and [proposed policy](FORM-VPOLICY.md) prove `vpLeaf` against `Released`
  for a five-instruction, 17-byte leaf in a static model. The full reverse
  scanner-to-grammar argument is open. The proof neither registers the
  profile nor promises a hardware timing bound.

## What remains external

Trust the starting texts and monitor or installed executable, the loaded
memory and hardware, and, on Linux, the OS and filesystem. The parser and
the links from actual execution to the numeric proof histories are not
fully verified. Matching complete files does not prove consistency of the
calculus or provenance of the inputs. The in-process RV64 interpreter
replays a bounded payload after boot. The independent [Lean result](M1-FIXED-POINT.md)
about two modeled cold generations remains distinct. Not every Lean
research module has a Form counterpart, and the two kernels are not proved
equivalent.

Independent checks in the checkout, not development-kit dependencies:

* `python3 scripts/test-cold-sources.py` reconstructs the text witness
  and monitor encodings with independent tools.
* `python3 scripts/test-cold-virt.py --controls` tests bare construction,
  application results and rejection in QEMU.
* `python3 scripts/check-lean-free.py` tests a script-free installation.
  `python3 scripts/test-native-kit.py` compares a committed snapshot and
  its standalone republication, including refusal controls.
* `scripts/bootstrap.sh --check-reference` runs the QEMU and Lean checks.
  Explicit live Lean certification still needs Git and Lake and cannot
  silently substitute a native proof. See [publication and replay](RUNTIME-RELEASE.md).
