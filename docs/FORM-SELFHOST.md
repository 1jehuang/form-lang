# What Form hosts itself

From a trusted checkout or the unpacked Linux x86-64 kit, choose a new
output directory. The commands below do not invoke a shell as a build
step, a system compiler, Python, Git, Lean or an external emulator.

```sh
PATH='' ./form --bootstrap build
PATH='' ./build/form3 --check FormLang/BootBuild.form
PATH='' ./build/form3 --check FormLang/ElfExec.form
PATH='' ./build/form3 --check FormLang/SysRetire.form
PATH='' ./build/form3 --audit
```

The first command reconstructs the Linux host from the Form sources and
resource table. It starts a byte-checked second generation, which produces
the third. It also checks the register assembler, two RV64 compiler images,
the textual compiler and the serialized Stage1 compiler. A changed pin or
a mismatched generation is a failure. The [host guide](FORM-HOST.md) lists
the exact comparisons and the Linux facilities required.

The audit checks each top-level Form library source with its own transitive
imports, without a proof cache. It requires the integration roots listed in
`bootstrap/host.txt`. A newly added root is checked even if it is not on that list.
Checking one module does not substitute for the audit. Rebuilding the
compiler itself needs only the trusted `form` and `bootstrap/`, not even
`FormLang/`. The library is required for checking proofs that import it.

## Reproduction record

For the toolchain at `0f6c24e`, the three Linux executables were identical
(1,315,104 bytes, SHA-256
`e64b4f83099ae1d15c814ab1e3629c57031d852477eeb257f4693c21b5048911`).
An independent RV64 build in QEMU produced those same bytes. The minimal
two-entry checkout also reproduced the host and target images with an
empty `PATH`. Its third-generation compiler emitted the kit's addition
example, then rejected a changed operand without replacing the prior ELF.

The standalone archive from `609e2a8` passed the same bootstrap, all 302
proof roots present in that archive, and byte-identical replay of the
[native toy certificate](FORM-RELEASE.md). These are observations for a
specific snapshot, not a fixed root count or a trust anchor.

At `4e94a54` the empty-PATH kit check passed all 311 roots and reproduced
the three hosts, target fixed points and certificate evidence. It rejected
an extra retirement in the live ADD proof without replacing the prior ELF.
The [scalar tests](FORM-RETIRE.md#independent-observations-and-negative-controls)
also compared both hosts' files and observed the two programs in QEMU.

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

### Additional native proofs

* [Costs, refinement, optimality and assumption ledgers](FORM-MATH.md),
  [resource bounds, competitive analysis and tradeoffs](FORM-RESOURCES.md).
* [Failure, budgets and ranked progress](FORM-PROGRESS.md) and
  [first-fault copy and return contracts](FORM-USERCOPY.md).
* [Term-heap compaction](FORM-TERM-HEAP.md) proves the graph properties,
  not machine correctness of the trusted checker.
* [Toy certificate](FORM-RELEASE.md) for the sole approved model. It does
  not authorize releasing a compiler, an OS or a real CPU profile.

## What remains external

The initial seed and its provenance, parser and kernel implementation,
Linux backend, OS, filesystem and hardware are trusted. Matching complete
files is an observation, not a proof of origin or soundness. The in-process
RV64 interpreter replays the bounded payload after boot. The independent
[Lean theorem](M1-FIXED-POINT.md) about two full modeled cold generations
remains a distinct result. The Form proof library is not a translation of
every Lean research module, nor are the two proof kernels proved equivalent.

Use `scripts/bootstrap.sh --check-reference` for independent QEMU and Lean
checks, or `python3 scripts/check-lean-free.py` for an external test of the
script-free kit. Git and Lake are required when explicitly requesting a
live Lean certificate. Those commands cannot silently substitute a native
certificate. See [publication and replay](RUNTIME-RELEASE.md).
