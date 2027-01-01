# Linux x86-64 CLI, self-hosting and development kit

Use a trusted, stable checkout or unpacked kit. `form` is a static Linux
executable for x86-64 CPUs with multibyte NOP support (`0F 1F /0`).
Normal builds need no compiler cache, external checker or `PATH`
tools. Compiling never runs the user's program. Run `./form --help` for syntax.

## Declaration diagnostics

Direct CLI checks and builds can report the start of a failing `def` or
`theorem`, including in an imported sibling:

```text
lib/Numbers.form:17: declaration two unknown term name
  def two : Nat := succ one
```

The line number is one-based, counts CRLF as one break and points to the
header even when a continuation fails. For unknown names, the second line
shows up to 160 bytes of the normalized term job, not a guessed token or
column. This may include expanded syntax. The resolver records positions
from the input snapshot. The host matches expanded row offsets in actual
term-job order, without reopening files or changing the checked frame.
Generated declarations without a matching source row, sealed snapshots and
architecture obligation jobs can omit locations. Run
`python3 scripts/test-form-diagnostics.py` to exercise rejection with an
empty `PATH`.

### Fresh checks and the local cache

A plain `./form --check` on a declaration library can reuse a successful
report in `.form-cache/` under the working directory. Executable programs,
named contracts and architecture checks do not use a cached verdict. A
library hit requires the same host file identity
and byte-for-byte equality of the resolved source closure. This detects
stale imports, **not** a deliberately edited report. Treat the cache like
local build output. To avoid using an existing cache, start in a fresh
private directory and pass absolute paths to the trusted compiler and root:

```sh
root=$PWD
work=$(mktemp -d)
(cd "$work" && PATH='' "$root/form" --check "$root/FormLang/PrimeFetchA.form")
```

Ordinary compilation, `--cost`, `--proof-frame` and `--audit` do not use a
cached verdict. See the [cache controls](../scripts/test-form-cache.py).

### Compare two hosts

From a stable checkout, point the [benchmark](../scripts/bench-proof-host.py)
at a **trusted** older executable. Both compilers read the same sources:

```sh
python3 -IB scripts/bench-proof-host.py --baseline /path/to/previous/form
```

The default runs three pairs per root, alternating order, with an empty
`PATH` and a fresh working directory per process. It compares the complete
reports and `--proof-frame` bytes before reporting median user + system CPU
seconds. Pass specific `.form` roots to change the sample, or `--check` to
compare just the reports. The OS file cache is not flushed.

On an Intel Core Ultra X9 388H, the [Linux slot change](FORM-PROCESS.md#emitting-a-module)
reduced the sum of medians for the 11 default roots from **20.2240 to
13.2349 CPU seconds (34.6% less)**. This used the host from `7c1a77e0f`
as baseline and the host and sources from `5c2696b34` for the comparison.
All 66 runs matched their respective reports and frames. This is a sample
measurement, not an audit duration, a speed guarantee or a proof of equivalence.

## Language version and release

Row `015` of `bootstrap/host.txt` defines `./form --version`:

```text
Form 0.8.0 (Linux x86-64 host, RV64 development compiler and x86-64 SysV objects)
```

Form 0.8.0 changes the ordinary build from RV64 ELF to verified Form ISA.
For the former target pass `--kind elf`. Use `--kind rows` for intermediate
instructions, not a verified program. It also requires [explicit external contracts](FORM-LANGUAGE.md#external-contracts-v2)
for raw entries in `architecture 2`. It keeps 0.7.0's `--model`,
`--assembly-set` and mandatory v2 peer checks.
The checkout accepts [bounded program contracts](FORM-LANGUAGE.md#set-one-budget-for-different-paths)
and reports the file, line and declaration for errors in ordinary source,
including imports. It retains 0.6.0's [cross-procedure work reports](#system-work)
and [checked kernel work bounds](MACHINE-PROOFS.md#linked-work-evidence).
The version identifies the development kit, not a certification of the
kernel, host or real hardware. Pin the compiler independently.

Use the compiler and `bootstrap/` from one revision. For a clean start use
[cold sources](FORM-COLD.md). The combined self-host bundle limit is now
622,592 cells, without changing individual module or user program limits.
The saved ISA ends by 7,622,592, below the relocated path at 7,640,000.
Starting from the previous 598,016-cell host, first rebuild just the
transport change. For example, in the new checkout with the previous
compiler and sources at `d6f70246e`:

```sh
set -eu
d=$(mktemp -d)
git archive d6f70246e form bootstrap | tar -xf - -C "$d"
cp bootstrap/linux.form bootstrap/rebuild.form "$d/bootstrap/"
sed -i 's/7600000/7640000/g' "$d/bootstrap/driver.form"
(cd "$d" && ./form --rebuild ./intermediate)
"$d/intermediate" --rebuild "$d/current" --reference form
cmp "$d/current" form
```

The 0.7.0 compiler also reads only 32,999 resource bytes. To reach
`d6f70246e` from that version, use the same intermediate procedure with
`v0.7.0` as the archive and the transport modules at `d6f70246e`, skipping
the path relocation. From 0.5.0, first rebuild at `b9bfcfdf`, then rebuild
0.6.0 and 0.7.0 in order.

The kit's `REVISION` is a separate manifest digest. Before 1.0, bump minor for
new features or incompatible grammar, proof or ABI changes and patch for
compatible fixes. Never replace released bytes.

From a trusted, clean checkout of the reviewed commit, run
`scripts/test-native-kit.py --dist NEW_DIRECTORY` under a stable private
parent for the destination. Only after two archives match does it retain
`form-0.8.0-linux-x86_64.tar.gz` and `SHA256SUMS`. In that directory,
`sha256sum -c SHA256SUMS` checks integrity, not authenticity.

## Choose an output

| Command | Result |
| --- | --- |
| `./form --cost FormLang/ResultLoop.form` | Check proofs and print [work without execution](#inspect-work-without-running-a-program). |
| `./form --check examples/add.form` | Check the named contract against the compiled bytes without writing an image. |
| `./form examples/add.form add.bin` | Verified Form ISA, four little-endian u64 fields per instruction. Same as `--kind form`. |
| `./form --build examples/add.form add.zip` | Certify the compiled bytes with the selected proof. Requires the [pinned seed](RUNTIME-RELEASE.md#from-source-to-certificate). |
| `./form --check --kind rows examples/image.form` | Check individual component claims without writing a file. |
| `./form --filter FormLang/DiagramRender.form examples/mermaid/tiny.mmd` | Write checked raw bytes to stdout (full checkout). See [byte filters](#checked-byte-filters). |
| `./form --kind elf examples/double.form double.elf` | Bare-metal RV64 ELF, not a Linux program. |
| `./form --kind rows examples/double.form double.bin` | Intermediate Form ISA records, not a program receipt. |
| `./form --kind serialized examples/double.form double.ser` | Serialized Sys statement. |
| `./form --kind opencl FormLang/GpuExample.form group.cl` | [GPU kernel](FORM-GPU.md) with checked phase transitions and OpenCL C byte replay. `--check --kind opencl` checks without publishing. |
| `./form --assembly scripts/kernel/Pages.form Pages.s` | Emit x86-64 SysV assembly after checking the module and its architecture (full checkout). |
| `./form --proof-frame scripts/kernel/Pages.form Pages.bin` | Export the checked term actions for independent replay, not an executable (full checkout). |
| `./form --rebuild form.next --reference form` | Rebuild the Linux host and require byte equality before replacing `form.next`. |

For register and Sys programs the ordinary build, `--kind form` and `--check`
require a [named contract](FORM-LANGUAGE.md#name-a-form-isa-contract) or an
axiom-free [full-state proof](FORM-LANGUAGE.md#executable-semantics) about
this build's instructions. An affine result or image equality suffices for
some [component checks](FORM-LANGUAGE.md#component-checks), not a program.
The filename extension of the output never selects a target. Declaration
libraries need no implementation link.

[Architecture checks](FORM-LANGUAGE.md#checking-a-system-against-an-architecture)
run automatically on `system implements Model` for `--check`, `--proof-frame`,
`--cost`, `--model`, `--assembly` and `--assembly-set`. Version 2 checks every
listed module, including unqueried siblings. A builder can also require the
profile digest (`pin`) and exact module order. For an ordinary v2 profile use
`./form --check --architecture "2:$pin A B" A.form`. With a `contract` footer
use `./form --check --architecture "2:$pin:$key A B" A.form` instead.
The [kernel builder](RESIDENT.md#what-the-builder-requires) requires both
digests: updating source hashes cannot approve a new specification. A missing
marker, stale import or downgrade to v1 stops the build. The
[kit example](FORM-KIT.md#require-an-architecture-check) shows how a changed
load fails even after its source and profile hashes are updated.

For component development, append `--unverified` to allow unlinked input for
one invocation. This cannot admit a program or a source contract. In an
explicit ELF build it also opts out of the RV64 translation check below.
Plain systems and `architecture 1` require the flag. For v1 use
an unprefixed digest if pinning. The option cannot accompany a `2:` pin,
weaken v2, bypass supplied proofs or remove the declaration requirement
for `--check`. It is unavailable for `--build`, `--port`, `--rebuild`,
`--bare-request`, `--cost`, `--model`, `--assembly-set` and control modes. Bare requests only transport input,
and bare execution has no opt-out. Internal trusted modules in `--rebuild`
are an exception to ordinary admission.

Version 2 requires both effect bounds plus a `flow` or
`result` model for every regular procedure. Put raw interfaces in separate
modules with explicit `trust NAME ARITY assume PRE READ WRITE RETURN FAIL`
declarations and required laws. On success the checker lists the assumptions
of the whole profile separately from proved terms. `--model` sends them to
stderr and `--cost` prints only the work ledger. A checked assumption is not
proof that the raw instructions implement it.

Use `--reference FILE` on ordinary builds for the same whole-file check.
A successful build **can replace an output**. For fresh-only exports and
bootstrap use new paths. See [self-hosting and audit](#reproduce-a-checkout),
[bare requests](FORM-BARE.md) and [certification](RUNTIME-RELEASE.md).

## Inspect work without running a program

```sh
./form --cost FormLang/ResultSum.form
./form --cost FormLang/ResultBranch.form
./form --cost FormLang/ResultLoop.form
./form --cost --kind elf FormLang/ResultLoop.form
./form --cost --object leaf --return 6 --homes 6:rax,7:r10 FormLang/ProgramLeaf.form
./form --cost --object leaf --return 6 --homes stack FormLang/ProgramLeaf.form
```

The compiler **checks the link first** and analyzes the resulting control
flow without executing the guest. Give no output filename, `--reference`
or `--unverified`. With no target option (or `--kind form` for row code)
the report describes the lowered Form ISA. For the countdown it includes:

```text
n = input.r0
  instructions=7+8*n loads=0 stores=0 branches=2+3*n flushes=0 read_bytes=0 write_bytes=0
```

Here `n` is an unsigned input word. The expressions are mathematical
counts, not wrapping machine products. For example, 3 yields 31 Form
instructions and 11 branches. The [optional price proof](../FormLang/ProgramLoopCost.form)
checks this cost for every input. The [result-only program](../FormLang/ResultLoop.form)
proves termination and the final state without specifying the bill.

**How to read a report**

* `rows`, scalar registers and vector groups describe the static image.
  A successful visit charges one instruction. Tests and jumps also charge
  a branch. A vector memory operation transfers four words (32 bytes).
  Byte counts are access widths, not distinct addresses or cache lines.
  Memory sites list the addressing register and unit at each static PC,
  not a promise that the site is reached.
* `exact` is a fixed count. A single split can yield two counts, guarded
  by an input or the value of a register **at the test** (`r3@pc5`).
  A loop with one repeating arm can yield a base plus a cost for each
  return to the test. Only recognized countdowns substitute the input for
  that count. A formula in `k` does not by itself imply termination.
* For a forward graph with several decisions, bounds are per component.
  Different paths can attain different extrema and some paths may be
  infeasible. For more complex loops the report may infer **no finite
  bound**. Use the printed per-PC contributions and successor PCs: add
  `fixed` once and each row once per visit. The exit PC equals `rows`.
  These estimates concern successful paths. An image-link theorem alone
  is not a proof that any path reaches the exit.

**Native work** is separate. `--kind elf` covers validated scalar RV64
payloads including the final ECALL, not boot, trap handling or mixed RVV.
`--object` uses the x86-64 object decoder and the selected ABI and homes.
`text_bytes` counts the whole text; `executed_code_bytes` counts visited
instructions' lengths, including repeats. Native read/write bytes include
stack traffic. `stack_bytes` is the frame reservation, excluding the return
address. The stack traffic counts the RET read; spill traffic excludes fixed
ABI work and result moves. Simple paths for the leaf above illustrate this:

| Placement | Native instructions | Text bytes | Frame bytes | Stack bytes read / written | Spill bytes read / written |
| --- | ---: | ---: | ---: | ---: | ---: |
| `6:rax,7:r10` | 16 | 45 | 48 | 56 / 48 | 0 / 0 |
| `stack` | 38 | 81 | 216 | 32 / 232 | 16 / 16 |

### System work

In a full checkout, try:

```sh
./form --cost examples/flow/composed/Composed.form
```

```text
work count instructions=11+19*k local_frame_bytes=16 stack_bytes=64 repeat=2:next
```

This [example](../examples/flow/composed/Composed.form) has a 4-instruction
entry, 4-instruction test and 3-instruction return. Each choice of row 2's
`next` edge adds the call site (3), `bump` (11), the jump (1) and the next
test (4). The checked `composedPrice` theorem uses the charged runs of both
procedures. The report doesn't need that theorem or a price annotation.
`k` is a visit count, not an inferred function of the input. No termination
claim is implied.

* `work` summarizes **finite returning paths** in native x86-64 instructions.
  An interval includes both outcomes of every choice, even infeasible ones.
  `symbolic` means no numeric result, never zero. Inspect the rows: add the
  local charge, the callee's bill if present, then exactly one successor.
  Repeated calls count repeatedly. The total already includes callee work.
* `local_frame_bytes` is the actual aligned reservation. For system code
  `stack_bytes` bounds the simultaneous stack on a nested call chain, including
  the return address and saved RBP (16 bytes per activation). It is **not**
  the leaf-object field above. Sequential calls need only their maximum.
* Only a single-module plan includes the annotated source listing. Both
  `./form --cost A.form` and `./form --cost --architecture "2:$pin A B" A.form`
  check the entire v2 plan before reporting. Raw instruction effects are
  recorded, but work in the environment has no implicit price.
  See the [kernel invocation](RESIDENT.md#inspect-kernel-work).

The raw catalog has 27 distinct dispatch entries. Entry 26 is the
[returning UEFI bridge](XPS-WORKBENCH.md). The independent inventory
checks the GrantEntry and TenantEntry adapters against each other,
including import arities, before representing their identical interface
once. To check the catalog against current compiled sources, run
`python3 -B scripts/kernel/test_raw_footprint.py ./form`. This checks
raw text and interface commitments, not the behavior of arbitrary firmware.

To export the whole plan, create an empty directory `out` and run
`./form --assembly-set --architecture "2:$pin A B" A.form out`.
The explicit v2 pin is required. Expect `out/A.s` and `out/B.s` and a work
report on stdout. Files are created without replacement, not as one atomic
transaction. Discard the directory on failure.

`./form --model A.form` writes the same system work report **after** the
ordered assembly records. Read `assembly INDEX BYTES` through LF (decimal,
one-based module index), then exactly `BYTES` raw bytes as emitted by
`--assembly`. Do not split the payload on lines or skip an extra delimiter.
For programs instead, replace `--cost` with `--model` to include every PC
and its four hexadecimal image words after ` | `, even for compact summaries.
These are Form rows, not native opcodes, even with native costing options.

The report alone is not a certificate. It does not model cache misses,
speculation or elapsed time. See [the proof boundary](FORM-COMPILER.md#static-work-from-the-image)
and [checked machine transfer](MACHINE-PROOFS.md#costed-program-transfer).

## SysV leaf objects

`./form --object SYMBOL [--base WORD|arg3] [--return R[,S]] [--homes MAP|stack] [--reference FILE] SOURCE.form OUTPUT.o`
checks the source and emits an x86-64 ELF relocatable. An optional reference
must match the **entire object** before publication. Return values are virtual
registers, not argument positions. A single result can name any used register
and goes to RAX. A pair must name **distinct, used** registers from r0 through
r5, in order for RAX and RDX. With `--base arg3` the choices for a pair are
r0, r1, r3, r4 and r5. For example, r16 is valid alone but not in `--return 4,16`.
The compiler checks for mentions, not definite assignment. The caller must
ensure results are defined on every exit, provide valid code, stack and
memory, and account for native word sizes and alignment.

* No base option means zero. A decimal base is a 64-bit byte address loaded
  into the memory-base register. A word index `i` denotes address `base + 8*i`.
* `--base arg3` uses the caller's third SysV argument (RDX). After saving
  callee-saved registers it copies RDX to R15. Virtual r2 is unavailable
  even for writes or branch tests. RDX is not allocated as a temporary.
  This mode rejects more than eleven register homes rather than using the
  immediate-base stack ABI. A second result may still use RDX on return.
* Placement and ABI options do not change the Form ISA seen by `@image`.
  A checked row theorem is not a proof of the native lowering. The kernel
  builds also check the complete object against an independent reference.

**Control placement.** Without `--homes` the existing deterministic allocator
chooses the homes. With a map, each listed virtual register must occupy
the requested physical register; the allocator fills unlisted homes around
the pins. With `stack` the compiler must use the spill implementation even
if direct placement fits. For example, build the same two Form instructions
two ways:

```sh
./form --object leaf --return 6 --homes '6:rax,7:r10' FormLang/ProgramLeaf.form direct.o
./form --object leaf --return 6 --homes stack FormLang/ProgramLeaf.form spilled.o
```

Use a comma-separated list with no spaces: a canonical decimal index
(0–26, used by the program), a colon and one of `rax rcx rdx rbx rbp rsi
rdi r8 r9 r10 r11 r12`. Mentioned argument registers 0–5 keep their SysV
homes (`rdi rsi rdx rcx r8 r9`); a single non-argument result has home `rax`.
With `--base arg3` neither `rdx` nor `stack` is available. Duplicate,
conflicting, unused or impossible pins are errors, **not** hints to ignore
or a reason to switch to spills. The object checker compares decoded
placement with a separately retained request. This option is for direct
`--object` builds, not `--assembly`. See [the two actual bills](MACHINE-PROOFS.md#costed-program-transfer).

## Checking emitted code

A proof about Form instructions does not by itself cover the bytes a CPU
will fetch. After ordinary admission, the host checks two kinds of pending
binary **before** it can replace the destination:

* For `--kind elf`, [the scalar validator](../bootstrap/compile.form)
  reads the ISA used by the proof checker. It checks the pinned ELF header,
  entry and trap templates, load sizes, padding and the complete instruction
  stream through the final ECALL. It checks literal expansion, register
  operands and branch destinations using a new map of instruction offsets.
  Development builds with `--unverified` (including SIMD) skip this step.
* For direct `--object`, the driver saves the ISA and SysV options before
  allocation. [The object validator](../bootstrap/elf64.form) checks the
  resulting x86-64 instructions, register or spill locations, branch targets,
  return values, sections and symbol information against those inputs. It
  runs even with `--unverified`.

Missing component linkage (994), missing whole-program proof (999), RV64
disagreement (996) and x86-64 disagreement (998) are distinct failures.
In the checkout, run the admission and fault tests:

```sh
python3 scripts/test-verified-default.py
python3 scripts/test-source-contract.py
python3 scripts/test-form-diagnostics.py
python3 scripts/test-program.py
python3 scripts/test-program-bounds.py
python3 scripts/test-cost.py
python3 scripts/test-cost-native.py
python3 scripts/test-work.py
python3 scripts/kernel/test_work.py
python3 scripts/test-form-homes.py
python3 scripts/test-rv64-link.py
python3 scripts/test-x64-link.py
```

These are translation checks on individual outputs, not proofs that the
validators implement the ISA correctly. They rely on the compiler's snapshot,
the proof checker, the templates and the target ABI. They do not apply to
arbitrary external assembly and linking after `--assembly`, or to the separate
RV64 seed used for differential testing. The Form Kernel publisher separately
checks the [linked x86-64 code](MACHINE-PROOFS.md#native-linked-x86-64) with
Form and requires [whole-object execution proofs](MACHINE-PROOFS.md#native-scalar-sysv-objects)
and [RV64 payload proofs](MACHINE-PROOFS.md#native-scalar-rv64) for four
scalar leaves. It also checks [costed transfer examples](MACHINE-PROOFS.md#costed-program-transfer).
None reinstates missing source proofs for unverified inputs.

Separately, [Target.check](../FormLang/Machine/Target.lean) checks canonical
ISA rows against a scalar RV64 ELF or a named SysV object. On success,
`Target.sysv` relates word-level paths to modeled calls and returns for both
register and spill code. Recovering a path from an exit requires `Defined`,
including separation from the live caller frame. For SysV objects the
reference gate also regenerates and compares the complete file using
[ObjectGenerated](../FormLang/Machine/ObjectGenerated.lean), whose correctness
does not require assuming the decoder accepts. This does not establish
that the driver runs the Lean check. The [machine proofs](MACHINE-PROOFS.md)
also distinguish ordinary x86-64 sites in an admitted Multiboot kernel from arbitrary
raw assembly. [Supervisor.ordinary](../FormLang/Machine/Ordinary.lean)
compares outputs at an allowed site under size and state-matching premises.

## Evaluate a definition

`./form --eval FILE.form NAME` checks `FILE.form` and its imports as
`--check` does. If the module is accepted, it prints the normal form of
the definition `NAME` as an S-expression of constructors, for example
`(n0 (n0 (n1 nz)))`. It exits nonzero and prints no value if the module is
rejected, the name is unknown or opaque, or the result is not a
constructor tree, such as a lambda.

A stuck or non-literal result reports host 039. If the evaluator exhausts
a budget, it prints one stdout line, `eval: fuel`, `eval: stack`
(2499000-word continuation stack, reached for example by a 2^18-deep
unary literal) or `eval: heap` (heap still full after a collection), and
then fails with host 301 (budget exhausted, not a refutation).
Regression: `scripts/test-form-eval.py`.

The output is untrusted. Evaluation starts only after the verdict and
never feeds back into `--check`. Consumers such as QEMU replay compare it
independently. The checker's budgets are unchanged.

Strategy: a separate call-by-need machine in the kernel binary
([term.form](../bootstrap/term.form), labels `cv_*`) evaluates the checked
value of `NAME` with the kernel's beta, delta and iota rules. Arguments
are shared thunks, updated once forced. Constructor fields are strict, so
a data structure never holds a thunk that retains its older versions.
Each global's weak head normal form is computed once and cached.
Theorems stay opaque: an iota on one fails the evaluation. Records are
collected by a copying collector in two halves of the free kernel heap.
Readback builds plain application nodes and reuses each shared value's
readback. Native type arguments can themselves be applications, as in
`(some (List Nat) (nilL Nat))`. Only data constructors trigger iota reduction.
A lambda, a stuck recursor, an open term or running out of
memory or 40G steps fails without printing a value.

Observed on the binary trie fill from `RamOpsBin` (2^k stores), compared
with a Python reference model and, for k=6, 9 and 11, byte for byte with
the kernel rewriter's normal form (commit 16858616), by
`scripts/test-form-eval.py`: k=12 takes 2.5s, k=14 (16384 stores) takes
14.8s, including the 1.4s check. The kernel rewriter took 5.1s at k=11
and ran out of heap at k>=12. Time grows about 6x per two k because each
`rbZ` test costs O(address bits) unary steps. These timings are
measurements, not guarantees.

## Checked byte filters

`./form --filter MODULE.form INPUT` reads a file as bytes, including NULs and
trailing whitespace. It does not load input as Form source, run a program or
parse `--eval` text. The module and its imports must form a single declaration
job with the following interface (types shown without bodies):

```text
def filterMain : List Nat -> Option (List Nat)
def FilterSpec : List Nat -> Option (List Nat) -> Prop
theorem filter_sound (xs : List Nat) : FilterSpec xs (filterMain xs)
```

Use the native families `Nat` (`zero`, `succ`), `List` (`nilL`, `consL`) and
`Option` (`none`, `some`), in those constructor orders. The host resolves names
in the job and checks family and constructor identities, counts and signatures,
including the polymorphic arguments. The two definitions must be transparent.
The theorem must be opaque and must check at the universal type above, not just
on the current input. Axiom dependencies through imports count too.

1. [Proof framing](../bootstrap/proofs.form) appends the type checks, byte
   numerals, literal input, application and universal binding. After a complete
   verdict the [kernel](../bootstrap/term.form) normalizes the application to
   **propose** a result. The host decodes native constructors into a buffer.
2. The host quotes that buffer as `literal` (or quotes `none`), keeps the same
   module and input actions, clears the guest and runs the ordinary checker
   again. With `output = filterMain input` it checks both
   `forall (P : Option (List Nat) -> Prop), P output -> P literal` by the
   identity function and `FilterSpec input literal` from the theorem. The
   binding, equality and concrete proof must have empty axiom masks. Even a
   vacuous module specification cannot authorize a different buffer.
3. Only a checked `some` reaches the [driver's](../bootstrap/driver.form)
   stdout write, with no extra newline. `some []` succeeds with zero bytes.
   `none` reports `filter rejected input` and exits nonzero. File, ABI, type,
   non-octet and budget failures also stop before the write. Check exit status.

The caps are 16,384 input bytes and 65,536 output bytes. These are ceilings,
not guarantees: the generated declarations (268 in the final frame) and
actions share the ordinary limits below. `--unverified` is not available.
The author supplies the specification. Review it separately. The source and
byte mapping, checker, host binary, buffer handling and OS I/O are trusted.
This command is not a release verdict. See the [flowchart example](MERMAID.md)
and [ABI and corrupted-buffer tests](../scripts/test-form-filter.py).

## Limits and trust

[The driver](../bootstrap/driver.form) uses the module table at keys 407–463
in [host.txt](../bootstrap/host.txt). Slots 7–19 run in a resettable 128 MiB
guest arena without host commands. Trusted host slots from 20 can see both
arenas and invoke Linux. This is not a sandbox for untrusted tools.

[Compilation](../bootstrap/compile.form) resolves sibling imports, separates
the program from its proofs and checks declarations against the same build.
The root source and each imported module hold at most 131072 bytes and the
import closure at most 1048576 source bytes. Each overflow has its own error
(303 root, 304 module, 305 closure). Proof jobs, the module name trie, term
tokens and the term name trie have their own caps (errors 306-309, see
[closure capacity](FORM-KERNEL.md#closure-capacity)). The number of imports has no separate
limit. Architecture declarations and generated obligations share a 1 MiB
serialized frame including names and delimiters. Text grows upward and
names downward in scratch, so long proofs can use space formerly reserved
for names. The total frame and per-declaration checking limits are unchanged.
`host.txt` itself may hold 49999 bytes, copied to RAM[300000,350000)
including the zero sentinel, below the contract digests at 350000. See `scripts/test-form-reader.py`.
The [SIMD pass](../bootstrap/simd.form) finalizes rows and payload before
checking. [Proof framing](../bootstrap/proofs.form) supplies the ISA words,
normalized program and RV64 payload from offset `0x5000`. The parser expands
quotes into ordinary terms. Correct quotation, staging and output still
matter: the term checker works on that snapshot. The separate translation
checks above inspect pending bytes, not the file after installation.
The [ordinary command proof](M1-IO.md#ordinary-linux-command) links the
frozen core's source snapshot, mode-3 syscall history and installed ELF.
It does not cover the live driver's Form ISA admission or prove the host
correct. See the [publication assumptions](FORM-PROCESS.md#file-publication-and-reboot).

| Per check | Ordinary build, `--check`, audit root | Sealed toy proof |
| --- | ---: | ---: |
| Total source including imports | 1 MiB | 128 KiB |
| Term actions | 524288 | 131072 |
| Reduction fuel per declaration | 192000000 | 48000000 |

Other limits include 128 KiB per file, import depth 64, 1100000 words of expanded jobs
and 16384 explicit declarations. The live term parser and declaration
headers each allow up to 4096 levels or binders. They share the same
128 MiB guest arena and action limits as before. Stack or heap exhaustion also rejects.
A direct RV64 invocation defaults to the smaller frame. See the
[kernel contracts](FORM-KERNEL.md) and [file service](FORM-PROCESS.md).

## Reproduce a checkout

Use procfs, fork/exec and an executable filesystem. Choose a **new**
directory under a trusted parent. Retry under a fresh name after failure.

```sh
PATH='' ./form --bootstrap build
PATH='' ./build/form3 --audit
```

[Bootstrap](../bootstrap/bootstrap.form) needs only `form` and `bootstrap/`.
It checks the running host against `bootstrap/form.sha256` and all of
`form2` before executing it with an empty environment. `form3` must match
too. After backend or module changes use `--rebuild` without a reference
until successive hosts agree. The first may still use old code or slots.
`--rebuild OUT` also publishes `OUT.isa`: the exact module bundle
(`id`, word count, ISA words, ending with id 0 and the resource cells) that
the Linux backend translated. To check the shipped host from a checkout:

```sh
python3 scripts/check-linux-pin.py --host ./form bootstrap/linux.form
```

This rebuilds the host, compares module 17 in that file with the rows
pinned by `@image`, then checks the [actual machine code](FORM-PROCESS.md#checking-the-rebuilt-host)
of all modules. These maintainer checks are not prerequisites for using
the standalone kit.

When updating a reviewed, independently reproduced `form`, maintainers
write `sha256sum form > bootstrap/form.sha256` from the checkout root.
The bootstrap and certified publisher require that exact 71-byte record:
64 lowercase hex digits, two spaces, `form` and LF. A bare digest is not
valid. Do not regenerate the pin just to silence a mismatch. Check the
reviewed host and [release inputs](RUNTIME-RELEASE.md#registering-a-native-spec)
with `bash scripts/check-release.sh`.

[Target checks](../bootstrap/targets.form) derive assembler text from
`registers.form` and RV64 images from `native.form` and `pipeline.form`.
Historical `bootstrap/registers-seed.form`, `bootstrap/native.elf` and
`bootstrap/seed.elf` must match if present. Only initial ENOENT permits
omission. The internal RV64 interpreter starts **after boot**. No supplied
RV64 ELF runs.

| Target | Expected agreement |
| --- | --- |
| Assembler and RV64 | Pinned text and later assemblies agree. `native2.elf` and `native3.elf` match the generated compiler. `pipeline.elf` matches its pin. |
| Form ISA | `compiler2.bin` = `compiler3.bin`. The latter compiles `stage1.form` to `stage2.bin`, which compiles `stage1.ser` to an identical `stage3.bin`. First images have digest pins. |

[Audit](../bootstrap/audit.form) also needs `FormLang/`. It checks each
top-level `FormLang/*.form` with its own imports and a fresh checker, even
unreferenced roots. It requires all 100 mandatory entries at host keys
200–299. Resource 300 starts diagnostics, not another file. It rejects
invalid names, symlinks, unreadable entries, over 4096 roots or an incomplete
check. It is not recursive, a repository freeze or a Lean axiom audit.

To start **without the bundled binary**, use the [Linux](FORM-COLD.md) or
[bare RV64](FORM-BARE.md) monitor. Both trust the textual assembler seed and
monitor machine code shipped in the kit. Reproduction does not authenticate
the seed. The full checkout adds [reference tests](M1-IO.md#reproduce-from-the-checkout-root),
including `python3 scripts/check-linux-seed.py` to cross-build the Linux
host via RV64 in QEMU without executing the Linux seed.

## Follow a proof

- [BootBuild](../FormLang/BootBuild.form): `boot_ready` serializes
  [Stage1](FORM-COMPILER.md#stage1), compiles it and fetches instructions
  from **output memory**. The rebuilt compiler handles admitted Sys bytes,
  including itself. Source and binary runs agree in final state and five-part
  cost. An application evaluation transfers to emitted words. The converse
  needs [confinement](FORM-COMPILER.md#backward-simulation). This uses natural
  arithmetic, not arbitrary named programs or a promise of termination.
- [ELF execution](FORM-ELF.md): `ElfExec` transfers scalar execution to
  reloaded bytes under placement, arithmetic, capacity and synchronization
  assumptions. `SysRetire` connects validated text to retirement counts,
  not cycles. The [Lean cold machine](M1-IO.md#native-fixed-point) is separate.
- [Checker](FORM-KERNEL.md): `ram_kernel_linked` derives typing from a
  successful numeric trace and layout. An executable success bit is not
  that trace. [Linux emission and publication](FORM-PROCESS.md) are also
  conditional. No end-to-end guarantee covers the parser, implementation
  links, trusted sources, OS, filesystem and hardware together.
- [Cost proofs](FORM-MATH.md) and [distance bounds](LEVENSHTEIN-RELEASE.md)
  hold under their own models. [Certification](RUNTIME-RELEASE.md) is separate.
  The [Lean library](LEAN-REFERENCE.md) is not fully ported, and equivalence
  of the kernels is not proved.

## Package a development kit

For the exact **committed** tree, run
`scripts/package-form.sh form-linux-x86_64.tar.gz` in a checkout with Git,
a shell and standard file tools. The script stages blobs from one commit
and invokes that commit's native packager. For **local files including
edits**, use the two commands below. Inspect the manifest before the second.

```sh
PATH='' ./form --snapshot kit.sha256
PATH='' ./form --package kit.sha256 form-linux-x86_64.tar.gz
```

1. [The packager](../bootstrap/package.form) selects the top-level proof
   roots, installed host modules and closed inventory beginning at key 680.
   [FORM-KIT.md](FORM-KIT.md) becomes `README.md`. No `.lake`, Lean,
   Python, Git or external RV64 executables are included. Each sorted row
   is lowercase SHA-256, two spaces, relative ASCII path and LF. Supplied
   bytes are compared, never used to choose paths. A new manifest cannot
   override the sealed proof, comparator or registry pins. The packager
   checks every registered proof closure against the inventory, even for
   a spec not used in this build. The [native seal](../bootstrap/audit.form)
   also binds `FormLang/ModelIndex.form`, `FormLang/AccountSum.form` and
   each indexed source in import order. Removing one or substituting an
   unrelated valid proof fails even when making a new snapshot. The included
   `form` must match `/proc/self/exe` in full.
2. `KIT.sha256` contains the reviewed manifest. `REVISION` is its SHA-256
   plus LF. Neither file appears in the manifest. This identifies contents, not authorship.
   [The encoder](../bootstrap/tar.form) builds a USTAR archive under `form-linux-x86_64/`
   with zero uid, gid and time, mode 0755 for `form`, 0644 otherwise.
   Its single gzip member uses one fixed-Huffman DEFLATE block. At each
   byte, copy the longest run of 3–10 repeats of the preceding byte at
   distance one if possible, otherwise emit a literal. This rule spans
   record boundaries and the final padding. The reader rejects even a
   decompressible alternative encoding of the same bytes.
   Limits: 4096 entries, 99-byte full names, 6,400,000 bytes per hashed file,
   40 MiB of USTAR including headers and padding, 36 MiB of gzip
   including framing. Inputs must be nonempty regular files. The packager
   keeps the exact hashed octets in packed words within the same host RAM.
   The USTAR and gzip streams use separate 512 KiB windows. Crossing a
   window does not end a header, run or trailer.
3. [Readback](../bootstrap/untar.form) checks framing, CRC, the full expanded
   length, headers, padding and every payload byte against the retained inputs.
   Only the decoded bytes go to [the kit runner](../bootstrap/kitrun.form). It extracts into a
   private sibling. A private child checks the toy architecture guard and
   the typed `RApproval` for each other registered architecture and runtime
   setting. A type-correct policy module paired with the wrong architecture
   fails here. This checks policy bindings, not a certificate for a new
   candidate. The runner bootstraps, audits with `form3` and uses that same
   compiler to check the component `examples/mixed.form` and the named
   program `examples/add.form` with an empty environment. Child completion, modes and cleanup must pass
   before exclusive publication. This reader is not for arbitrary archives.

Use a trusted, executable output filesystem, procfs, fork/exec, open standard
descriptors, `/dev/null` and a working system RNG. The snapshot, archive and
bare exports use `RENAME_NOREPLACE` with no replacement fallback. Run
`python3 scripts/test-native-kit.py` for independent Git reconstruction,
byte-identical standalone republication and refusal controls. This is a
development distribution, not a certified runtime.
