# Form development kit · Linux x86-64

Run from a trusted unpacked directory. The static compiler checks the proofs
in your source before emitting code. The host needs Linux x86-64 with
multibyte NOP support (`0F 1F /0`), but no installation, network, Lean,
Python or system compiler. Use fresh output names: successful builds
can replace files. Neither output format below runs as a Linux application.

```sh
./form --check examples/add.form
./form examples/add.form add.bin
./form FormLang/ProgramSum.form sum.bin --reference add.bin
./form --kind elf examples/double.form double.elf
```

The first two commands check the following source against the approved
one-ADD contract. The third proves a full-state specification, checks the
exact price and compares the two 32-byte Form ISA images. The last command
builds a bare-metal RV64 component, not a Form program certificate.

```text
implements "form-isa/add-u64/v1"
registers x y sum
sum = x + y
```

## What Form accepts

In Form 0.8.0, ordinary builds, `--kind form` and `--check` on register or
Sys programs require a named contract as above or a full-state proof as
below. A header belongs after the imports and before the program. The host
rechecks every local proof and selects a sealed proof using the actual
bytes. Wrong operands, a redundant second ADD, a stale registry or a
missing proof fail before output. No `--unverified` exception is available.
Libraries still require declarations and systems have their own contracts.

For components only, use `--check --kind rows examples/mixed.form` to check
individual claims, or `--kind rows examples/double.form double.bin` to
export the intermediate instructions. A component can use a narrower
proof such as an affine equation or an exact row comparison:

- For Sys or `registers`, prove the last instruction’s destination with
  `by affine`. With `--object --return`, prove every returned register
  and make sure the program writes at least one of them.
- For a full-state guarantee, use `Returns expected @image` (import
  `ProgramResult` first). This computes the price rather than asking you
  to supply one. For loops, `Finishes expected @image` (import `ProgramTotal`)
  lets you prove a finite run for each input without a visit bound. To cap
  instructions, loads, stores, branches and flushes separately, use
  `Within spec @image` (import `ProgramBudget` first).
  To guarantee an exact price, use `Satisfies spec @image` (import
  `Program`). In each case define the result or specification before the
  theorem, use the literal type with no earlier program quotes, and give
  an axiom-free proof. The compiler authenticates the interpreter.
- For the whole Form ISA image, follow `examples/image.form`. Use the first
  actual `@image` in a theorem of the literal shape
  `forall (P : I -> Prop), P expected -> P @image`, where `I` and `expected`
  name earlier globals. Do not use inference or transparent `let` aliases
  in that statement. The ordinary term kernel checks the proof. Neither
  `@source` nor `@payload` alone qualifies.
- For systems, use strict `architecture 2` as below. Explicitly trusted
  interfaces remain assumptions, not proved procedures.

Raw components without a qualifying proof, plain systems and architecture 1
systems need `--unverified`. Put it among the options or at the end of
one invocation. The compiler still checks every supplied proof.
For architecture 1 use an unprefixed digest. The option cannot relax
architecture 2 or accompany `--architecture '2:…'`.

There is no opt-out for `--build`, `--port`, `--rebuild`, `--bare-request`
or control modes. `--rebuild` handles trusted internal modules separately.
`--bare-request` only transports input. The bare compiler has no opt-out.
Before publishing a checked RV64 component, the host checks the complete
scalar ELF against its pinned wrapper and the ISA used by the proof checker.
This comparison is not required on the `--unverified` path (including SIMD).
For direct `--object` output the host checks x86-64 code and ABI metadata
against a saved copy of the ISA and call options, even with the opt-out.
These checks reject mismatches before replacing a file. They are not proofs
of the checkers, the CPU, or the assembler and linker used after `--assembly`.

## Compile a GPU kernel

```sh
./form --check --kind opencl FormLang/GpuExample.form
./form --kind opencl FormLang/GpuExample.form group.cl
./form --kind opencl FormLang/GpuTickets.form tickets.cl
```

No GPU is needed to compile. Put your own file next to `Gpu.form` with
`import Gpu` first, `def kernel : GpuKernel := ...` and
`theorem kernel_safe : GpuSafe kernel := decide`. See `GpuCore.form` for
the typed operations. Every lane follows the same finite control path.
`gpuPut` writes the lane's slot, `gpuBarrier` publishes a workgroup tile,
and `gpuGet` reads a published slot. Before overwriting a tile after reads,
insert another barrier. Removing the barrier in the example fails the proof.
The target checks the library identity, phase rules and exact output bytes,
not the driver or hardware. It rejects `--unverified`.

The output is OpenCL C 3.0, not a CPU executable. Supply the required
collective and atomic features. For these examples enqueue `form_gpu` with
zero offset and a positive multiple of 64 lanes in full 64-lane groups.
Use separate aligned buffers for a readable and a writable `uint` per lane
and one shared `atomic_uint` initialized before enqueue. Wait for completion
before reading back. See the [GPU guide](https://github.com/1jehuang/form-lang/blob/master/docs/FORM-GPU.md)
for the full launch contract, memory ordering and physical tests.

## What does this program cost?

Run these in the unpacked directory. They check the program and inspect
its lowered instructions without running it or creating an executable.

```sh
./form --cost FormLang/ResultSum.form
./form --cost FormLang/ResultBranch.form
./form --cost FormLang/ResultLoop.form
./form --cost --kind elf FormLang/ResultLoop.form
./form --cost --object leaf --return 6 --homes 6:rax,7:r10 FormLang/ProgramLeaf.form
./form --cost --object leaf --return 6 --homes stack FormLang/ProgramLeaf.form
```

The sum costs one Form instruction. The branch shows a separate count for
zero and nonzero inputs. The countdown costs `7+8*n` instructions and
`2+3*n` branches where `n` is the initial value of r0. None requires a
handwritten charge. To check a proof of that exact formula on all inputs,
run `./form --check FormLang/ProgramLoopCost.form`. The corresponding
fixed-price sum is `FormLang/ProgramSum.form`.

These are **successful path counts, not clock cycles**. Logical loads and
stores count words for vector transfers; byte counts show transfer widths.
Scalar RV64 counts include the final ECALL but not boot or trap handling.
The two x86-64 reports show 16 versus 38 instructions, including entry and
return. Some programs yield only bounds or equations in the number of
visits. A per-visit charge does not prove termination. For a checked system,
`--cost` now composes procedure work across calls (see the architecture
example below). Raw machine interfaces are unpriced. The report is not a
release certificate.

## Inspect the checked model

Use `--model` with the same flags as `--cost` to see the ledger and the
implementation it prices. Each Form `pc=` row ends with all four unsigned
64-bit image words in hexadecimal, in image order.

```sh
./form --model FormLang/ResultSum.form
./form --check FormLang/AccountSum.form
./form --check FormLang/ModelIndex.form
```

`AccountSum` applies `ProgramAccount` to the actual `@image`. For any
initial state, one step gives one successful instruction and no loads,
stores, branches or flushes. More generally, `paRun` computes a prefix
from the image, step budget and state. `paAccounted` proves exact prefix
accounting, including read and write totals, successful visits by register
and role, and peak live units for a supplied state measurement. A failing
attempt is separate. The budget is not a termination proof.

`ModelIndex` checks the program and system model libraries together, not a
running kernel. For linked system code, `sqFrom` and `sqAccounted` connect
execution, traffic, register use, live space and dependencies to one history.
The permission policy, external and interrupt behavior, dependency witnesses
and their prices are inputs. `sdBill` counts known work; inspect `sdCuts` for
unresolved dependencies. `sdCharge` requires a proof of zero cuts. In
`SystemSettlementLaws`, `sdDemoCharge` includes a child and a world event
(1 + 2 + 4 = 7). Settlement concerns the chosen prefix, not termination,
physical memory, device latency or processor cycles.

## Prove a work limit

```sh
./form --check FormLang/BoundLoop.form
./form --cost FormLang/BoundBranch.form
./form --kind form FormLang/BoundVector.form bounds.bin
```

`prReplayWithin` checks the full final state and all five limits for every
initial state. It counts visits, not rows: the four-row loop visits its
zero test twice and takes five instructions. Reducing `mk five` to `mk four`
in a copy of `BoundLoop.form` beside its imports fails at `boundCorrect`.
The diagnostic includes the source file and line. The branch example has
one cap for two paths. The vector example allows five instructions but
needs only four. A spare instruction cannot pay for a load. These are Form
ISA charges, not processor cycles. The work report is not itself a proof.

## Language version and release

Beside `form-0.8.0-linux-x86_64.tar.gz`, run `sha256sum -c SHA256SUMS`
before unpacking. This checks integrity, not authenticity. In the kit,
`./form --version` reports Form 0.8.0. Version 0.5.0 introduced indexed Church
data, result-driven inference and scoped `assumption` to the proof language.
The explicit third-argument memory base for x86-64 leaves is also available:

```sh
printf 'R 16 0\n' > Read.form
./form --object read_word --base arg3 --return 16 Read.form read_word.o --unverified
```

Here r0 is a word index. The caller must supply a valid readable arena as
its third SysV argument. Virtual r2 is reserved and this mode never spills.
No checked claim about the x86 instructions follows from this example.

The version identifies the language and toolchain, not a kernel or hardware
certification. Pin the compiler independently. `REVISION` identifies the
manifest. Before 1.0, new features and incompatible grammar, proof or ABI
changes bump the minor version. Compatible fixes bump the patch version.
Released bytes are never replaced.

## Compose indexed proofs

Save this as `Walk.form` and run `./form --check Walk.form`:

```text
inductive Walk (S : Type) : S -> S -> Type1 where
  | stay (i : S) : Walk S i i
  | step (i j k : S) (tail : Walk S j k) : Walk S i k
theorem stays {S : Type} {i : S} : Walk_valid S i i (Walk_stay S i) :=
  Walk_valid_stay S i
theorem once (S : Type) (i j : S) :
    Walk_valid S i j (Walk_step S i j j (Walk_stay S j)) :=
  Walk_valid_step S i j j (Walk_stay S j) stays
```

`stays` needs no arguments here. The expected validity proof for the tail
determines both `S` and `j`. Replace the final `stays` with `(@stays S i)`
to see why the state matters. These declarations generate no program code.

## Break one proof

Run `./form --check --kind rows examples/image.form`. In a copy, change `result = x + y`
to `result = y + x` and check it again. `sum` still holds for all 64-bit
inputs modulo 2^64. `exact_row` fails because it also checks operand order.

- `by affine` handles straight-line immediate loads and adds. `examples/mixed.form`
  also shows logical deduction and dependent functions.
- `import Name` loads definitions and term proofs from a sibling `Name.form`.
  Try `./form --check FormLang/Equality.form`. No proof cache is required.
- `./form --kind elf FormLang/ReflectedCopy.form copy.elf` checks the program (`@source`),
  instruction fields (`@image`) and 12 RV64 bytes (`@payload`, including
  ECALL). Two modeled retirements do not imply two hardware cycles.

## Check a kernel loop

Run `./form --check --kind rows FormLang/KernelReset.form`. The final line,
`checked reset_contract by term`, covers the nine emitted Form ISA rows.
For a natural starting word index `b` in r0 and word count `n` in r1, a run
exists. Every completed run zeros exactly `[b,b+n)`, preserves the other
words and registers outside r16..r19, and uses `5 + 5n` instructions, `n`
stores, `1 + 2n` branches, no loads and no flushes. The final test runs even
for `n = 0`. This is the non-wrapping Form model, not a native timing claim.

In a **copy** of the kit, replace both occurrences of `addN 5 (timesI n 5)`
in `FormLang/ResetCost.form` with `addN 4 (timesI n 5)` and rerun the command.
The program and row proofs have not changed, but `resetPrice` now fails.

## Require an architecture check

A read permission cannot tell a load from the wrong address. Since 0.2.0,
Form can require a model of the load as well. Save the next two blocks exactly,
using LF line endings and a final LF. First, `A.form`:

```text
system implements Model
proc fetch p
local y
y = call readSlot p
return y
end
proc readSlot p
local x
x = load64 p 0
return x
end

def W64 : Type1 := forall (X : Type),
  (X -> X -> X) -> (X -> X -> X) -> (X -> X -> X) ->
  (X -> X -> X) -> (X -> X -> X) -> (X -> X -> X) -> X -> X -> X

def ReadPlan (V R : Type1) (lit : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)
    (p : V) : R := read64 p (lit 0x0) (fun (word : V) => ret word)
```

Then `Model.form` beside it:

```text
architecture 2
module A 576241544dd70049c19023600dc7a5dbf3d6c8201ed9dca4c28e905c0258ae7d
proc fetch 1 r----/r---- readSlot
flow fetch : c1 x1 (fun (z : V) => ret z)
proc readSlot 1 r----/r----
flow readSlot ReadPlan
```

```sh
./form --assembly --architecture '2:5a1d5d31680a8ee158e96570001ee6d3402b9fab46aa62d6c0869150f0691e39 A' A.form A.s
```

To inspect work without executing the load, run:

```sh
./form --cost --architecture '2:5a1d5d31680a8ee158e96570001ee6d3402b9fab46aa62d6c0869150f0691e39 A' A.form
./form --model --architecture '2:5a1d5d31680a8ee158e96570001ee6d3402b9fab46aa62d6c0869150f0691e39 A' A.form
```

```console
work fetch instructions=20 local_frame_bytes=16 stack_bytes=64
row 0 instructions=4 next=1 ops=xQzU effects=pisw
row 1 instructions=3 call=readSlot next=2 ops=SCm effects=rcw
row 2 instructions=3 ops=kOy effects=rlt
work readSlot instructions=10 local_frame_bytes=16 stack_bytes=32
```

For systems, `--model` prefixes the ledger with the assembly. Read an
`assembly 1 N` header as module 1 followed by exactly N bytes of assembly.
Pair `ops=` and `effects=` character by character in execution order.
In `SCm`, the middle operation calls `readSlot` (effect `c`). Even raw
bodies show effects, but that does not price external work.

On a successful return, `fetch` spends 4 + 3 + 3 instructions locally
and 10 in `readSlot`. The total of 20 already includes the callee.
The peak stack includes both active frames, saved state and return addresses.
For branching or looping code, add the called work and follow one successor
per visit. Ranges are structural bounds, not necessarily attainable extrema.
These figures describe finite returning paths, not termination or elapsed time.

For a multi-module version 2 architecture, all declared peers must pass,
even when checking one module and even if a peer is unused. Use the same
ordered pin for `--cost` and `--model`. To emit the whole set at once, run
`./form --assembly-set --architecture "$pin" A.form out` with that explicit
pin and a fresh empty directory `out`. This checks the set before emitting
one assembly file per module and reports the work for the set.

Ordinary Form imports do not need a trust declaration. In version 2 each
catalogued raw entry needs its own `trust NAME ARITY assume PRE READ WRITE RETURN FAIL`
row in a separate machine module with at least one law. Bare `trust` is
rejected. For example, `trust kClock 0 assume ArchReady ArchNone ArchNone ArchAny ArchAny`
requires no precondition, permits no reads or writes of caller-visible data
and puts no restriction on either the return or failure word. `ArchAll`
allows all addresses and `ArchNever` rules out an outcome. Use `@Name`
to pass all entry arguments to a predicate first, for positive arity.
These are explicit assumptions, not proofs of the instructions or of
termination. `--check` lists them as `assume` lines, not `checked` terms.

A row's `call=` names the callee, not a second flat fee. `repeat=2:next`
means `k` counts selections of row 2's fallthrough edge. For `symbolic`, no
number is claimed; use the graph with the actual call and branch counts.
Raw instruction effects are explicit; the work they cause outside this
machine needs an environment model. These procedures use native x86-64
counts, not Form ISA instructions or clock cycles.

The builder pins the profile version, SHA-256 of `Model.form` and ordered
module names. For this single module with no imports, the profile pins the
SHA-256 of the byte `A`, NUL, all of `A.form` and NUL. Use the same pin with
`--check` or `--proof-frame`. A plain `system` is rejected by default.

Change `load64 p 0` to `load64 p 8`. The snapshot now fails. Even if you
update **both** hashes in a test copy, the load still has permission to
read but fails `ArchFlow_readSlot`: `ReadPlan` requires offset zero. Neither
failure replaces `A.s`. Review the implementation and its model before
changing pins. This checks the source computation for arbitrary operations,
not that the pointer is valid or that the emitted x86 instructions are correct.

## Rebuild and verify

```sh
PATH='' ./form --bootstrap build
PATH='' ./build/form3 --audit
```

Use a new directory on an executable filesystem with procfs. Bootstrap
compares the host with two rebuilt generations and checks the assembler,
RV64 and Form ISA fixed points. The audit checks every top-level
`FormLang/*.form` and its imports independently. It can take several minutes.
Agreement does not authenticate the seed or prove the checker sound.
To start without `form`, see `docs/FORM-COLD.md` (Linux) or
`docs/FORM-BARE.md` (RV64). External test scripts live in the full repo.

## Reproduce the archive

```sh
PATH='' ./form --snapshot ../inventory.sha256
PATH='' ./form --package KIT.sha256 ../repacked.tar.gz
```

Compare the first output with `KIT.sha256` before continuing. The second
checks the original inventory, reads back the archive and checks every
registered policy against its architecture in the extracted copy. It then
rebuilds and audits the kit. Unchanged inputs give byte-identical archives.
This checks the development distribution, not a runtime release of the compiler.
`REVISION` is the SHA-256 of the manifest, not a Git ID or signature.
Neither generated file is in the manifest. See `LICENSE` for terms.

## Publish a certified ADD

Native Form and assembly face the same release checks on the final bytes.
Run `PATH='' ./form --check FormLang/SysRelease.form` to check the proof
for portable Sys and assembly without Lean.

A successful build does not authorize a release. For every repository the
publisher requires a registered spec and a proof that the **exact artifact**
implements its architecture. Check for `checked sealedArchitecture by term`
and a successful exit. There is no `--unverified` option. If publication
fails, do not use a ZIP left over from a previous run.

Compile a wrapping 64-bit sum. These two paths use the same final-byte
check and produce identical certificates. The kit ships sources rather
than an RV64 compiler binary: use `build/native3.elf` from the bootstrap above.

```sh
PATH='' ./form --build examples/add.form sum.zip --rv64-seed build/native3.elf
PATH='' ./form examples/add.form sum.bin
PATH='' ./form --publish sum.bin replay.zip \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
PATH='' ./form --check-release sum.bin --spec form-isa/add-u64/v1
```

`addArch` requires the right sum on every initial register triple. The
same-size doubling program is distinguishable when the inputs are 0 and 1.
The spec prices executed ADD records, **not CPU cycles**. It covers
packed Form ISA records, not a function obtained by compiling them for
another CPU. Swapping the operands needs `ReleaseAdd.swapLiteral`. A
correct but redundant second record does not meet the minimum.

The original two-byte test still has a separate spec:

```sh
printf '\001\000' > toy.bin
PATH='' ./form --publish toy.bin toy.zip --spec demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

Read `config/runtime-policies.json` for the exact scopes, assumptions and
metrics. It also contains a doubling instruction, an RV64 register-copy
payload and two distinct AVX2 edit-distance fragments. The certificates
are not approvals of a whole application, compiler, OS or processor.
`--check-release --evidence` records a check, not a publication.
