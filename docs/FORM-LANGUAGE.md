# Programs and proofs in Form

From a trusted Linux x86-64 checkout, `./form FILE.form OUT.bin` writes a
**verified Form ISA program**. `--kind form` requests the same operation.
`./form --check FILE.form` checks without writing the program. For register
and Sys code, all three commands require one of two kinds of evidence:

1. [Name a Form ISA contract](#name-a-form-isa-contract). Form selects
   the registered proof for the complete packed bytes and checks it.
2. [Specify the entire state transition](#executable-semantics). Supply an
   axiom-free `Returns`, `Finishes`, `Within` or `Satisfies` theorem about
   `@image` under the pinned Form semantics. Choose `Within` for an upper
   bound or `Satisfies` for an exact price. Termination or a derived bill
   alone does not promise an independent budget or optimality.

Every supplied proof must check, even with a header. There is no fallback
from a failed contract to a weaker proof. Neither `--unverified` nor a
matching reference file can admit a program. A rejected edit leaves the
last output intact. Declaration-only libraries need no executable proof.
Systems use [architecture 2](#checking-a-system-against-an-architecture)
with explicit trust confined to separate modules.

### Component checks

An intermediate representation can be useful before there is a complete
program. `--check --kind rows` checks a component and `--kind rows` outputs
its instructions. The encoding is the same, but a component receipt is
**not** a verified program. The following links suffice for intermediate
rows, explicit translation targets and proof exports:

* For systems, use [architecture 2](#checking-a-system-against-an-architecture)
  with explicit trust confined to separate modules.
* For Form ISA programs, [specify the full result](#executable-semantics)
  with `Returns` or `Finishes`. Use `Within` to cap the work or `Satisfies`
  to require an exact price.
* For Sys or registers, prove the final value of the last destination with
  `by affine`. With `--object --return`, prove every returned register this
  way and include at least one register the program writes.
* Alternatively for Form ISA programs, prove the entire image as in
  [image.form](../examples/image.form). The first actual `@image` must occur
  in the literal statement `forall (P : I -> Prop), P expected -> P @image`,
  where `I` and `expected` name earlier globals. Use neither inference nor
  transparent lets there. The ordinary term kernel checks the proof.
  `@source`, `@payload` and unrelated theorems do not qualify.

For component development, append `--unverified` to waive missing linkage
for one invocation. All supplied proofs still run. The [translation checks](FORM-HOST.md#checking-emitted-code)
cover explicit scalar RV64 ELF (`--kind elf`) and direct x86-64 objects, not
all generated machine code.
`--unverified` also opts out of the RV64 check.

These source checks alone do not grant [release](RUNTIME-RELEASE.md#one-decision-about-final-bytes).
Native and Assembly use the same proof requirements on the final artifact.
Neither inline instructions nor an explicitly trusted machine interface
exempt any part of the reviewed boundary. [Compare a Sys ADD with its
assembly record](RUNTIME-RELEASE.md#one-add-two-surfaces).

### Read a declaration error

In ordinary source, a message like `Library.form:5: declaration broken
unknown term name` points to the start of the declaration in the original
file, including an imported module. Unknown names can include a shortened
excerpt, not a token position. Form omits the location when it cannot map
a generated declaration back to a single source line. [Examples and
controls](../scripts/test-form-diagnostics.py) cover multiline input,
changed imports and preserved output on failure.

`checker budget exhausted` means the checker could not decide in its
[resource limits](FORM-KERNEL.md#per-declaration-budget). It does not
prove a statement false.

## Name a Form ISA contract

Here is all of [add.form](../examples/add.form):

```text
implements "form-isa/add-u64/v1"
registers x y sum
sum = x + y
```

Put `implements "KEY"` (double quotes) on the first non-import
line of the root file, never in an imported module. Blank lines, `#` comments
and CRLF are fine. The header is not part of the program text quoted by
`@source`. Use a registered `form-isa/` key with either registers or Sys
(here `P 2 0 1` in place of the last two lines).

```sh
./form --check examples/add.form
./form examples/add.form out.bin
./form --cost examples/add.form
./form --model examples/add.form
```

Each command requires a checked proof for the **whole packed Form ISA
image** under the named contract. Here only r2 changes, to r0 + r1 modulo
2^64, for one executed ADD and 32 bytes. Changing `x + y` to `x + x` fails
even at the same price. Form also checks every local theorem you supply.
See [from source to certificate](RUNTIME-RELEASE.md#from-source-to-certificate)
for the required checkout files and how Form selects the proof.

`./form --kind form examples/add.form out.bin` is the explicit spelling of
the same build. The header never selects ELF or another target. It rejects
`--kind elf`, `--kind rows`, `--kind serialized`, `--object`, `--unverified`, `--eval`,
`--proof-frame` and `--bare-request`.

## Registers

Save this as `sum.form` and run `./form --check --kind rows sum.form`:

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

## Executable semantics

### Read a checked model (0.7)

Run `./form --model FormLang/AccountSum.form`. The report gives the
successful-path work equation and every PC, not a sampled execution.
For this addition `pc=0: 1 0 0 0 0 0 0 -> 1` means one instruction,
no memory traffic, branch or flush, then exit. After `|` come the four
64-bit image words in hexadecimal (here 1, 2, 0, 1). For a loop, multiply
each row by its actual visit count, not by one.

[AccountSum](../FormLang/AccountSum.form) separates two questions.
`theorem account : Accounted @image := paAccounted @image` derives
accounting from the image. `resultCorrect` separately specifies what it
should do. Change just the assignment to `result = x + x` and `--model`
rejects `resultCorrect`, even though the instruction count is unchanged.

For initial state `s` and visit allowance `n`, `paRun @image n s` starts
at PC zero. The same successful prefix determines the bill, operand uses
by role and index, and word reads and writes matching loads and stores.
Here `paReadY` and `paWriteResult` each count one use at allowance one.
The stop retains the PC, state, fetch and unused allowance. A failed attempt
is not billed as a successful visit. Space needs a function from state to
live units: net increases and decreases balance, and the peak bounds each
observed state. This is not a measurement of resident memory.

See [ModelIndex](../FormLang/ModelIndex.form) for the Form dependencies.
A prefix does not imply termination. Add a result, exact price or budget
claim when needed, as below.

### Specify the result, derive the work

Check [ResultSum](../FormLang/ResultSum.form) with
`./form --cost FormLang/ResultSum.form`. Its complete source is:

```text
import ProgramResult

registers x y result
result = x + y

def expected (s : ProgState) : ProgState :=
  prSet s two (prAdd (prRead s zero) (prRead s one))

theorem resultCorrect : Returns expected @image := prStraight (prDerived expected @image)
```

The assignment is executable. The function `expected` describes the
**entire final state** for every initial state. The proof sees the
actual lowered instructions through `@image`. Change `x + y` to `x + x`
and checking fails. Insert a state-preserving fence before the addition
and the same proof can still pass, while the report changes from one
instruction to two instructions and one flush. The [regression](../scripts/test-cost.py)
also checks that a fixed one-instruction guarantee rejects that edit.

Choose the link according to what you need to prove:

| First dependency | Literal theorem type | Requirement for every input |
| --- | --- | --- |
| [ProgramResult](../FormLang/ProgramResult.form) | `Returns expected @image` | Reach the image end in at most the number of rows, with the specified state. Useful for straight-line code and forward branches. |
| [ProgramTotal](../FormLang/ProgramTotal.form) | `Finishes expected @image` | Reach the same end with the specified state in some finite number of visits. No bound or bill in the statement. |
| [ProgramBudget](../FormLang/ProgramBudget.form) | `Within spec @image` | Reach the end with the specified state in a finite run whose five charges are each at most the corresponding limit. |
| [Program](../FormLang/Program.form) | `Satisfies spec @image` | Reach the end with the stated state **and** exact five-component price. |

`Returns` computes the bill with `prUntil`, then uses `Satisfies` to
replay it. A failed walk cannot be hidden behind an empty bill: zero
visits do not reach the end of a nonempty program. [ResultBranch](../FormLang/ResultBranch.form)
proves the two outcomes by cases. [ResultLoop](../FormLang/ResultLoop.form)
uses `Finishes` and induction on the input counter, not an assumed trip
count. [ProgramLoopCost](../FormLang/ProgramLoopCost.form) proves the
stronger price claim for that same countdown: `7 + 8n` instructions,
`2 + 3n` branches and no loads, stores or flushes, with `n` the initial
r0. These proofs reduce symbolic transitions and can take several seconds;
they don't execute a countdown for sampled inputs.

### Set one budget for different paths

Run `./form --cost FormLang/BoundBranch.form`. The [branch](../FormLang/BoundBranch.form)
skips an addition when register zero is zero. The two paths cost one and
two instructions, respectively, and both execute one branch. The proof
`boundCorrect : Within boundSpec @image` covers both with
`mk two zero zero one zero`: at most two instructions, no loads or stores,
at most one branch and no flushes. A spare instruction cannot pay for an
extra branch. These are Form ISA charges, not target cycles.

Import [ProgramBudget](../FormLang/ProgramBudget.form) first. Use
`prCeiling` to give the final state and the budget as separate functions
of the initial state. You do **not** have to supply path lengths or prices.
For example, [BoundLoop](../FormLang/BoundLoop.form) visits PCs 0, 1, 2,
3 and 1 before reaching PC 4. Its full proof is:

```text
theorem boundCorrect : Within boundSpec @image :=
  prReplayWithin boundSpec @image (fun (s : ProgState) => eq_refl (boundResult s))
```

`prReplayWithin` uses the **instruction ceiling**, not the image length,
as fuel for [the real interpreter](../FormLang/ProgramResult.form). A stuck
step, running out before the exit, or exceeding any one of the five limits
leaves an impossible goal. On success you prove equality of the complete
final state. The loop needs five visits and three branches. Allowing six
visits works too. Four visits or two branches fail at `boundCorrect`.

When the initial state selects a path, use case analysis. Both the addition
and [conditional word copy with a fence](../FormLang/BoundMemory.form) use
`bitInd` with `PrBudgetSkip` to split on the first branch. The copy fits
`mk four one one one one`. Reducing **any** coordinate breaks the proof.
The [vector example](../FormLang/BoundVector.form) reads words 2 through 5
and broadcasts the base. Setup counts as a visit. Four visits fit under
five, but the four loads cannot fit under three. Run
`./form --cost FormLang/BoundVector.form` to see the four visits, four
loads and 32 bytes read, rather than the five visits allowed by the cap.

[Soundness](../FormLang/ProgramUntilSound.form) recovers the exact walk
that delivers both the state and the charge. [Completeness](../FormLang/ProgramBudgetLaws.form)
proves every `Within` witness can be replayed, even with backedges, because
each successful visit charges [one instruction](../FormLang/ProgramVisits.form).
[prVisitBound](../FormLang/ProgramVisitBound.form) bounds every successful
prefix from the same input without assuming how long it runs. For large
symbolic bounds you can still prove `Within` by induction or use
[prExactWithin and prLoosen](../FormLang/ProgramBoundLaws.form). The static
`--cost` report is not itself a proof.

For a [machine transfer](MACHINE-PROOFS.md#costed-program-transfer),
[prTightExact](../FormLang/ProgramTight.form) recovers the exact bill of
the same walk, and `prTightBound` proves it fits the cap. An unused
instruction allowance is not charged as work. These are still source ISA
limits, not bounds on the target's instruction count or hardware time.

### Require an exact price

Run `./form --check FormLang/ProgramSum.form` or build it with
`./form --kind form FormLang/ProgramSum.form sum.bin`. The complete source is:

```text
import Program

registers x y sum
sum = x + y

def sumSpec : ProgSpec := fun (s : ProgState) =>
  prOutcome (prSet s two (prAdd (prRead s zero) (prRead s one))) (mk one zero zero zero zero)

theorem sumCorrect : Satisfies sumSpec @image := prStraight sumSpec
```

The implementation is the assignment. The specification says to update
only register 2 with the wrapping sum of registers 0 and 1, and charge one
instruction. `mk` lists **instructions, loads, stores, branches, flushes**
in that order. Changing `x + y` to `x + x`, or changing the charge to two,
breaks the proof. There is no hand-written instruction table to keep in sync.

Form passes its **actual lowered rows**, including scratch registers and
padding, to [prDecode](../FormLang/ProgramImage.form). This is a *deep embedding*:
the instructions are data. [Program](../FormLang/Program.form) gives those
data executable, costed semantics. `Satisfies` means that **for every initial
state**, starting at row zero, precisely the specified number of visits
produces the one-past-end PC, the complete specified final state and all five
costs. A fault, an early stop or running out of visits in a loop does not
qualify. `prStraight` supplies reflexivity; it works only if the kernel can
reduce the real walk to the claimed result. It is not an oracle.

* [ProgramBranch](../FormLang/ProgramBranch.form) splits on the zero test.
  It charges one branch on either path but one or two instructions.
  Run `./form --eval FormLang/ProgramBranch.form branchTaken` and repeat
  with `branchFall`. Both evaluate the actual `@image`, not the specification.
  The result `branchAt pc y cost` shows PC 2 in both cases, with `y` equal
  to 0 or 1. `branchPastEnd` attempts another visit after the taken jump
  and reports `branchFault`. These samples illustrate the universal proof;
  the checker does not trust the output of `--eval`.
  [ProgramWalkLaws](../FormLang/ProgramWalkLaws.form) proves composition,
  determinism and both directions between successful runs and finite paths.
* [ProgramMemory](../FormLang/ProgramMemory.form) changes one word in isolated,
  sequential RAM. [ProgramWordLaws](../FormLang/ProgramWordLaws.form) covers
  normalization, wrap, saturation and unchanged locations. Subword accesses
  use naturally aligned little-endian byte addresses. RAM here is not MMIO.
* [ProgramBatch](../FormLang/ProgramBatch.form) charges for vector setup and
  broadcast. Scalar rows 0–9 and compact SIMD rows 16–29 share the same
  state and walk. A vector transfer counts as one instruction and four
  word loads or stores. These are Form counts, **not** CPU instructions or
  cycles; see [native transfer](MACHINE-PROOFS.md#costed-program-transfer).

For these local `@image` proofs, import the corresponding module first, directly or
through a module that imports it first. Imports are sibling files. Define
the result or specification **after** that dependency and before the theorem.
Use the literal type in the table. The first quote must be this `@image`, not an
earlier `@source`, `@payload` or `@image` in the specification or elsewhere.
Use no inference or aliases in that type. Form [authenticates the interpreter](FORM-COMPILER.md#image-reflection)
and requires an axiom-free proof. You still choose the specification; Form
does not decide whether it describes the right goal for your application.

## System procedures and byte offsets

For x86-64 assembly, save these two siblings as `Packet.form` and `Read.form`:

```text
layout Packet where tag : 1; value : 8; flags : 2
```

```text
import Packet
system
proc readValue p
local x
x = load64 p Packet_value
return x
end
```

Run `./form --assembly Read.form Read.s --unverified`. Unlike register word addresses,
these offsets count bytes. `store64 p x Packet_value` writes the same slot.
A `const` can also name an offset. A layout gives both checked numeral
terms and system constants: `Packet_tag`, `Packet_value`, `Packet_flags`
are 0, 8, 16 and `Packet_size` is 24. Each field aligns to its width
(1, 2, 4 or 8), the total to the widest field. Use 1–64 distinct fields,
reserving `size`. [Frame.form](../scripts/kernel/Frame.form) checks offsets
against expected numbers, not that a pointer actually addresses such a frame.

In a procedure, using a layout field as a load or store offset automatically
checks the access width. `load32 p Packet_value` fails because `value` is
8 bytes. For a hand-written offset, use `const NAME OFFSET WIDTH` after
`system`, with width in bytes (1, 2, 4 or 8). For example, `const Slot 8 8`
allows `x = load64 p Slot`. A bare `const Slot 8` supplies only the offset.
This checks the named operand, not runtime alignment, bounds or memory safety.

Read a saved 64-bit SysV register at its full width, then mask explicitly
for a narrower argument. For example, [Wait.form](../scripts/kernel/Wait.form)
reads the low 32 bits of the saved RDI slot for the wait target:

```text
target = load64 frame Frame_rdi
target = target & 0xffffffff
```

`layout Slice at 432 where ticks : 8` starts alignment at byte 432.
`Slice_size` is the aligned end offset (440), not the span (8). Use decimal
origins 0–8191 and keep the end at most 8192. See [Samples.form](../scripts/kernel/Samples.form).
In `machine` assembly, `@{constant}` inserts a system constant's literal
without an immediate prefix, as in `machine mov @{Frame_vector}(%rsp),%r12`
in [Entry.form](../scripts/kernel/Entry.form). This does not verify the assembly.

`policy PageAllowed where 0; 1; 2; 3; 4; 5` takes 1–16 strictly increasing
keys in 0–63. It generates `PageAllowed_Key`, a membership proposition
`PageAllowed n`, witnesses such as `PageAllowed_0`, and a system procedure
`x = call PageAllowed n` returning 1 for members and 0 otherwise, including
inputs ≥64. [Permissions.form](../scripts/kernel/Permissions.form) proves
members cannot request both write and execute, and the converse below eight.

Use `finite_cases` to apply a membership proof to a motive and one
proof per policy key. Cover each key exactly once. A grouped branch
expands separately for each listed key, replacing `?` with that key:

```text
policy Bit where 0; 1
def Same (n : Bit_Key) : Prop := Bit n -> Bit n
theorem reuse (n : Bit_Key) (h : Bit n) : Same n := by finite_cases h using Bit (Same) with
  | 0 1 => fun (p : Bit ?) => p
```

See `PermSafe` in [Permissions](../scripts/kernel/Permissions.form) and
`LeafFlags` and `LeafWriteNX` in [LeafGuard](../scripts/kernel/LeafGuard.form)
for grouped proofs and motives with parameters.

```text
policy Parent where 0; 1; 3
policy Child within Parent where 0; 3
```

Use distinct uppercase-initial names. The child keeps its own procedure and
witnesses and adds this checked theorem:

```text
theorem Child_within (n : Child_Key) (h : Child n) : Parent n := h Parent Parent_0 Parent_3
```

The proof uses the previously declared parent proposition and one witness
per child key. A missing witness rejects the declaration. This checks logical
inclusion through that API, not the behavior of arbitrary executable code.

Pass up to six arguments (`x = call readValue p`). Declare locals before
statements, with at most 120 slots including arguments. The native frame
reserves exactly 8 bytes per slot rounded up in total to a multiple of 16,
excluding the saved frame pointer and return address. Labels are local to
a procedure. Every path from entry to a local read must assign it first:
`if p == 0 goto done` before the load and `done:` before the return would
fail. So would replacing the load with `x = x + 1`. Arguments start assigned.

### Checking a system against an architecture

Architecture 2 is the supported system path. [Inspect work](FORM-HOST.md#system-work)
with `--cost`. It counts the instructions emitted for each checked statement,
including calls. You need not put prices in the architecture. To constrain a
particular price, add a theorem about its charged interpretation, as in
[Composed.form](../examples/flow/composed/Composed.form).

Plain `system` requires `--unverified`. To require checks, make
`system implements Model` the first program line (literal single spaces).
All three commands below automatically load the sibling `Model.form`.
For a partial v1 demonstration, save this example as `A.form`:

```text
system implements Model
proc readSlot p
local x
x = load64 p 0
return x
end
theorem Keep : forall (P : Prop), P -> P by term fun (P : Prop) (h : P) => h
```

`Model.form` (ASCII, one space between fields, final LF, no blanks or comments):

```text
architecture 1
module A -
proc readSlot 1 r----
law Keep : forall (P : Prop), P -> P
```

```sh
./form --check A.form --unverified
./form --proof-frame A.form A.bin --unverified
./form --assembly A.form A.s --unverified
```

Each mode checks the original and generated declarations together in one
term job before publishing output. `--proof-frame` exports the checked term
actions, not a proof of the assembly. Change `r----` to `-----` and even
frame export fails with `declaration ArchProc_readSlot failed type checking`.

After `architecture 1`, each `module STEM HASH` starts a source module with
at least one `proc` or `law`. Use globally unique names. Checking one root
checks its contributions against the shared table. The builder checks every root.

* `proc NAME ARITY MASK [CALLEE ...]` gives the exact signature and immediate
  call set, including generated procedures. List each callee once in any order,
  regardless of call count. The five positions `rwadm` allow loads, stores,
  `addr`, division or remainder, and raw machine code respectively. Replace
  absent permissions with `-`. A single mask bounds total effects, including
  callees' declared bounds. Write `DIRECT/TOTAL` to also check the procedure's
  own templates (`ArchLocal_NAME`). For example, `-----/r----` lets a wrapper
  call `readSlot` but not load directly. `ArchProc_NAME` still checks the total.
  The production kernel profile requires both masks for every regular procedure.
* In v1 only, `trust NAME ARITY` requires an actual `machine fk_<arity>_<name>:` entry
  and a closure hash. Raw entries require explicit trust and count as `rwadm`.
  All raw instructions in that source remain trusted, not just the labels.
* `law NAME : TYPE` generates `theorem ArchLaw_NAME : (TYPE) by term NAME`.
  Supply the proof yourself. There is no proof search or added axiom. Here
  `Keep` proves only logical identity, not what `readSlot` returns.

`HASH` is SHA-256 of the resolver snapshot: concatenate stem, NUL, raw file
bytes, NUL for the root first, then imports in resolver request order.
For this example hash `b'A\0' + raw + b'\0'`. Only unpinned modules without
machine code may use `-`. To pin, replace `-` with that digest first, then
independently record the SHA-256 of the exact profile bytes (64 lowercase
hex digits). `./form --check --architecture "$pin A" A.form --unverified` also compares
the complete ordered module inventory, but does not require v2.
Use `"$pin"` alone to omit that comparison. This modifier requires a matching
`implements` profile and closure hashes throughout. It rejects plain systems,
non-systems and incompatible flags. Hashes bind bytes, not behavior.

**Complete profiles (0.2.0).** Use `architecture 1` for partial projects
like the examples here. With `architecture 2`, the following admission rules
apply to the entire profile, even modules unused by the root being checked:

* Give every module a closure hash, never `-`.
* Give every `proc` both `DIRECT/TOTAL` masks and a model: `flow` for an
  ordinary procedure or `result` for a reflected `word`.
* Never mix `trust` and `proc` in one module, in either order. A module with
  trusted entries must still require at least one `law`. Its raw primitives
  carry all five effects. A law about layout does not verify their code.

#### External contracts (v2)

Bare `trust NAME ARITY` is rejected. Write:

```text
trust NAME ARITY assume PRE READ WRITE RETURN FAIL
```

Each field names a predicate in the defining module. Prefix a name with `@`
to pass **all** entry arguments in order as `ArchWord`s first (positive
arity only). For example, `@StoredWord` takes `dst word count` in that order.
`ArchMemory` maps `ArchWord` addresses to `ArchWord` values in caller-visible
data, not the private ABI stack, registers or device state. The remaining
predicate types and builtins are:

* `PRE`: `ArchPre`, on initial memory. `ArchReady` always holds.
* `READ`, `WRITE`: `ArchRegion`, on initial memory and address. `ArchNone`
  permits no addresses and `ArchAll` permits every address.
* `RETURN`, `FAIL`: separate `ArchPost` predicates on initial memory, final
  memory and outcome word. `ArchAny` imposes no condition and `ArchNever`
  rules out that outcome under the assumption.

After the entry arguments, `ArchReturn_NAME` and `ArchFail_NAME` each give
an `ArchOutcome` on the two memories, actual read and write sets, and word.
`ArchAllows` requires the precondition, containment of both sets in their
regions, unchanged data outside actual writes and the corresponding postcondition.
Given such an outcome and evidence that an address lies outside `WRITE`,
`ArchFrame` proves `ArchSameAt` there. For example, the
[kernel profile](../scripts/kernel/Architecture.form) uses:

```text
trust kClock 0 assume ArchReady ArchNone ArchNone ArchAny ArchAny
law clockFrame : PreservesData ArchReturn_kClock
```

[clockFrame](../scripts/kernel/EntryContract.form) proves that **if** the
return satisfies this contract, every data address is unchanged. It neither
proves the raw implementation satisfies the contract nor enforces it at runtime.
An outcome relation does not guarantee that a call terminates.
This prelude is local to v2 machine modules. Ordinary Form imports, invariant
`external` transitions and the v1 `--unverified` example above are unchanged.

#### Ordinary procedure models

Form generates the comparison from the **implementation it is compiling**.
For each ordinary procedure it compares the entry and cut bodies with the
named plans or inline contracts. For each reflected word it checks the named proof against the
actual function and the specified result. A new source hash cannot discharge
either comparison. On the verified path Form checks the root's membership
and every listed peer, even unused and raw modules. An edit to an uncalled
peer can therefore reject the root with `architecture source closure differs`.
Without `--architecture` the source chooses the profile. Checking membership
does not establish that this is the profile you intended. Pin it independently
when that matters. Neither check proves an unstated system-wide property.

Try `./form --model examples/flow/composed/Composed.form`. Each module's
assembly follows an `assembly INDEX BYTE_COUNT` header in profile order,
starting at 1. The system work report follows the assembly. For separate
files use `./form --assembly-set --architecture "$pin" A.form out` with
a v2 pin as below and an existing empty directory. For inventory `A B`
this writes `A.s` and `B.s`, not just the requested root.

Read `ops=` and `effects=` together, one character from each per emitted
instruction in order. For example `ops=kOy effects=rlt` pairs `k` with
`r`, `O` with `l` and `y` with `t`. The raw catalog lists each machine
body once in module order, with exports locating entries by zero-based
instruction index. Recording instructions does not prove raw behavior.
Work summaries concern finite returning paths, not cycles or termination.

[SystemAccount](../FormLang/SystemAccount.form) relates uses, byte traffic,
space and dependency costs to one linked execution prefix. Supply the input,
permissions, raw behavior, interrupts and environment. External accesses,
live units and prices also need policies. Unresolved dependencies remain
visible as cuts: `sdCharge` requires proof of settlement. Infinite execution
implies unbounded work in the model, not eventual return, a numeric system
budget or coverage of unspecified hardware.

For a v2 profile without a contract footer, use the form
`--architecture '2:SHA256 A B'`. Replace `SHA256` with the 64 lowercase hex
digits of the profile digest and the stem list with the complete ordered
inventory. A version and digest check alone can omit the list. The literal
`2:` requires v2 even if someone changes the header to v1 and recomputes
the digest. A v1 pin requires an unprefixed digest and `--unverified`.
Never combine `--unverified` with a `2:` pin. It cannot relax v2 checks.

**Pinning the contract independently.** For `architecture 2`, give every
module at least one `law` (including ordinary procedure modules). Append
`contract KEY` as the last line of the profile, with one space and a final
LF, no trailing blank line. `KEY` is 64 lowercase hexadecimal digits.
For an ordered inventory of `A B`, use:

```sh
./form --check --architecture "2:$profile_sha:$key A B" A.form
```

`profile_sha` covers the entire profile including the footer. `key` must
match the footer. Keep the approved key outside the source being checked.
The production [builder](../scripts/kernel/Build.form) and independent
[Binder](../scripts/kernel/machine/BindLower.form) both require the full
`2:SHA256:KEY Entry Supervisor ...` inventory for the kernel.
The [other production profiles](RESIDENT.md#what-the-builder-requires)
use their own approval keys. This is deliberate: a proof of a different
contract, even one with the same theorem name, is not proof of the approved
one. Form derives the implementation obligations; humans still choose and
review the properties and the allowed environment.
The conventional `2:SHA256` pin is for profiles without a footer. Neither
pin form accepts the other's profile. Without a pin Form still checks a
present footer, but the source could select a different profile.

The key hashes a **shadow profile**: the bytes before the footer with each
module closure hash replaced by the digest of its mathematical job. This
is a byte commitment, not a test for semantic equivalence. A source comment
can change the closure and profile hashes without changing the key. Changing
a law, rewriting an imported definition even to an equivalent expression,
or changing a static space, string or constant can require fresh approval.
The [two-module test](../scripts/test-architecture-contract.py) moves the
result of an increment into another local. That changes the assembly and
source pin but passes with the same key. Changing the increment from one
to two while retaining its plan fails at `ArchFlow_unused`.

To obtain a candidate key, try an unpinned `--check` with 64 zeros in the
footer. Look for `architecture contract differs; computed SHA256: `.
Review the contract before accepting that value, then update the footer,
recompute the profile digest and rerun with both pins. Missing module laws,
a conventional pin with a footer or `--unverified` with a footer can report
`requires verified laws`. The checks also gate `--model`, `--proof-frame`,
`--assembly`, `--assembly-set` and `--cost` before output.

The architecture profile can contain up to 640 KiB (655,360 bytes),
independent of the 128 KiB limit on an individual source module. Both
explicit and implicit profile loading check the full profile before use.
Within one invocation, Form keeps a copy of the root profile. It reopens
each peer's declared profile and compares its length and every byte,
including the footer, with that copy instead of hashing it again. Different
filenames are fine, but even a whitespace change fails. This also applies
when restoring the root for `--proof-frame`. No peer proof is skipped,
and the copy is never reused by another invocation.

The combined [kernel profile](../scripts/kernel/Architecture.form) spans
128 modules. [Entry](../scripts/kernel/Entry.form) isolates 25 raw interfaces.
Of its 1,133 ordinary procedures, 1,123 have flow plans with 744 cuts in total,
and ten have result equations. Every module must also carry a named law.
See [the guest witness inventory](RESIDENT.md#what-the-builder-requires)
for the current counts and the command to reproduce them. The
[host launcher](../scripts/kernel/tenant/BanksProfile.form) and
[FIP group](../scripts/kernel/fip/FipProfile.form) use separate profiles;
the guest profile does not grant them access to guest internals.

**What `ArchProc_NAME` proves.** For any state model and five step relations,
if each permitted relation preserves an invariant (`ArchSafe`), every finite
trace of the procedure's classified effects (`ArchTrace`) preserves it from
any state satisfying it (`ArchGuard`, in `FormLang/Authority.form`). This
does not prove termination or that execution matches the model. The spec,
operation classification, machine bodies, checker, code generator, tools,
link semantics and hardware remain trust boundaries.

**Checking procedure flow (0.2.0).** A mask can allow an increment without
specifying its size. To check the computation itself, follow an ordinary
`proc` record with `flow PROC PLAN [GLOBAL ...]` and group any
`cut PROC LABEL STEPPLAN [SLOT ...]` records immediately after it.
For example, save this as `Model.form`:

```text
architecture 1
module A -
proc count 1 -----
flow count Plan_count
cut count loop Plan_count_loop x
```

Put `scripts/kernel/Words.form` beside this `A.form` and run `./form --check A.form --unverified`:

```form
import Words
system implements Model
proc count x
loop:
if x == 3 goto done
x = x + 1
goto loop
done:
return x
end

def Plan_count (V R : Type1) (lit : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)
    (again : V -> R) (x : V) : R :=
  again x

def Plan_count_loop (V R : Type1) (lit : W64 -> V) (ret : V -> R)
    (eq lt : V -> V -> R -> R -> R)
    (plus sat wrap mul band bor bxor shl shr : V -> V -> V)
    (quot rem read8 read16 read32 read64 : V -> V -> (V -> R) -> R)
    (write8 write16 write32 write64 : V -> V -> V -> R -> R)
    (again : V -> R) (x : V) : R :=
  eq x (lit 0x3) (ret x) (again (plus x (lit 0x1)))
```

Entry reaches `loop` immediately. Its step starts **after** the label with only
`x` live. It returns `x` at three, otherwise it passes the incremented value
back to `again`. Changing `+ 1` to `+ 2` fails `ArchFlow_count_loop`.

Each path stops at a return or the first cut it reaches, including by
fallthrough. Cut every cycle. Cuts at joins can also avoid duplicating paths.
List current slots in transfer order, including everything read or forwarded
before reassignment. Operands read the pre-state, then the result local is
assigned before subsequent uses. Pure assignments substitute values, not names.

Use ordinary definitions returning `R`. Keep **all explicit binders** through
`write64` above in that order, even unused ones. Names may differ. Append:

1. One handler per callee in `proc` record order: one `V ->` per argument,
   then `(V -> R) -> R`. Pass arguments left to right, then the result
   continuation even for a discarded result.
2. One continuation per cut in profile order: one `V ->` per slot, then `R`.
3. One `V` per global in `flow` order (`addr` selects that input).
4. One `V` per procedure argument in source order for entry, or per listed
   slot in cut order for that step. Only this final group varies by segment.

Use `lit` with the exact hexadecimal word. `eq a b yes no` tests equality,
`lt` unsigned less-than. Reverse arms for `!=` or `>=`, swap operands for
`>`, and do both for `<=`. Reads take base, literal displacement (default
`lit 0x0`), then a result continuation. Writes take base, displacement,
value, then the remaining computation. Quotient and remainder take two
operands and a result continuation.

For entry and each cut, `ArchFlow_SUFFIX` checks `P PLAN -> P ArchBody_SUFFIX`
for every predicate on `ArchSig_SUFFIX`, the full function type over arbitrary
handlers. The checker compares the independent plan with the reflected
procedure segment without a user proof or new axiom. This does not establish
handler semantics, loop termination or machine behavior.

**Inline contracts and instruction counts (v2).** Instead of declaring a
named plan, put the independent result expression after a colon. In
[Model.form](../examples/flow/Model.form) the contract for [Count.form](../examples/flow/Count.form)
is:

```text
flow count : j1 x1
cut count loop x : eq x1 (n 0x3) (ret x1) (j1 (plus x1 (n 0x1)))
```

Use `flow PROC [GLOBAL ...] : EXPR` and `cut PROC LABEL [SLOT ...] : EXPR`.
Keep each expression on one line. Use `n` for a literal, `ret` for return,
`x1` for the first argument or cut slot, `g1` for the first global, `c1`
for the first callee and `j1` for the first cut. For example, a call with a
result continuation is `c1 x1 (fun (v : V) => ret v)`.

The compiler generates `ArchSpec_SUFFIX` from the contract and
`ArchRun_SUFFIX` from the resolved procedure. For ordinary x86-64 procedures,
[the same recipes](FORM-COMPILER.md#from-a-system-statement-to-a-work-graph)
select the operation, its operand sources and its price. The compiler checks
both arms of a slot/literal choice, not just the one this program uses.
`ArchRun_SUFFIX` takes an extra
handler `t : R -> R` after `V R`, applied once for each instruction emitted
on the chosen path. Labels and directives do not count. The caller pays
for call setup, the call and its own spills, not the callee's body.
`ArchBody_SUFFIX` sets `t` to identity for the `ArchFlow_SUFFIX` comparison.
The generated definitions precede your proofs, so you can reason directly
about the charged paths. `countPrice` proves four instructions to reach the
cut, then seven to return or nine to increment and revisit the cut. Run
`./form --assembly examples/flow/Count.form count.s`. These are counts of
the compiler's emitted assembly instructions, not a claim about an external
assembler, the number of loop iterations or elapsed time.

For example, [Supervisor](../scripts/kernel/Supervisor.form) gives `kPuts`
a direct read mask but a total mask of `rwadm` because it calls `putByte`.
The profile record `cut kPuts again Plan_kPuts_again p` makes `p` the input
to one loop step. The plan reads a byte, returns zero on a zero byte, and
otherwise calls `putByte` before passing `p + 1` to the next step. The proof
compares these handler applications, not their implementations. It does not
show that `p` is readable, that a zero byte exists, that `putByte` emits
anything, or that the emitted instructions implement the plan. For this
particular loop, the separate [linked supervisor check](RESIDENT.md#verify-the-linked-supervisor)
verifies the code and literal bytes and proves the bounded read and port trace
in its x86 model. An ordinary pointer load does not get this proof for free.

**Proving a word's result.** Every reflected `word` in the root or its imports
needs both a pure `proc` entry and a `result` entry in the root's module.
Ordinary procedures cannot have `result` entries. For a first proof, put a
copy of `scripts/kernel/Words.form` beside this new `A.form`:

```text
import Words
system implements Model
word f x where
  return x
def spec (x : W64) : W64 := x
theorem eqn (x : W64) : WSame (f x) (spec x) := by rfl
```

Use this `Model.form`:

```text
architecture 1
module A -
proc f 1 -----/-----
result f spec eqn
```

Run `./form --check A.form --unverified`. Alongside `ArchProc_f` and `ArchLocal_f`, look
for `ArchResult_f`. It uses the named proof `eqn` to show that `f` agrees
with `spec` for every input (one to six `W64` arguments). The compiler uses
the word expander's closed type (`ArchWord`) and generates `ArchSplit_a`
through `ArchSplit_f` and `ArchPack` in roots with `result` obligations.
Every property of `ArchPack (f x)` must hold for `ArchPack (spec x)`.
The library's `WSame` and `wPack` give this relation by definition, but
replacing them with an always-true relation or a constant packer cannot
weaken the generated goal. Here both functions return `x`, so `rfl` suffices.
This proves a result about the reflected definition, not end-to-end
correctness of the emitted x86.

Delete `result f spec eqn` and the check fails even though `eqn` is still
in the source. The profile must name the witness, and its type must match.

### Composing procedures and proving return

An `architecture 2` profile can require a result of executing a procedure,
including calls across modules and an unbounded number of loop iterations.
Try `./form --check examples/flow/linked/Stripe.form`. The two ordinary
modules in [Model.form](../examples/flow/linked/Model.form) use these rows
after their respective inline `flow` and `cut` groups:

```text
compose stripe Stripe stripeCorrect pixel
compose pixel OnePixel pixelCorrect
```

`compose PROC GOAL PROOF [EDGE ...]` requires exactly one edge per direct
callee, in `proc` order. Use one of:

* `pixel` to link a **closed** composed procedure. The caller no longer
  has a `pixel` parameter. Form applies the checked implementation at the
  call's actual arguments, return continuation and current state.
* `@scan` to link a composed procedure with **open** inputs. Its required
  handlers and global addresses become parameters of the caller.
* `-` to leave this call as an explicit handler parameter. Its behavior,
  including return and effects, still needs justification in the chosen
  interpretation. A raw entry or a `word` cannot be a linked edge.

Compose once per selected procedure, after its last cut and before any
invariant group. Require inline segments throughout the linked graph.
They cannot mention `Arch` names. Forward references are fine, circular
links are not. Use cuts for loops. This rule requires verified v2 peer
checking, not `--unverified`. Existing `external` invariant rows do not
silently acquire a stronger meaning.

The compiler generates `ArchTotalSig_PROC` and `ArchTotal_PROC` before
the source declarations. After them, `ArchTotalProof_PROC` checks
`PROOF : GOAL ArchTotal_PROC`. The goal is a predicate on the generated
function. Pin the profile and its contract key to keep someone from
dropping the row or changing the predicate. The checker does not infer
the intended meaning of a program from its code.

**Calling convention.** Supply `V S : Type1` for values and state. Use
the ordinary `ArchBody` handlers with `R = S -> Prop`, omitting `ret`:
`n eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16
read32 read64 write8 write16 write32 write64`. Then supply open inputs
in call order (splice each `@` child's inputs at its edge), followed by
the procedure's globals. Bind each distinct handler or global only at
its first occurrence. Finally supply the procedure arguments,
`k : V -> S -> Prop` and `m : S`. The result is a proposition. For
example, the [store interpretation](../examples/flow/linked/Memory.form)
passes `put p off color m` to the rest of the computation. A proof about
unchanged memory cannot discard that argument.

**Why this checks the callee.** Locally Form applies the actual `ArchBody`.
In another module the same closed inline expression is rebound at the same
signature, including every cut. The defining module must separately check
`ArchFlow` against its actual implementation and prove its own `compose`
goal in the same build. No foreign authored theorem name or assumption is
copied into scope. A weaker peer guarantee cannot justify a stronger one:
the caller must prove what it uses on the linked computation itself. A
shared lemma about that computation can discharge a call without expanding
the callee's loop reasoning in the caller.

**Loops.** With cut handlers `j` on exactly the live values and the state,
the generated proposition has this shape (one premise per label):

```text
forall j1 ... jN,
  (forall slots m, step1 j1 ... jN slots m -> j1 slots m) ->
  ... ->
  (forall slots m, stepN j1 ... jN slots m -> jN slots m) ->
  entry j1 ... jN args m
```

This is simultaneous inductive closure. For ordinary positive execution
handlers that require the taken path and its continuation, a backedge
cannot justify itself. [Stripe.form](../examples/flow/linked/Stripe.form)
uses predecessor induction to prove a finite run from every initial count
and invariant, for any state and store function. Its hypothesis is about
the counter arithmetic, not the outcome of the loop. This does not certify
the handlers as machine semantics, predetermine a valid input region, or
prove an arbitrary `GOAL` asserts termination. Those are specification and
refinement obligations, distinct from checking the proof.

### Architecture invariants

A plan says which steps run. An invariant says what must still be true
**after any number of those steps**. For example, a store that leaves a
stale owner in a slot can have exactly the right write mask and match its
plan. To reject it even when the implementation and plan change together,
require a separate preservation proof.

In an `architecture 2` profile, a module without trusted procedures can
end with one invariant section, after its procedures and laws:

```text
invariant NAME STATE BOOT GOOD INIT
step PROC MEANING PROOF
resume PROC LABEL MEANING PROOF
external CALLEE RELATION PROOF
```

* `STATE : Type1`; `BOOT` and `GOOD` have type `STATE -> Prop`. The compiler
  requires `INIT : forall (x : STATE), BOOT x -> GOOD x`.
* Give one `step` for **every** procedure in profile order, immediately
  followed by one `resume` per cut, in cut order. `MEANING` takes a plan
  of the segment's full type and returns a relation on states. For each
  segment the compiler checks `forall (x y : STATE), MEANING PLAN x y ->
  GOOD x -> GOOD y` with the **actual reflected body** (or word) as `PLAN`.
* Finally give one `external` per distinct out-of-module callee, in order
  of first reference in the procedure rows. Its proof has the same shape
  with `RELATION x y` in place of `MEANING PLAN x y`. The relation is a
  boundary contract; prove separately that the callee realizes it.

Form checks `ArchStart_NAME` and each `ArchStep_…`, combines the relations
and their proofs, and derives `ArchInvariant_NAME` using the induction rule
in [Invariant.form](../FormLang/Invariant.form). This covers arbitrary
finite paths from `BOOT`, including zero steps. No path-length bound or
termination proof is required. Coverage is compulsory **within** this
section's module. The model author still chooses a meaningful projection,
initial states and transition interpretations. For a claim about a running
machine, also prove initial membership and that every machine step maps to
a path in that relation. Merely naming a predicate cannot establish these.

### Scoped resources

Immediately after the named or inline `flow` of a cut-free procedure, a v2
profile may govern one argument with one row:

```text
resource PROC POS MODE 0xLEN [CALLEE ROLE ...]
```

`POS` is one-based. Use a positive canonical lowercase hexadecimal byte
length (at most 16 digits). Supply one role per direct callee in the
procedure row's order. For example, the following rows from the supervisor
must each follow the corresponding `flow`:

```text
resource platformUname 1 write 0x186 kCopy copy kZero clear userOk probe
resource fxTime 1 read 0x10 userOk probe
```

* `read` and `write` start denied. A `probe` must test the original base,
  exact length and mode (0 or 1). Only the nonzero outcome grants access.
  Both outcomes are checked. A zero-argument `revoke` kills the grant;
  comparing an old flag again cannot restore it.
* `own` supplies read/write authority on entry. Every returning path must
  consume the original base exactly once: call a unary `release` primitive
  or `handoff` to a unary `own` procedure of equal extent. The caller cannot
  access or spend the resource afterwards, even through an alias.
* `view` and `edit` supply read or write authority on entry. `lend` passes
  a fitting subspan to a unary procedure with compatible authority and
  retains the caller's authority. Calls to `own`, `view` and `edit` must be
  governed transfers, including across modules.
* `copy` writes a literal count from a static source, `clear` fills a
  literal count, and `frame` is a zero-argument preserving call. As with
  `probe` and `release`, calling a primitive in its prescribed role checks
  the use, **not** the implementation of that primitive.

The checker applies the generated body to the [capability
interpretation](../FormLang/Capability.form) and requires a checked
`ArchResource_PROC`. A direct load or store needs live authority in the
right mode. The address is the base, optionally plus one literal; offset
+ displacement + width must fit the extent **without** truncating carries.
Dynamic addresses, escaping tracked pointers and unclassified calls are
not supported. Both branch arms must pass except where comparing a probe
result to literal zero selects a known arm. This is a static discipline
for the tracked argument, not a run-time allocator or a proof of physical
non-aliasing, valid initial grants, or recursive progress.

Try [Owned.form](../examples/flow/owned/Owned.form) and its
[profile](../examples/flow/owned/Model.form). `clear` zeroes an owned
eight-byte cell, then retires the authority. Retirement is a no-op on the
cell. Skipping retirement violates the resource rule; storing one instead
violates the zero invariant even though the store is in bounds.

```sh
./form --check examples/flow/owned/Owned.form
python3 -B scripts/test-architecture-invariant.py ./form
python3 -B scripts/test-architecture-compose.py ./form
python3 -B scripts/test-architecture-resources.py ./form
```

## Dispatch by numeric key

Use `dispatch` to share a 9-bit lookup between proofs and system procedures.
Save this as `Paint.form`:

```text
dispatch Paint where warm : 2 7; cool : 3
```

The name starts with `A`–`Z` and each label with `a`–`z`. Both are 1–24
ASCII letters or digits, with no underscores. Give 1–40 nonempty groups
distinct labels. Separate groups with `;` and omit the final semicolon.
Write keys in decimal from 0 to 511 without signs or leading zeros. Keys
must strictly increase within each group and cannot recur in another.

In a sibling proof file, check both the numeric value and the group:

```text
import Paint
theorem seven : Paint_At Paint_K7 7 Paint_warm := Paint_Here Paint_K7
```

Only listed keys get names like `Paint_K7`. For `w : Paint_Key`,
`Paint_Here w` proves `Paint_At w (Paint_Value w) (Paint w)`, pairing
the value (`Paint_Nat`) and classifier result (`Paint_Tag`) by Leibniz equality.

In a separate system file, call `Paint` like any ordinary slot procedure:

```text
import Paint
system
proc classify key
local tag
tag = call Paint key
return tag
end
```

Group constants start at 1 in declaration order (`Paint_warm` is 1,
`Paint_cool` is 2). Unlisted keys and unsigned inputs ≥ 512 return
`Paint_Miss` (0). The proof checks the logical classifier, not the machine
lookup in `Paint_Table` or whether a handler receives the right key.

See [Routes.form](../scripts/kernel/Routes.form), [RouteLaw.form](../scripts/kernel/RouteLaw.form)
and [RouteProbe.form](../scripts/kernel/RouteProbe.form) for a larger example.

## Packed fields in a word

Save this as `Entry.form`:

```text
bitlayout Entry where live : 1; mode : 3; frame : 60
```

Fields pack from bit zero upward without padding or an `at` origin.
Use positive decimal widths without leading zeros, totaling at most 64 bits.
Reserve `size` and keep generated names distinct: `mode` and `mode_mask`
cannot both be fields. The checked numeral terms double as system constants:
`Entry_mode` is the starting bit (1), `Entry_mode_width` is the bit count
(3), and `Entry_size` is the total (64). Each field also gets a 64-bit mask under
one name for both proofs and system code, here `Entry_mode_mask`. Try `./form --assembly Read.form Read.s --unverified` with this sibling:

```text
import Entry
system
proc modeBits word
local x
x = word & Entry_mode_mask
return x
end
```

The mask is `0x000000000000000e`. This returns bits 1–3 in place, not a
number in 0–7. Load the containing word using a byte `layout` first if
needed. Bit positions carry no load/store width check. A proof about the
reflected intervals can establish disjointness, but does not itself verify
mask emission, the procedure, or a device's interpretation of those bits.

### Checking a mask and using it in code

In a declaration file, write one mask per line: `mask Name 0x...`
or `mask Name Left op Right`, with `&` (AND), `|` (OR) or `^` (XOR).
Each operand must be a 64-bit hex literal, an earlier `bitlayout` field's
`_mask`, or an earlier `mask`. Decimal literals, ordinary `const` and `def`
names are not operands. Name intermediate results rather than chaining.

For example, `Pte.form` puts present, write and user at bits 0, 1 and 2.
To reproduce the combination from `scripts/kernel/PageMasks.form`, save
this as `Proof.form` beside `Words.form` and `Pte.form` in `scripts/kernel`
and run `./form --check scripts/kernel/Proof.form` from the repository root:

```text
import Words
import Pte
mask pgUserRead Pte_present_mask | Pte_user_mask
mask pgUserWrite pgUserRead | Pte_write_mask
theorem small : WSame pgUserWrite 0x7 := wSelf 0x7
```

Use the same name in a sibling `Read.form`. Run
`./form --assembly scripts/kernel/Read.form Read.s --unverified` to inspect the result:

```text
import Proof
system
proc permissions word
local x
x = word & pgUserWrite
return x
end
```

`Words.form` calls the logical word type `W64`. A logical hex literal is a
closed function taking a type `X`, six selectors `b5` through `b0` of type
`X -> X -> X`, then `t` and `f` of type `X` for set and clear bits.
Read the **index** most significant bit first: `b5` selects the lower or
upper 32 bits, then `b4` selects a half of that range, down to `b0`.
Choose `wLo X` (first argument) for an index digit of zero and `wHi X`
(second) for one. Six lows read bit 0 and six highs read bit 63.

A uniform range collapses to `t` or `f`, even for the whole word. Thus
`0x1` has body `b5 (b4 (b3 (b2 (b1 (b0 t f) f) f) f) f) f`.
`WSame x y` compares the trees rebuilt by `wPack` from all 64 choices of
six actual low/high selectors. It does not require agreement on arbitrary
functions passed as selectors: a function need not return either argument.
`wSelf x` proves `WSame x x`. In `small`, the packed trees match by
reduction, so reflexivity suffices. This uses no new kernel rules or axioms
and does not verify the backend, emitted instructions or CPU behavior.

### Pure word functions

Use `word` to describe a logical `W64` function and a system procedure
with the same steps. Import the file from one system module to emit the
procedure there. As with `mask`, in a single file the `system` block
comes **first**, followed by the declarations. For example, the system
block can call a function defined by a later `word` line.

Try this standalone sibling of
`PageMasks.form` (do not also import `Leaves`):

```text
import PageMasks

word pgFresh perms where
  rights = perms << Pte_rights;
  marker = Pte_user_mask | rights;
  return marker
word pgDecode bits where
  field = bits >> Pte_rights;
  prot = 0x7 & field;
  return prot
word pgRoundTrip perms where
  entry = call pgFresh perms;
  bits = call pgDecode entry;
  return bits
theorem freshDecode (p : W64) : WSame (pgRoundTrip p) (wAnd 0x7 p) := by rfl
```

Write `word Name arg ... where`, zero to 32 single-assignment bindings,
then `return value` without a final semicolon. Give one to six arguments.
Separate tokens with spaces, including around `=` and operators. A `;`
can touch the preceding value. Use one line or indent continuation lines
with spaces. Use distinct names for the function, arguments and bindings:
an ASCII letter or `_`, then ASCII letters, digits or `_`, at most 63
characters total. Avoid `where`, `return`, existing masks and bit offsets.
Function names cannot start with `fk_`.

* `name = value op value;` takes `&`, `|` or `^`. Each value, including
  the return value, is an argument, earlier binding, declared mask
  (including a field mask) or `0x` followed by 1–16 hex digits.
* `name = value << count;` and `name = value >> count;` take a fixed
  decimal count from 0 to 63 without leading zeros, or a `bitlayout`
  field offset such as `Pte_rights`, not its `_mask`.
* `name = call F value ...;` counts as one of the 32 bindings. Supply
  exactly the one to six data values `F` expects, using the same operands
  as for `&`. Only an earlier `word` declaration (including an imported
  one) can be called, not the current function, a later function, a
  `proc`, policy, mask, `def` or global. A parameter or earlier binding
  named `F` hides the function. The new binding takes effect **after**
  the call, so `F = call F x;` can use the still-visible function.
  `call` is contextual, not a reserved identifier.

Each call becomes ordinary function application in logic and a SysV
procedure call in system code. For a borrowed file mapping, see
`pgViewEntry` in [Leaves.form](../scripts/kernel/Leaves.form): it calls
`pgFileEntry`, which calls `pgEntry`, then adds the borrow bit to the
file-tagged entry.

The same file separates merging rights from deciding whether to allow them:

```text
word pgJoined bits perms where
  old = call pgDecode bits;
  merged = perms | old;
  return merged
```

For a shared ELF page, `pgEdit` in [Pages.form](../scripts/kernel/Pages.form)
checks `PageAllowed` on the union, not just `perms`. The serialized edit
reads the same leaf rights at commit, so it can recompute `pgJoined bits perms`
for `pgPublish`. With a masked frame, `pgJoinDecode` states exactly what
the pure decoder reads back, even for arbitrary input words:

```text
theorem pgJoinDecode (x bits perms : W64) :
  WSame (pgDecode (pgPublish (wAnd Pte_frame_mask x) (pgJoined bits perms) bits))
        (wAnd 0x7 (pgJoined bits perms)) := by rfl
```

At concrete selector index `j`, a left shift by `k` reads input bit
`j - k`, a right shift reads `j + k`, and an out-of-range read gives zero.
Thus `freshDecode` recovers the low three bits for every input word at
all 64 indices. It does not prove that the machine procedure implements
the logical function.

### System-only constants

After `system`, combine two masks with `const NAME A | B` (OR), `A & B`
(AND) or `A ^ B` (XOR). Each operand must be an unsigned 64-bit decimal or
hex literal or an earlier global constant without a width. Locals and
width-checked offsets are not allowed. Name intermediate results instead
of chaining operators:

```text
const PtePresent 1
const PteWrite 0x2
const PteFlags PtePresent | PteWrite
const PteReadOnly PteFlags ^ PteWrite
```

The result has no width annotation and accepts none. It expands as `0x`
plus 16 lowercase hex digits (`0x0000000000000003` for `PteFlags`).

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
with `./form --kind elf examples/simd.form simd.elf --unverified`. It has no declarations to check.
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

A `def` is transparent and nonrecursive. Use `def` for a function returning data in `Type`.
A theorem needs a proposition in `Prop`, even when its inputs include types.
`forall (x : A), B` binds `x` in `B`. `A -> B` is nondependent. Application
by whitespace groups left. Parenthesize compound arguments. `Prop` is
impredicative. `Type` through `Type30` are distinct levels. The kernel
normalizes by capture-avoiding substitution. Type conversion also contracts
`fun (x : A) => f x` to `f` when `x` is not free in `f`, even for dependent
results. When comparing applications of the same function, it can ignore
arguments already checked as proofs of the same proposition. It does not
ignore propositions or data indices, identify logically equivalent types,
or discard arguments during substitution. No axioms or implicit arguments
are needed. Terms and proofs are erased.

The live dependent parser allows 4096 frames and a declaration header allows
4096 binders. These are separate ceilings, not a promise that both fit:
expanded binders contribute nesting, and token, term and reduction budgets
can run out first. Split large proofs into named lemmas.

In dependent terms, precedence from tightest to loosest is application,
`~` (`Not`), `/\` (`And`), `\/` (`Or`), `->`, `<->` (`Iff`). Binary
operators associate right. Each named head must be an earlier, unshadowed
global, not a built-in connective. With [Logic.form](../scripts/kernel/Logic.form)
as a sibling:

```text
import Logic
def Rule (P Q R : Prop) : Prop := ~ P /\ Q \/ R -> P <-> Q
```

Start a sibling module with `import Equality` to use [Equality.form](../FormLang/Equality.form).
Libraries may import siblings and use declarations that expand to definitions
and term proofs, but cannot supply program statements.
Each is read once per closure. Cycles, forward references and duplicate names
fail. Run `./form --check FormLang/Core.form` for a client.

### Symbolic universes in dependent terms

`Sort{0}` is `Prop`. `Type{v}` means `Sort{succ(v)}`, so `Type{0}` is
`Type`. Write each braced expression without whitespace. A level is `u`,
`v`, `w`, `z`, a decimal literal from `0` to `31` without leading zeros,
or a nested expression built with `succ(a)`, `max(a,b)` and `imax(a,b)`.
The literal limit does not bound the parameters. Parsing and checking still
have finite nesting, level stack, storage and reduction budgets.

```text
def Keep (A : Sort{u}) (x : A) : A := x
def Product (A : Sort{u}) (B : Sort{v}) : Sort{imax(u,v)} := A -> B
def Big (A : Type{u}) (B : Type{v}) : Type{max(u,v)} := A -> B
```

The four parameters range independently over all natural numbers. Each
name has one meaning throughout a proof frame, including imported globals.
A bare reference to `Keep` does not specialize `u` afresh: given only `B : Sort{v}`
and `y : B`, `Keep B y` fails because `v` need not equal `u`. Conversion
requires equality, not just an upper bound. Write `Keep.{v} B y` instead.

Attach `.{...}` directly to an earlier global (including an import), not
a local binder. Supply exactly one level per parameter used in the global's
type or body, including uses through transitive dependencies. Filter the
fixed order `u, v, w, z` to those parameters, regardless of first occurrence.
Substitution is simultaneous, so this swaps the levels:

```text
def fst (A : Sort{u}) (B : Sort{v}) (x : A) : A := x
def swap (A : Sort{v}) (B : Sort{u}) (x : A) : A := fst.{v,u} A B x
```

There is no universe unification. Empty or partial lists are invalid, and
`fst.{u,v} A B x` in `swap` fails type checking. An exact identity substitution
such as `Keep.{u}` reuses the checked global, just like `Keep`. When only
some levels change, earlier declarations that do not use them, even
indirectly, also stay shared. This is a syntax check, not a new conversion
rule: `max(u,u)` still requires expansion. Repeated nontrivial substitutions
can exhaust storage even for a short file. The ordinary checker checks the result.

In the [sharing regression](../scripts/test-form-source.py), each new theorem
calls the previous one twice at `.{u}`. With 12 layers the proof frame fell
from 507,335 actions in the earlier experimental 0.3.0 build to 443 in the local
0.5.0 build. Each additional layer in this
example costs 35 actions, so 64 layers take 2,263. These are checker input
sizes, not runtime instructions.

In [BurstLaw.form](../scripts/kernel/BurstLaw.form), `burstTags.{3,2}`
tracks the last channel with `Count` state. `burstTags.{1,2}` instead
accumulates payload obligations with `Prop` state. Both use `Count` values.

For `forall` and `->`, the result level is `imax(domain,codomain)`:
zero if the codomain level is zero, otherwise the maximum. Replacing
`imax` with `max` in `Product` fails at `u = 1, v = 0`. In `Big` both
levels are successors, so the zero case cannot occur. See
[BurstLaw.form](../scripts/kernel/BurstLaw.form) for nested arrows.

The kernel compares level functions exactly, not by sampling. It splits
assignments into 16 regions according to which parameters are zero. In
each region it writes each positive parameter as `1 + t` for its own
unbounded natural `t`. A level becomes the maximum of its value at all
`t = 0` and any present affine terms `t + c` (one per parameter, `c > 0`).
Successor increments each component and `max` combines them componentwise.
The baseline is zero exactly when the level is zero throughout the region,
so it decides the branch of `imax`. Conversion compares all 16 normalized rows.

```text
def assoc (A : Sort{imax(u,imax(v,w))}) : Sort{imax(max(u,v),w)} := A
```

Both levels are zero when `w = 0` and otherwise equal `max(u,max(v,w))`.
Form accepts this conversion. In the [replay regression](../scripts/test-term-replay.py),
Lean 4.36.0 rejected the corresponding kernel term: the levels were not
definitionally equal there. This one observation establishes neither
equivalence nor a superset relationship between the checkers.

Run `./form --check scripts/LevelLaw.form` for a separate proof by Leibniz
equality. [LevelLaw.form](../scripts/LevelLaw.form) proves `imax_assoc` for
an abstract join. It assumes `imax x zero = zero`, and for positive `y`,
`imax x y = join x y` and positivity of `join x y`. Join associativity is
required only for a positive final operand. Only `w` needs a proof that it
is zero or positive. This proves the conditional law, not the checker implementation.

### Omitting arguments in native Form

Put implicit binders first. You can group them as `{A B : Type} {x y : A}`,
but cannot add one after an explicit binder. A call inserts holes for the
leading implicit arguments. Use `@name` on an unshadowed global with implicit parameters, including
an imported one, to supply them yourself for that call:

```text
def uid {A : Sort{u}} (x : A) : A := x
def use (A : Type) (x : A) : A := uid.{1} x
def manual (A : Type) (x : A) : A := @uid.{1} A x
```

Both calls specify the universe. Only the first infers the carrier from
`x : A`. The names `@image`, `@payload` and `@source` remain reserved.

For a named declaration or typed local, an unbound `_` can stand for a
whole argument. If `_` is already in scope, it still names that variable.

```text
theorem keep (P : Prop) (h : P) : P := h
theorem again (Q : Prop) (e : Q) : Q := keep _ e
theorem partial (Q : Prop) : Q -> Q := keep _
```

Here the later explicit argument `e` has declared type `Q`, so matching
the domain `P` of `h` against `Q` fills the hole with `Q`. In `partial`,
there is no later argument. Matching the remaining `P -> P` against the
expected `Q -> Q` supplies `Q` instead. Neither rule invents a proof:
`keep _ _` cannot fill the second hole from the expected result alone.

The parser first uses later explicit arguments, including the known result
of a nested call such as `keep _ (keep Q e)`. For remaining holes on a
declaration's right-hand side it tries the expected result. It pairs lambda
binders with products and can pass an expected type down into an argument
by substituting the preceding arguments into that argument's declared type.
This works for named locals, globals and universe specializations, with
syntactically visible product binders. It matches first-order syntax, without
unfolding, conversion or general unification. Inference admits at most 4096
actual arguments and a materialized result under 192000 actions. Ordinary
action and matching work limits still apply.

When matching under function binders, Form shifts references back to
the call site. A solution cannot refer to a binder local to the matched
type. Unsolved holes fail, and ordinary checking still rejects wrong
arguments. No hole becomes an assumption or a new kernel operation.

In the kernel examples, [`everyPrefix h`](../scripts/kernel/Samples.form)
and [`wireInvariant p`](../scripts/kernel/WireLaws.form) recover indices
from the types of `h` and `p`. [BurstLaw](../scripts/kernel/BurstLaw.form)
infers the indices of `wireInvariant` from nested `WirePrefix_data` calls.

### Explicit scripts

```text
theorem pass (P Q : Prop) (f : P -> Q) : P -> Q := by
  intro (h : P); have a : P := h; apply f; exact a
```

An outer `:= by` builds a term. Use typed `intro`, `have` or `let`
(`let a : P := h`), and `apply f` to supply the remaining proof as the
last argument of `f`. Finish with `exact` and a term. Both local bindings check the value even if unused.
`have` leaves the name opaque while checking the body. `let` makes its
value available for conversion under later binders. For example, `h` has
type `P y` below because `y` reduces to `x`. Changing `let y` to `have y`
fails.

```text
theorem alias (A : Type) (x : A) (P : A -> Prop) (h : P x) : P x :=
  let y : A := x; have hy : P y := h; hy
```

At a term site, `let x := v; body` is a transparent abbreviation, not a
`by` tactic. Unlike typed `let` and `have`, it requires a use in `body`.
It is nonrecursive: `v` sees only the surrounding scope.

```text
def keepOuter (A : Type) (x : A) : A -> A :=
  let y := x; fun (x : A) => y
```

Each use inlines the exact actions for the value without capture, so `y`
returns the outer `x`. Replacing the body with `fun (x : A) => x` fails
because `y` is unused. This can shorten repeated `bitSplit` selectors as in
[`wReadPack`](../scripts/kernel/WordLaw.form), but materializing the value
and every copy counts against the term budget. It does not promise less work.

In a parenthesized result type, the nested `:=` binds the alias. The
`:=` after `)` starts the definition body, where `R` is no longer in scope:

```text
def result (A : Type) (x : A) : (let R := A; R) := x
```

`assumption` uses the most recent visible binder whose type matches the
goal syntactically, including compound types. It can follow `intro`,
`have`, `let` and `apply` of a local arrow. It compares identifier bindings,
not just their spelling. The general search allows 8192 tokens and 65536
rescan steps. It strips enclosing parentheses but does not unfold definitions
or solve by unification. Use `exact` when the match needs conversion.

```text
theorem earlier (P Q : Prop) (f : P -> Q) (h : Q) : P -> Q := by assumption
theorem project (P Q : Prop) : P -> Q -> P := by intro hp hq; assumption
```

For a leading sequence of arrows and explicit `forall` binders, one plain
`intro` can read the domains from the stated goal:

```text
theorem keep : forall (P : Prop), P -> P := by intro P h; exact h
```

Reuse the `forall` name (`P`) and choose a fresh name for the arrow (`h`).
Write both names in one command, not `intro P; intro h`.

With `Logic` as a sibling, finish a constructive propositional proof with
`tauto`. It can split conjunctions, reason by cases on disjunctions and
apply implications. For example:

```text
import Logic
theorem swap (P Q : Prop) (h : P /\ Q) : Q /\ P := by tauto
theorem contra (P Q : Prop) : (P -> Q) -> ~Q -> ~P := by tauto
```

Search builds a checked term, not a truth table. It cannot supply excluded
middle (`P \/ ~P`) for arbitrary `P`. Even constructive proofs can exceed
26 search frames or 512 search steps. Avoid `ZZ` names and give an
explicit term if search fails.

With the Leibniz `Eq` from `Equality`, use a complete outer script:

```text
theorem via (A : Type) (x y z : A) (h : Eq A x y) (k : Eq A z y) :
  Eq A x z := by rw [h, <- k]
```

`rw` chains 1–64 simple names for `Eq` or [EqN](../FormLang/Nat.form).
Prefix any step with `<-` to reverse it. The directed endpoints must line
up from start to finish. A single header equality can also rewrite inside
a binder-free application. Append these examples to the `Equality` client:

```text
theorem liftProp (A : Type) (x y : A) (P : A -> Prop) (h : Eq A x y) (hx : P x) :
  P y := by rw [<- h]; exact hx
theorem liftFun (A B : Type) (x y : A) (h : Eq A x y) (f : A -> B) :
  Eq B (f x) (f y) := by rw [h]
```

The first step changes the goal to `P x`, which `hx` proves. The second
uses congruence: rewriting `x` to `y` makes the two sides agree. This is
not a general rewrite under binders or in hypotheses.

`by rfl` checks convertible endpoints for `Eq A x y`,
`EqN x y`, `At x y` or `WSame x y` (after packing). Use atoms or parenthesized
terms as arguments, avoid `ZZ` in these declarations and append no commands.

For `WSame`, `by rw` chains 1–64 simple proof names at matching packed
endpoints only. It cannot rewrite inside an application or continue with
`; exact`. For example, with `Words` imported:

```text
theorem chainWords (x y z : W64) (h : WSame x y) (k : WSame z y) : WSame x z := by rw [h, <- k]
```

### Structures and inductive propositions

```text
structure Lease (P Q : Prop) : Prop where
  access : P; paid : Q
def State : Type := Prop
inductive Reach : State -> Prop where
  | pure (P : State) (x : P) : Reach P
  | bind (P : State) (x : Reach P) : Reach P
theorem start (P Q : Prop) (h : Lease P Q) : Reach Q :=
  Reach_pure Q (Lease_paid P Q h)
```

Both expand to functions, not runtime storage. Constructor binders can
group names: `(P Q : State)` expands to `(P : State) (Q : State)`.
Use distinct names that do not capture the shared domain. `Lease_mk P Q p q` builds
a pair. Structure parameters and independent fields can also share a type:
`access paid : P` expands to `access : P; paid : P` and takes two proofs
in that order. Count names after expansion: up to 16 parameters and 1–16
fields. Types use application, parentheses and arrows. Field types can
apply a family to numeral indices. In [WireLaws.form](../scripts/kernel/WireLaws.form),
`live : o -> ExactTicks 0 e` and `done : Not o -> ExactTicks 1 e` index
proofs by zero and one, not byte offsets. Later types may use earlier parameters,
never fields. The result is `Prop` or `Type1` through `Type9` (not bare
`Type`), with a selector returning into `Prop` or the preceding universe.

For a family ending in `Prop`, use the indexed form above. Give up to 26 index types (names
or `Type`) and 1–26 cases. Binder domains allow applications of names, `Prop` and
`Type` with up to 32 nested parenthesis groups. Each index takes one atom
or group, so `Reach (F (G P))` works with suitable `F` and `G`. Recursive
occurrences must head a fully applied domain, never hide inside an index.
Later types and indices cannot use recursive evidence. To consume `r : Reach P`,
apply `r` to a proposition-valued motive and one handler per case in order.
The `bind` handler receives the induction hypothesis instead of `x`.

For a reachability proof, name the invariant over the state indices.
Here the initial case supplies the invariant and the step preserves it
unchanged. These two proofs use the same fold:

```text
def Holds (S : State) : Prop := S
theorem safe (S : State) (r : Reach S) : Holds S := by
  induction r using Reach Holds with
  | pure P x => x
  | bind P ih => ih
theorem folded (S : State) (r : Reach S) : Holds S :=
  r Holds (fun (P : State) (x : P) => x) (fun (P : State) (ih : Holds P) => ih)
```

Use `induction h using F M with` as the entire outer `by` script. Give an
explicit theorem parameter `h` annotated directly with the previously
declared indexed proposition `F` applied to its indices, and a single name
`M` for the motive. Give every short constructor name once in declaration
order, then one name per expanded binder and `=>` followed by a proof term,
not a tactic script. Keep ordinary binder names exactly as declared. Each
recursive argument becomes a hypothesis of `M` at that argument's indices,
not the original evidence. Keep its name or choose a fresh one absent from
the family declaration and theorem parameters. Avoid repeated names within
a case, shadowing the motive, or hiding globals used by the family.

At the head of a branch proof, `.mk` applies `M_mk` to the original
constructor's **result indices** before the supplied fields. In contrast,
`ih.field` applies `M_field` to the **recursive argument's indices** and
then `ih`. Compare the two in `everyPrefix` from [Charges.form](../scripts/kernel/Charges.form):

```text
| leader a b g c r ih =>
  .mk (TickSum_left a b g ih.own) ih.children
```

Here `.mk` supplies `Accurate_mk (tick a) b (tick g) c r`, while `ih.own`
means `Accurate_own a b g c r ih`. Use a host supporting branch-head `.mk`
for `Charges`, `Deferred`, `RunLaw`, `TailLaw` and `WireLaws` in `scripts/kernel`.

For projection, use one unspaced dot on a recursive hypothesis of this branch only. Keep
the projector name free and avoid rebinding the hypothesis or names in its
indices. An earlier typed binder in the branch can block projection even
after its scope ends.

Use the manual fold for a computed scrutinee or an inline motive. Neither
form proves that actual machine transitions follow the modeled constructors.

Decimal counts, including generated byte offsets, denote Church iteration.
For a bare definition value of at least 64 in a job without symbolic
levels, the parser writes `16*q + r` with `0 <= r < 16` as a sixteenfold
step applied `q` times to the result of `r` ordinary steps. Nested literals
and jobs using level specialization retain direct iteration to preserve
binder depth. This is just lambda abstraction and application
with the same beta normal form. The proof frame changes, but its action
limit, kernel rules, contract text and executable literals do not.

Constructor domains and results accept decimal index atoms from 0 through
65535. They still need the right type. Here `Steps_start` alone cannot
prove `Steps 1`:

```text
def Count : Type2 := forall (X : Type1), (X -> X) -> X -> X
inductive Steps : Count -> Prop where
  | start : Steps 0
  | next (h : Steps 0) : Steps 1
theorem one : Steps 1 := Steps_next Steps_start
```

### Church data in Type1

```text
inductive Box (A : Type) : Type1 where
  | empty : Box A
  | put (item : A) (rest : Box A) : Box A
theorem extend (A : Type) (x : A) (r : Box A) (hr : Box_valid A r) :
  Box_valid A (Box_put A x r) := Box_valid_put A x r hr
```

`Box_fold A r B z f` returns a `B : Type`. It replaces `Box_empty A` by
`z` and each `Box_put A x rest` by `f x` applied to the folded tail.
For example, append this fold into `A` (not `Type1`):

```text
def first (A : Type) (r : Box A) (fallback : A) : A :=
  Box_fold A r A fallback (fun (x tail : A) => x)
```

The fold needs no guard, but structural induction does. Start with
`Box_valid_empty A` and pass evidence for each recursive field after the
constructor arguments, as in `extend`. Apply `hr` to a predicate on boxes,
a base proof and a step taking the item, original tail and induction
hypothesis. To prove a fold invariant, choose the predicate
`fun (t : Box A) => Q (Box_fold A t B z f)`. An arbitrary Church value
comes with no validity proof. This encoding adds no runtime datatype.

### Indexed Church data

An index can vary between the result and a recursive field. A parameter
before the colon stays fixed. For example, in [dialogue.form](../examples/dialogue.form)
`I` and `A` are fixed, but the initial state changes from `i` to `j` after a request:

```text
inductive Dialogue (I A : Type) : I -> I -> Type1 where
  | done (i : I) : Dialogue I A i i
  | ask (i j k : I) (next : A -> Dialogue I A j k) : Dialogue I A i k
```

`Dialogue_fold I A i k d R done ask` takes `R : I -> I -> Type` and returns
`R i k`. The `ask` handler receives `i j k` and a function `A -> R j k`.
To prove `Dialogue_valid` for an `ask`, give `Dialogue_valid_ask` the
constructor arguments and a proof for **every** answer `a` that `next a`
is valid at `j k`. Induction supplies the corresponding pointwise hypothesis.
Run `./form --check examples/dialogue.form` in the checkout to check that
following any valid dialogue with a fixed answer reaches its declared end.

Changing a type index allows nested recursion. Here the `grow` case takes
a tree of pairs rather than a tree of single elements:

```text
inductive Pair (A : Type1) : Type1 where | mk (x y : A) : Pair A
inductive Perfect : Type1 -> Type2 where
  | leaf (A : Type1) (x : A) : Perfect A
  | grow (A : Type1) (rest : Perfect (Pair A)) : Perfect A
```

* Data may end in `Type1` through `Type9`. The fold's result family returns
  into the preceding universe. Use up to 64 fixed parameters, 26 indices
  (each domain a name or sort), and 1–26 constructors. Index arguments are
  atoms or parenthesized expressions, including decimal `Count` indices.
* Ordinary fields admit applications, arrows and earlier nonrecursive
  fields. A recursive field must end in the fully applied family with its
  original parameters, optionally after up to 26 arrow domains. The family
  cannot appear in an arrow domain, inside another constructor like
  `List (Tree A)`, or inside an index. Later types cannot depend on a
  recursive field. These restrictions keep the generated fold well scoped.
* As with unindexed data, the elaborator emits only ordinary definitions.
  Generated names use `Family_` and internal binders reserve `__fk_`.
  Constructor validity proofs and all uses of the fold go through the same
  checker. No Church encoding generates instructions or allocates storage.

### Porting explicit terms

For tactic-heavy modules, [port a theorem inventory](LEAN-REFERENCE.md#port-a-theorem-inventory)
from elaborated proofs instead. See the reproducible
[ResidentAgenda port](../FormLang/ResidentAgenda.form).

`./form --port Keep.lean Keep.form` translates a standalone file of explicit
`def` and `theorem` declarations and checks the result as Form. Start each
at column zero and indent continuations. For example:

```text
theorem keep (P : Prop) (h : P) : P := by exact h
```

For symbolic levels, start the file with one `universe` line listing
distinct names from `u`, `v`, `w`, `z`. For example:

```text
universe u v
def big (A : Type (max u (v+1))) : Type (max u (v+1)) := A
def prod (A : Sort u) (B : Sort v) : Sort (imax u v) := A → B
def num : Sort 2 := Type 0
```

The header disappears. The output uses `Type{max(u,succ(v))}`,
`Sort{imax(u,v)}` and `Sort{2} := Type{0}`. After `Sort` or `Type`, use a
declared name, a literal `0` through `31` without leading zeros, or a
parenthesized level such as `(a+1)`, `(max a b)` or `(imax a b)` with
level expressions in place of `a` and `b`. Keep each level on one line
within the parser's 20-frame nesting and finite storage limits. Undeclared
levels and malformed expressions fail translation. The same bounded level syntax
works in explicit argument lists. For example, run
`./form --port Pair.lean Pair.form` on this standalone file:

```text
universe u v
def fst (A : Sort u) (B : Sort v) (x : A) : A := x
def checkPair (A : Sort u) (B : Type v) (x : A) : A := fst.{u, (v + 1)} A B x
```

The call becomes `fst.{u,succ(v)} A B x`. Form checks the translated
[use-site arguments](#symbolic-universes-in-dependent-terms) before writing
output. Bare references retain shared parameters.

For logical terms, write `True`, `False`, `¬`, `∧`, `∨`, `→` and `↔`
and supply the proposition arguments explicitly. For example, port this
as a standalone file without `import Logic`:

```text
theorem inject (P Q : Prop) (p : P) : P ∨ Q := @Or.inl P Q p
theorem both (P Q : Prop) (f : P → Q) (g : Q → P) : P ↔ Q := @Iff.intro P Q f g
```

The bridge supplies Form definitions. Other explicit heads include
`@True.intro`, `@False.elim`, `@And.intro`, `@And.left`, `@And.right`,
`@Or.inr`, `@Iff.mp` and `@Iff.mpr`. For `h : P ∧ Q`, you can also
write `And.intro (And.right h) (And.left h)` to prove `Q ∧ P`.
Ordinary `Iff.intro`, `Iff.mp` and `Iff.mpr` likewise generate two
proposition holes. Do not mix these generated holes with a standalone
source `_` in the same file. `True.intro` needs no holes.

For a constructive existential, give one typed witness binder per `∃` and
pass the carrier and predicate explicitly to the proof heads. Port these
together as a standalone file:

```text
theorem witness (A : Type) (P : A -> Prop) (x : A) (h : P x) : ∃ y : A, P y := @Exists.intro A P x h
theorem eliminate (A : Type) (P : A -> Prop) (R : Prop) (h : ∃ (x : A), P x) (k : ∀ (x : A), P x -> R) : R := @Exists.elim A P R h k
```

Use a simple carrier name such as `A : Type`, not a grouped binder or an
inferred domain. The bridge supplies `Exists`, `Exists_intro` and
`Exists_elim`. Introduction packages `x` with `h : P x`. Elimination
requires a continuation for every witness and proves `R : Prop`. It does
not extract data into `Type`.

`by exact h` becomes `h`. Use explicit binders, applications, `forall`,
arrows and `fun`. The bridge can also translate these standalone declarations:

```text
theorem go (P Q : Prop) (f : P -> Q) : P -> Q := by
  intro x; apply f; assumption
theorem reflSelf (A : Type) (x : A) : x = x := by rfl
theorem fwd (A : Type) (x y z : A) (h : x = y) (k : y = z) : x = z := by rw [h,k]
```

`go` builds `fun (x : P) => f x`. Untyped `intro` reads an outer arrow or
single same-name `forall` from the result, not a goal inferred after `apply`
or a typed introduction. `intro (x : P)` supplies the annotation directly.
Terminal `assumption` uses an introduced name, not a search of the header.
For `x = y`, use named variables of the same explicit carrier `A : Type`.
The bridge supplies one Leibniz `Eq` definition and translates reflexivity
or a chain with matching directed endpoints and carrier. Use Lean `←` for
a reverse step. For example, port this as a separate file:

```text
namespace Demo
section
variable (A : Type) (x y z : A)
private theorem chain (h : x = y) (k : z = y) : x = z := by rw [h, ← k]
end
end Demo
```

`chain` gets all active `variable` groups as explicit leading binders.
Use simple, binder-free signatures and use every prefix name, including
through later domains. Put equality hypotheses on the declaration itself.
`end` restores the previous variables. Open namespaces before declarations
and close them at the end. Sections scope variables, but namespaces and
`private` do not qualify or hide output names. Choose distinct names.
For a standalone example with implicit parameters, port these together:

```text
def fst {A B : Type} (x : A) (y : B) : A := x
def both (A B : Type) (x : A) (y : B) : A := fst x y
```

`--port` preserves leading implicit groups on declarations, explicit
calls such as `@fst A B x y`, and whole argument holes such as `keep _ e`
from [the native example](#omitting-arguments-in-native-form). Form checks
the translated calls using the same named evidence rule. Do not put an
implicit group after an explicit one or use `_` as an arbitrary Lean
metavariable. Imports and axioms remain outside the bridge.

#### Slow conversions: pin the reduction with eq_subst

When a proof term's type only matches its goal after a recursor or a
function defined by a recursor reduces, the checker may unfold the
surrounding definitions first and spend seconds comparing large terms.
Measured: in `FormLang/KPartition.form` the nil case of `kq_project`
was checked directly as `h : KqAgree i m0 s` against
`KqAgree i m0 (kqReplay (kqSolo i qnil) s)`. That one lambda took about
20 s. Stating the reduction as a separate `eq_refl` lemma
(`kq_replay_nil : Eq BtMem s (kqReplay (kqSolo i qnil) s)`) and
transporting `h` with `@eq_subst` brought the whole file back to about
2 s. If an otherwise trivial case is slow, bisect by truncating the file,
then move the definitional step into its own small equation.

### Exporting a term frame

Run `./form --proof-frame Keep.form Keep.bin` after porting. Use
`./form --proof-frame --reference Keep.bin Keep.form Again.bin` to require
byte equality. Export checks the module and its imports before writing the
complete term action stream (8 MiB limit). Program code is checked but not
included. Non-term proof claims prevent export rather than being skipped.

The little-endian 64-bit count precedes that many pairs of 64-bit words,
including the final `(8, 0)` action. Independent replay checks the encoded
terms, not source translation, program behavior or the compiler. Comparing
reference bytes is not independent proof checking.

### Emitted instructions

Only a root with a program can quote its normalized source (`@source`),
Form ISA fields including padding (`@image`) and RV64 payload bytes
(`@payload`). Libraries can take these values as parameters. Try the
[operand swap](../README.md#quickstart), then `./form --kind elf FormLang/ReflectedCopy.form copy.elf`.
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
