# Compiling Form

Use the [Linux x86-64 host](FORM-HOST.md) from a trusted checkout.
Choose fresh paths: success can replace the destination.

```sh
./form --kind serialized FormLang/ReflectedCopy.form copy.ser
./form --kind rows FormLang/ReflectedCopy.form copy.bin
./form --kind elf FormLang/ReflectedCopy.form copy.elf
```

These produce prefix Sys words, Form ISA records and a bootable
[RV64 ELF](FORM-ELF.md). Compilation checks and erases supplied proofs,
without running or optimizing the [program](FORM-LANGUAGE.md). Ordinary
compilation requires [proof linkage](FORM-LANGUAGE.md)
by default. For scalar ELF and direct x86-64 objects, the host also
[checks the pending bytes](FORM-HOST.md#checking-emitted-code).
[Release certification](RUNTIME-RELEASE.md) is separate.

## Scalar translation

[registers.form](../bootstrap/registers.form) numbers names from zero in
declaration order. Each statement reuses scratch slots above the names.
Each literal, load and arithmetic operator emits a record. The final
operation writes the destination directly. Insufficient scratch rejects
the program instead of spilling. Labels mark record positions. Named
programs serialize as one assembly node (`4`, row count, rows).
[Raw Sys](#checked-sys) bypasses this frontend.

Save this as `self.form` and run `./form --kind rows self.form self.bin`:

```text
registers x y
x = x
theorem kept : out0 = in0 by affine
theorem cleared : out2 = 0 by affine
```

Even a self-copy emits two rows of four little-endian u64s: `0 2 0 0`
loads zero into scratch r2, then `1 0 0 2` adds r0 and r2 into r0.
Deleting the copy changes the scratch result and cost. `by affine` checks
straight-line immediate loads and adds modulo 2^64 on the emitted rows.
An unrelated `by term` proof certifies nothing about them.

### Check RV64 boundary encodings

Run `python3 -B scripts/check-native-encoding.py` from the checkout. The
[Form proofs](../scripts/native-encoding/) bound both the instruction list
`liS` and the encoded word list `liW`: **one to eight** words for every
unsigned 64-bit operand. The value `0x123456789abcdef0` needs all eight
under this lowering. This is not a minimum across other encoders.

The gate checks the B and J field equations and their signed offsets. It
also compiles two programs with exact `@image` and `@payload` proofs:

- Nine loads include both sides of the signed 12-bit boundary, the high
  sign bit and the eight-word case. Two identical one-row backedges then
  cover different distances in the ELF: 32 and 4 bytes.
- Two forward branches advance 2,048 bytes, where B and J put immediate
  bit 11 in different places. A final branch at word 1,024 goes back to
  the start of the payload, the most negative B displacement.

Python supplies the reviewed cases, quotes their expected bytes and checks
publication. A [separate Form check](../scripts/kernel/machine/check.sh)
checks the actual scalar ELF files against the emitted rows. Changed rows,
stale bytes, both out-of-range B offsets and a flipped branch bit must fail.
The minimum J displacement is checked in Form, not exercised by these
small ELFs. These examples do not prove that the host implements the
encoder for every input.

## GPU kernels

Use `./form --kind opencl FormLang/GpuExample.form group.cl` for
[SPMD device code](FORM-GPU.md). This is a typed Form declaration target,
not a reinterpretation of SIMD rows. Each work-item has private registers.
The host authenticates the `Gpu` import prefix, checks the actual kernel's
phase witness and rechecks the literal OpenCL bytes before publication.
There is no unchecked mode or CPU fallback. Device compilation and enqueue
are outside the Form compiler.

## Integer SIMD

Put `vectors a b c` immediately after `registers ...` (0 to 26 scalar
names, 1 to 16 vector names, all distinct). Each vector has four unsigned
64-bit lanes. Write one operation per assignment. Binary operands must
both be vectors. The destination may alias either input. Addresses,
conditions and loop control stay scalar.

| Example | Effect | Opcode |
|---|---|---|
| `vectors a b c` | Zero all declared groups once, before labels | 16 |
| `c = a`, `c = ~a` | Copy, complement | 17, 18 |
| `c = x`, `c = 42` | Broadcast scalar register or decimal word | 19 |
| `c = [p + 4]`, `[p] = c` | Load or store four consecutive words, low lane first | 20, 21 |
| `c = a + b`, `c = a - b`, `c = a * b` | Wrap per lane modulo 2^64, including subtraction | 22, 23, 24 |
| `c = a & b`, `c = a \| b`, `c = a ^ b` | Bitwise AND, OR, XOR | 25, 26, 27 |
| `c = a << b`, `c = a >> b` | Logical shifts by the low six bits of each count | 28, 29 |

Transfers start at **word indices** `0..4092` or `4608..16777212` inclusive.
Invalid single literals fail assembly. Every transfer checks the computed
index before scaling by eight and traps with `ebreak` on a bad span. This
excludes UART and out-of-range words, not unowned or inaccessible RAM.

```sh
./form --kind elf examples/simd.form simd.elf --unverified
./form --kind rows examples/simd.form simd.bin --unverified
qemu-system-riscv64 -M virt -m 256M -bios none -nographic \
  -cpu rv64,v=true,vlen=128,elen=64 -kernel simd.elf
python3 scripts/test-simd-native.py -v
```

This development example has no proof declarations and vector ELF emission
is outside the scalar validator. These tests require Python 3 and `qemu-system-riscv64` on `PATH`.
The [loop](../examples/simd.form) stores `11, 21, 31, 41, 51, 61, 71, 81`
at words 32 through 39. The monitor prints a retirement count. The Python
suite inspects stopped RAM in QEMU at VLEN 128, 256 and 512 and compares
both compilers. Running vector code requires RISC-V V 1.0, writable
`sstatus.VS`, `e64,m2` and VLEN at least 128. Setup checks VL = 4.
Group `i` starts at `v(2*i)`. No masks or tail elements are used.

**Encoding.** Rows are `opcode destination left right`, with unused fields
zero. Setup puts the group count in field two. Stores put the source there.
Broadcasts and transfers name a scalar register in field three. The assembler
reserves one fence per native word: `10 + group count` for setup, eight per
transfer and one otherwise. These consume assembly space. [simd.form](../bootstrap/simd.form)
checks relocation and patches equal-width spans, rejecting jumps into their
interiors. Public offsets count compact rows. Quotes see no placeholders.
Raw scalar Sys, scalar replay and `by affine` do not consume vector rows.

**Proof scope.** Lean's [VectorMixed](../FormLang/Simd/VectorMixed.lean)
connects legal plans to packed rows and patched bytes. Under `Entry` (GP
base and vector support), stable fetch and no interference, `Correct.simulate`
transfers finite paths. Reversing termination or unbounded execution also
requires reachable scalar accesses to target RAM (`ScalarRAM`). This model
does not by itself verify the named assembler, running patcher or boot.
The [ordinary host proof](M1-IO.md#compiler) composes those stages with
[actual fetch and store traces](../FormLang/Stage2/ProofVectorLiveFrame.lean)
through normal retirement and the first pending instruction. It does not
model partial effects of faulting vector stores or delivery of a trap.

## Image reflection

In a root with a nonempty program, use these term atoms in definitions,
statements or witnesses, including with `--check`. Libraries take them as
parameters. The values come from the current invocation, not external input.

| Atom | Contents | Decoder |
|---|---|---|
| `@source` | Normalized program before assembly, without imports and proofs | [foldBytes](../FormLang/ByteFold.form) |
| `@image` | Ordered four-word rows, including padding | [prDecode](../FormLang/ProgramImage.form) or [imageWords](../FormLang/ImageWords.form) |
| `@payload` | Little-endian ELF bytes from `0x5000` through EOF, including ECALL, requiring successful lowering | `foldBytes` |

The folds put the first row or byte outermost and retain zeros. Words use
shortest binary with the low bit outermost (`z` for 0, `even (odd z)` for 2).
Expansion consumes kernel resources. For whole-image admission, put the
first `@image` directly in the transport theorem or the
[semantic theorem](FORM-LANGUAGE.md#executable-semantics), not an earlier `def`.
Bind other reused quotes once and avoid converting large literals to unary `Count`.

**Why a name is not evidence.** For a semantic claim the
[parser](../bootstrap/parse.form) records the head global and theorem at
the boundary between its type and witness. It requires the direct application
of that global to a later, already defined specification and the first
program quote. [Admission](../bootstrap/proofs.form) authenticates the
ordered kernel actions through the selected semantic predicate, including
all the definitions it uses. It then requires successful term checking and an empty transitive
axiom mask for the theorem. Neither a similarly named local definition nor
a change to both the interpreter and the specification qualifies. A hash
identifies the interpreter; the checked term proves the behavioral claim.

Each prefix is pinned independently. For example,
`./form --proof-frame FormLang/ProgramResult.form result.frame` exports
the actions up to and including `Returns`.

| Last global | Global count | Action pairs | Digest row in `bootstrap/host.txt` |
| --- | ---: | ---: | ---: |
| `Satisfies` | 406 | 32,466 | 764 |
| `Returns` | 410 | 32,665 | 766 |
| `Finishes` | 412 | 32,765 | 768 |
| `Within` | 424 | 33,032 | 769 |

An action `(tag, arg)` encodes as two bytes `(tag + 32*(arg >> 8), arg & 255)`,
with checked tags at most 20 and operands below 512. Each digest covers
these bytes, not the frame length. [The regression](../scripts/test-program.py)
computes the SHA-256 pins independently and tests altered interpreters.
Changing the canonical semantics requires reviewing the change, updating
the affected pins and rebuilding the host. User specifications and witnesses
are checked, not pinned.

[ReflectedCopy.form](../FormLang/ReflectedCopy.form) checks all three:

```text
@source   registers src dst\ndst = src            (one LF, no final LF)
@image    (0, 2, 0, 0) (1, 1, 0, 2)
@payload  93 03 00 00  33 83 72 00  73 00 00 00   (ADDI, ADD, ECALL)
```

`reflected_chain` uses a grammar of two distinct three-letter lowercase
names and one copy. It constructs Form execution from the rows and decodes
the quoted bytes. Given matching natural inputs in r0 and x5, r1 and x6
receive that value, r2 and x7 become zero and other registers are preserved.
`reflected_world` fixes every finite maximal result at PC 2 after two
retirements under silent delays, faithful retirements and finite response.
`reflected_build` constructs the reference file given source availability,
I/O and rename. `reflected_publish` covers every successful modeled suffix
read and preserves the prior file on failure. This still trusts host
quotation and the checker. See also the [checked Sys ADD](FORM-ELF.md#checked-sys-add).

## Checked Sys

The [parser](../FormLang/SysParser.form) consumes one complete prefix
statement. `a` and `b` below are substatements. Other operands are decimal
numerals. `ser` writes the tag, then fields in source order, with a full
four-word record after tag 0.

| Prefix | Meaning | `ser` tag |
|---|---|---|
| `L d n`, `P d x y`, `M d x y` | Immediate, add, saturating subtract into `d` | 0 |
| `R d x`, `T x v`, `F` | Load from word indexed by register `x`, store `v` there, fence | 0 |
| `S a b` | Run `a` then `b` | 1 |
| `I r a b` | Run `a` if `r` is zero, otherwise `b` | 2 |
| `W r a` | Repeat `a` while `r` is nonzero | 3 |
| `A n` then `4*n` numerals | Inline `n` scalar records, including `A 0` | 4 |

[Canonical records](../FormLang/SysCanonical.form) use opcodes 0 to 5 for
`L P M R T F` in order, operands as above and zero padding. `6 r s m`
branches on zero and `7 s m 0` jumps. Count `m` rows from the instruction
itself, forward (`s=0`) or backward (`s=1`, `m>0`). `8 d x k` and `9 x v k`
load and store subwords at byte addresses (tag `k` = 0, 1, 2 for 1, 2, 4
bytes). Scalar RV64 lowering excludes these last two.

The modeled lexer groups adjacent digits, allows leading zeros and treats
non-keyword, non-digit codes as separators. [SysExamples](../FormLang/SysExamples.form)
parses `L01,42` and serializes it to `0 0 1 42 0`. `L12` lacks an operand
and `FF` has trailing input. **The CLI rejects the comma.** In a `.form`
file use `L 01 42` instead.

* For generated character codes and `SysThreshold q` (`10*q+6 = 2^64`),
  [sys_source_iff](../FormLang/SysSource.form) equates `SysChecked` with
  complete parsing and every numeral below 2^64. The scanner checks before
  accumulation: prefix below `q`, or equal with next digit at most 5.
* `sys_write_exact` fixes `ser a` at base `p` and exclusive end
  `p + wordLen (ser a)`. For `N` characters there are at most `N` tokens
  and `N` instructions, `5*N` serialized and `4*N` assembled words.
  `SysAdmit` adds nonzero bytes and `N <= 2^17` excluding the NUL.
  `sys_admitted_image` establishes word fit even for generated jumps,
  not jump safety, register placement or execution.

## Static work from the image

[ProgramChargeLaws](../FormLang/ProgramChargeLaws.form) proves that the fee of
a successful `prStep` depends on its opcode, not the data. This covers the
scalar and vector operations and **both** outcomes of each conditional.
`pcComplete` and `pcSound` relate finite runs to the sum of `pcAt` at the
visited PCs, with multiplicity. [ProgramTotalLaws](../FormLang/ProgramTotalLaws.form)
applies this accounting to `Finishes`. The operand values can still affect
which rows are visited, whether an access is allowed, and termination.

The [report](FORM-HOST.md#inspect-work-without-running-a-program) reads
that same checked image and optional validated native translation. It is a
static analysis, not a proof-producing optimizer. [Tests](../scripts/test-cost.py)
feed the printed logical fees back through the Form checker for all 24 opcodes.
[Object tests](../scripts/test-cost-native.py) independently check disassembly.
Those tests do not prove the reporter or every target decoder correct.
Use `Satisfies` to require an exact price or [`Within`](FORM-LANGUAGE.md#set-one-budget-for-different-paths)
to bound each charge. For a bounded program [`prTightExact`](../FormLang/ProgramTight.form)
recovers a `Satisfies` theorem on the same `@image`. This is the bill
used by the [machine proof path](MACHINE-PROOFS.md#costed-program-transfer),
not the permitted maximum.

### Program model and proof closure

`--model` expands the cost report with the admitted `@image` rows. Decode
its four words per PC as unsigned 64-bit values, little-endian on disk.
[ProgramAccount](../FormLang/ProgramAccount.form) relates a fuel-limited
trace from PC zero to the decoded image, traffic, live bounds and operand
uses. Only successful visits enter the prefix bill. A failed attempt is
separate, and running out of fuel does not establish termination or failure.
This is modeled work, not a measurement of physical traffic or time.

[ModelIndex](../FormLang/ModelIndex.form) lists the proof imports covered by
[the audit seal](../bootstrap/audit.form). The index and indexed sources
are bound by a compiler-pinned SHA-256, not just a user-supplied manifest.
That check identifies the reviewed proof inputs, not a proof that every
physical effect is modeled or that a printed report is a certificate.

### From a system statement to a work graph

Ordinary x86-64 system statements use 47 [Form recipes](../FormLang/SystemRecipe.form)
in the [host resource](../bootstrap/host.txt) (753–759 and 770–809).
They are terms, not assembly strings. For example, an addition uses three
fragments:

```text
782 qC so_k so_l (qE so_b so_c qN)
783 qO so_A qN
794 qO so_m qN
```

`qC` selects a slot read (`k`) or a literal (`l`) for the left operand;
`qE` does the same for the right. `qO` always issues its operation.
`qN` stops the fragment. With a slot and a literal, the result is
`kcAm`: two reads of operands, an add and a writeback. A literal does
not read RAM. A label contributes no operations.

The [emitter](../bootstrap/procemit.form) sends each selected operation to
its instruction renderer and to the row's operation sequence. The
[architecture pass](../bootstrap/architecture.form) checks the inverse rule
on the full shape, including both operand alternatives. It ignores a fixed
NOP only for behavior. The [procedure pass](../bootstrap/procs.form) checks
that rescanning the assembly recovers the exact selected operations and
ticks. The same sequence supplies `ops=` and the ticks charged by `ArchRun_`.
A row may contain at most nine instructions; the compiler rejects overflow,
not a truncated prefix. The renderer, parser and mapping of source tokens
to slots remain compiler code. The normal [linked proof](MACHINE-PROOFS.md#linked-work-evidence)
checks the recipe terms and the resulting image separately.

The compiler retains the resolved targets and actual frame allocation.
The [driver](../bootstrap/driver.form) answers
[`--cost`](FORM-HOST.md#system-work) after architecture checks. Since 0.7.0, even without
`--architecture`, the driver pins the parsed v2 profile and ordered names
for peer replay. A missing or invalid sibling blocks even a query that never
calls it. This applies to checking, frame export, assembly and reporting.
`--assembly-set` requires an explicit v2 pin and emits the checked modules
in one invocation. [`--model`](FORM-HOST.md#system-work) exposes the assembly
bytes before the ledger, not a proof of external assembly or linking.

Verified v2 replay checks each raw entry against the machine catalog and
type-checks its five [contract predicates](FORM-LANGUAGE.md#external-contracts-v2) in the defining
module. This checks the assumption's form, not the raw code's behavior.
For each trusted entry in the whole profile, `--check`, `--proof-frame`,
`--assembly` and `--assembly-set` print `assume NAME ARITY PRE READ WRITE RETURN FAIL`
to stdout. `--model` sends these notices to stderr to preserve framed stdout.
`--cost` still checks the contracts but prints only the work ledger.

Each row contributes its local instructions plus its callee (if any)
and one successor, or no successor at return. Postorder evaluation shares
suffixes, not visits. Alternatives take the smaller lower and larger upper
bound. A single deterministic returning arm and a single arm that returns
to the same test give a base and a stride. Each callee on that walk must
have one fixed price. Stack composition uses the maximum child peak plus
the current activation, not a sum across siblings. A local back edge does
not push a frame. Recursive calls and raw interfaces cannot be assumed free.

The graph holds up to 65,536 rows across the request, subject to the
ordinary compiler limits. Oversized graphs fail. A price at or above
`10^18` becomes symbolic instead of wrapping; so do unresolved calls and
more complicated cycles. The equations remain available. The [kernel
build](MACHINE-PROOFS.md#linked-work-evidence) separately checks the
linked graph and the numeric summaries it publishes.

## Source, machine and cost

The Form statement proofs use unbounded natural arithmetic, not wrapping u64s.
Reads are relations, not necessarily total functions. `IsCount` supplies
numeral induction. `NZReg` denies a zero read. [compile_run](../FormLang/Compiler.form)
takes a terminating `Eval a s t x` to `MRun (compileStmt a) s t x` from
zero to the exact image end. It preserves state and all five charges:
instructions, loads, stores, branches and flushes. Each test or jump costs
one instruction and one branch. An `ifz` lays out test, nonzero arm, jump,
zero arm. Loops end with a jump back to the test. `compile_correct` works
at any natural placement with `CodeAt`. `link` composes two runs.

`WireStmt` restricts abstract operations to encodable ones. `compile_wire`
yields a `Packed` image. `decode1_encode` recovers wire instructions, not
arbitrary input padding. `BinaryRun` fetches four words per row from fixed
instruction memory separate from evolving data. `At` requires unique reads
of covered words. `fetchW_load_exact` proves lookup after `loadImg` at a
natural base, including out-of-bounds indices. `sys_text_binary` lifts a
supplied evaluation directly from parsed text.

## Backward simulation

[compile_complete](../FormLang/Backward.form) recovers an evaluation rather
than comparing with a given one. `compile_iff` equates `Eval` and `MRun`
under `AsmWF`. `binary_iff` adds `WireStmt` and `At` for the assembled
words. `loaded_iff` instead overlays them on arbitrary memory at a natural
base. No completed source run then means no completed target run, without
distinguishing divergence from getting stuck.

Only reversal needs confinement. Every inline block, even in a skipped arm,
must be an `Image` satisfying `BlockWF`: every decided step has a natural
local displacement base and lands inside the block or at its end.
[BackwardEscape](../FormLang/BackwardEscape.form) shows why. In the valid
Sys statement `S A 1 7 0 2 0 F`, the isolated jump misses its block end
at 1. Compiled together it skips the fence and completes at 2.

## Stage1

[stage1_build](../FormLang/StageSpec.form) proves a terminating build for
`IsStmt a` given `ser a` at `src`. Its output at `dst` is exactly
`assemble (compileStmt a)`. Both addresses need `IsCount`, not disjointness.
`HostABI` uses word indices 2^20 and 2^21. `stage1_spec` supplies
`CompilerSpec` for all `WireStmt` inputs. `sys_checked_build` uses such a
compiler and constructs the input from validated Sys text.

[stage1_generations](../FormLang/StageGenerations.form) fetches the next
compiler from the self-build's **final memory**. Its data state must hold
the next input. `stage1_transfer` instead assumes that compiler image.
[BootBuild](FORM-HOST.md#follow-a-proof) constructs the input for admitted clients.
`Executes` transfers a supplied application run with its own cost, not a
termination guarantee. The proof concerns modeled memory, not a host file.

[optimal_on_isa](../FormLang/CompilerOptimal.form) transfers a **given**
componentwise optimum over `WireStmt` rivals to all `Packed` rivals meeting
the same total specification. `asm` embeds each machine rival as source.
See [the cost model](FORM-MATH.md). This is not hardware optimality.

Check native roots individually, without Lean. The optional Python/QEMU
replay test compares the shipping stage1 serialization to the proof subject.

```sh
for m in SysExamples SysBridge SysCompileText CompilerLoadExact Backward \
  BackwardEscape StageGenerations StageTransfer SelfHostExact; do
  ./form --check "FormLang/$m.form" || exit 1
done
python3 scripts/test-replay-native.py -v
```
