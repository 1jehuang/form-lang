# Machine-code proofs

> Use Form for new proofs and builds. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)).

Form checks **fetched execution from the loaded kernel entry** as well as
**linked x86-64 statement traces, scalar SysV objects, scalar RV64 images
and mixed RV64 payloads** in the kernel build. The legacy checks cover
additional targets and execution properties.
These are not a claim that Form already checks the entire proof chain.
Rejection is not a proof of a compiler bug.

There are two distinct questions:

* **Did the compiler preserve the program?** For the leaf targets the
  program is the serialized Form ISA and the arguments describing the ABI.
  For linked system code it is the declarations and statements read from
  the input modules. The theorems below cover these translations.
* **Is the program itself correct?** In particular, does every source path
  respect the ABI and memory contracts, enforce every syscall's policy and
  isolate processes? The translation theorem does not prove that.
  The normal build separately checks [text integrity from modeled boot](#from-modeled-boot-to-every-machine-prefix)
  and [socket loan safety after initialization](#socket-loan-lifetime).
  They apply to the same linked kernel under explicit memory, caller and
  interrupt contracts. See [the remaining whole-machine obligations](COMPLETION.md).

## Native linked x86-64

Both modes of [the publisher](../scripts/kernel/build.sh) invoke the
[Form proof driver](../scripts/kernel/machine/check.sh) before replacing
outputs. This includes checking a newly linked builder and segment checker
*before* running them. To reproduce the short path from the checkout:

```sh
scripts/kernel/build.sh form-kernel
./form --check scripts/kernel/machine/MachineRows.form
./form --check scripts/kernel/machine/BindMainLaw.form
./form --check scripts/kernel/machine/BindPortalLaw.form
./form --check scripts/kernel/machine/BindConsumerLaw.form
./form --check scripts/kernel/machine/BindCommonGate.form
./form --check scripts/kernel/machine/BindJobCollected.form
./form --check scripts/kernel/machine/BindWrittenProof.form
./form --check scripts/kernel/machine/BindTrialSupply.form
./form --check scripts/kernel/machine/BindRowProof.form
./form --check scripts/kernel/machine/BindLastSupply.form
./form --check scripts/kernel/machine/BindComplete.form
./form --check scripts/kernel/machine/BindPackage.form
./form --check scripts/kernel/machine/BindFrameInstalled.form
./form --check scripts/kernel/machine/RawProofs.form
./form --check scripts/kernel/machine/GateLaws.form
./form --check scripts/kernel/machine/KernelRun.form
./form --check scripts/kernel/machine/FrameCold.form
./form --check scripts/kernel/machine/ColdLink.form
./form --check scripts/kernel/machine/HeadComplete.form
./form --check scripts/kernel/machine/LimitFull.form
./form --check scripts/kernel/machine/DriveKernel.form
./form --check scripts/kernel/machine/StackExecution.form
./form --check scripts/kernel/machine/PageProfile.form
./form --check scripts/kernel/machine/UserSystem.form
./form --check scripts/kernel/machine/UserStable.form
./form --check scripts/kernel/machine/VisitFinal.form
./form --check scripts/kernel/machine/ReturnFinal.form
./form --check scripts/kernel/machine/RoundTrip.form
./form --check scripts/kernel/machine/TrapMasks.form
./form --check scripts/kernel/machine/ServiceMasks.form
bash scripts/kernel/machine/check.sh ./form kernel .lake/serverless/form-kernel.elf
python3 -B scripts/kernel/test_linked_bytes.py -v
```

The library checks cover general rules. The driver then applies them
to one real image. The publisher also checks ordinary code in the launcher,
builder, packer, seal checker and probes; the longer build includes PortCode.
A success count is a count of propositions, **not** of instructions, source
lines or successful boot tests.

### How the kernel is bound to the proof

For `form-kernel.elf` the input adapter, the evidence generator and the
proofs are Form programs. The publisher does **not** accept a row dump,
proof directory, checker transcript or hash in place of the kernel. The
independent command above re-lowers the sources and checks the supplied
ELF; only the publisher can also compare the actual assembler inputs.

1. [BindLower](../scripts/kernel/machine/BindLower.form) submits all 114
   ordered modules to `form --assembly-set --architecture` with the pinned
   profile. [BindRetain](../scripts/kernel/machine/BindRetain.form) requires
   the same inventory as [Build](../scripts/kernel/Build.form) and, during
   publication, byte equality with every `.s` file given to the assembler.
2. [BindSource](../scripts/kernel/machine/BindSource.form) follows the
   original imports, constants, layouts and procedure bodies independently
   of the compiler. [BindMatch](../scripts/kernel/machine/BindMatch.form)
   compares that interpretation with the ordered [assembly records](../scripts/kernel/machine/BindAssembly.form),
   including frame slots, operands and labels. Agreement between the
   assembly and the ELF alone is insufficient. Entry is the raw module;
   its declared lines and data have separate checks.
3. [BindImage](../scripts/kernel/machine/BindImage.form) reads the ELF32
   load ranges, permissions, section and symbol tables. [BindGlobals](../scripts/kernel/machine/BindGlobals.form)
   checks the data layout. [BindPositions](../scripts/kernel/machine/BindPositions.form)
   finds instruction extents and resolves labels. A branch width selects
   a witness; the displacement must still reach the source target. The
   origin of a RIP-relative LEA is the end of the instruction, not the
   end of the statement.
4. [BindMain](../scripts/kernel/machine/BindMain.form) produces the proof
   inputs from those same records and file bytes. For example, `row1` in
   `Marks0001.form` contains the PC, five bytes and operands of the boot
   CALL. Its proof `Bound1 : GValid row1` and its charge `Weigh1` are
   checked in `Proof0001.form`. The physical ranges and ordering proofs
   import the **same row declaration**, not a reconstruction by name.
   The two raw calls and every generated row enter
   [one ordered script](../scripts/kernel/machine/BoundRows.form).

The supervisor and its host launcher have separate machine checks. For
example, the combined Arch/FIP build with PID 1 support reported 854
supervisor procedures, 87,251 instruction sites and 371,573 instruction
bytes. Of these sites, 86,780 passed ordinary operand checks. The separate
effect report covered 28,686 rows and 435 raw instructions, including five
symbolic REP sites. On that build the binder checked 26,872 linked machine
propositions and 3,805 stack charges in 253 joined proof sheets. These
figures are build-specific observations,
not quotas, bounds on dynamic work, or a substitute for a fresh check.

The [image gate](../scripts/kernel/check-image.sh) requires Form receipts
for the quoted bytes, link, run and resource accounting of each part of the
image. The [model gate](../scripts/kernel/check-model.sh) combines the
guest ledger with ordinary and raw sites. It does not identify host execution
with guest execution: the launcher, FIP and relay have separate reports
and separate linked models. See [inspect kernel work](RESIDENT.md#inspect-kernel-work).

Historical example counts for the 273-procedure build, not substitutes for proofs:

| What the gate checks | Count |
| --- | ---: |
| Generated records including 1,417 labels | 10,761 |
| Generated statements plus entry, descriptor and service claims | 9,344 + 111 |
| Stack charges, including the two assembly handoffs | 1,279 |
| Instruction rows in the execution script | 9,346 |
| Absolute address witnesses | 3,729 |
| Proof sheets / generated byte ranges | 149 / 150 |
| Proof frames with cross-job roles / distinct argument slots | 231 / 1,495 |
| Other machine proof frames / verifier review frames | 152 / 17 |

Linux tools and PortCode still use [source](../scripts/kernel/machine/QuoteSource.awk),
[ELF](../scripts/kernel/machine/QuoteElf.awk) and [image](../scripts/kernel/machine/QuoteImage.awk)
quotation scripts. They share the ordinary statement rules, **not** the
supervisor's loaded-execution result.

For Linux host tools the publisher also runs the [event gate](../scripts/kernel/check-linux-events.sh)
after checking linked bytes. It matches a reviewed digest over the ELF and
annotated disassembly, checks ordinary rows and sites, then requires Form
effect proofs for the generated traffic. The host quotation tools and raw
assembly remain trusted. Entry into Linux does not prove syscall results,
fault handling, signal delivery or a return to the caller.

### What each instruction proof says

* [XCorrect](../scripts/kernel/machine/Blocks.form) relates a byte-indexed
  instruction derivation to the source equation for **every** input state
  and continuation. For example [binary operations](../scripts/kernel/machine/BinaryRows.form)
  read both operands before writing the result, including aliases. Division
  by zero takes the fault continuation instead. The [algebra](../scripts/kernel/machine/Effects.form)
  uses one memory for locals, arguments and stores. Ordinary results expose
  RAM, BP, SP and PC. Returns also expose AX. The raw call instruction
  preserves the register file; ordinary callers export the argument registers
  used by the callee. The two special boot and trap calls retain DI.
* [DReady](../scripts/kernel/machine/DriveCore.form) is the required receipt
  at each ordinary linked address and both assembly calls. It records both
  register views and includes [LReady](../scripts/kernel/machine/LimitTable.form),
  which adds a
  permission decision to [FReady](../scripts/kernel/machine/FrameTable.form),
  which pairs the write proof with [XReady](../scripts/kernel/machine/TraceTable.form)
  for the very same source plan. The latter proves that a block
  reads only the inputs declared live. A call with six arguments, for
  example, must pass R9. Capturing a result must see AX. The physical
  execution **does not** clear scratch registers between blocks.
* [xLinked](../scripts/kernel/machine/LinkedRun.form) composes these
  certificates by [induction on a source path](../scripts/kernel/machine/TraceRun.form),
  not by running a list of blocks in file order. At each source step the
  PC and memory must provide the [exact live bytes](../scripts/kernel/machine/FetchView.form)
  of a row and the previous output must provide its inputs. The theorem
  constructs a target execution with the same sequence of PCs, byte slices
  and fall-through addresses, and equal final live state. It does not require
  a successful target run. It also covers [arbitrarily long finite prefixes](../scripts/kernel/machine/TraceProgress.form);
  the reverse direction needs determinism and a guarded source path of that
  length. [Division by zero](../scripts/kernel/machine/TraceFault.form)
  cannot be followed by another fetch. A path can include calls, returns,
  branches and loops. It does not by itself show that the next fetch or
  access is always legal, or give semantics to arbitrary gaps in the image.
* [RawProofs](../scripts/kernel/machine/RawProofs.form) checks local boot,
  trap, return and service effects. The checker binds the fixed ranges,
  including vector padding, initialized descriptors and boot addresses,
  separately from the two linked CALLs. For instance [VectorStubs](../scripts/kernel/machine/VectorStubs.form)
  derives the synthetic error word where required and the jump destination;
  [TrapSnapshot](../scripts/kernel/machine/TrapSnapshot.form) checks the
  register order. These are local transitions. REP operations, privilege
  changes, device responses and interrupt delivery have explicit contracts.
* [kFromBoot](../scripts/kernel/machine/KernelRun.form) specializes the
  [cold-execution theorem](../scripts/kernel/machine/GateStart.form) to the
  actual [boot and trap](../scripts/kernel/machine/BootCatalog.form) and
  [service](../scripts/kernel/machine/ServiceCatalog.form) tables. Form
  checks both the PC and the bytes of each fixed interval, including
  the split after the trap pushes. [kReset](../scripts/kernel/machine/GateCold.form)
  executes the first block at the loaded Multiboot entry without a source
  path premise. For **every guarded source continuation** after its setup
  effects, the theorem constructs a machine path from that entry. The
  [machine transition](../scripts/kernel/machine/GatePhysical.form) reads
  live memory and uses the instruction and hardware rules, not a source
  lookup. The proof preserves the ordered visits, resulting RAM, PC and
  live registers across generated code, calls into handwritten helpers,
  and returns. It does not assume the existence of a machine execution.
* [External events](../scripts/kernel/machine/GateEvents.form) are distinct
  empty-tape visits. A user epoch provides register and memory effects;
  Form checks the modeled [hardware delivery](../scripts/kernel/machine/GateEdges.form)
  for SYSCALL and interrupts, not the user program or permission to apply
  its effects. The platform must enable only the appropriate rules at the
  corresponding PCs, with the specified mode, flags, memory and devices.
  A visit is not an instruction or a cycle. The [progress theorem](../scripts/kernel/machine/GateProgress.form)
  lifts arbitrarily long *guarded* prefixes.

### From checked declarations to one loaded execution

[BindLoaded](../scripts/kernel/machine/BindLoaded.form) uses the four load
segments, not just `.text`. In the expanded example the header contributes
276 file bytes, executable memory 366,516 (including the 12-byte Multiboot
header), read-only data 2,856 and initialized writable data 88. The zero-fill
obligation extends to `0x2c4030`. The 1,727-byte prefix and the generated
body join at `0x1006bf`. The first CALL at `0x100206` targets `0x100eaf`.
The gate takes the intervals and call targets from the linked image, not
from this example.

[BLBody](../scripts/kernel/machine/LiveBody.form) requires a chain of byte
ranges without gaps, the order connecting those ranges to the table, the
resolved address relation, entry membership and the instruction program.
For example, the sector certificate and the ordering certificate import
`Runs0001` for the same runs of rows. [BindUnified](../scripts/kernel/machine/BindUnified.form)
combines the ranges and sheets for an arbitrary consumer of this joint
result. [blPlaced](../scripts/kernel/machine/LivePlaced.form) and
[blReady](../scripts/kernel/machine/LiveReady.form) use it for both the
[loaded run](../scripts/kernel/machine/LoadRun.form) and `IXComplete`.
This includes both directions of table membership. The source script,
resolved script and loaded bytes cannot be chosen separately by the caller.

[BindSequence](../scripts/kernel/machine/BindSequence.form) proves the
ordering step for one queue per panel. Its use in `Unified.form` rebuilds
the validated run index and supplies each panel's actual queue, including
the leading calls on the first panel. The assembled order still has to
match the physical chain. This keeps the proof application smaller than
passing each physical run as a separate parameter to the ordering lemma.
[BindProgram](../scripts/kernel/machine/BindProgram.form) also places
`Delivered1` and its `entryOpened` application in separate checked modules
(`DeliveredTree` and `Delivered`); both are required by the same build.

The final result is `auditedKernel` in the generated `Resident.form`. It
uses [physicalExecution](../scripts/kernel/machine/LiveProof.form) with
22 typed exports. In particular, the last export comes from the first
bundle: the actual CALL, entry and banner routine pay for the launch.
[BPVerified](../scripts/kernel/machine/LiveReceipt.form) gives the loaded
run and instruction result, the paid start and an [HBRun](../scripts/kernel/machine/HarborRun.form)
for that same image and table. It uses the register decoders, installed
service layout, console observer and persistent instruction history. The
initial memory, CPU, device and permission contracts are still premises.

#### How the separately checked proofs fit together

A successful check of `give3 : BLStart` is not enough. If two checker
invocations see different definitions of `BLStart`, both can succeed
without proving what the consumer needs. The normal kernel build links
**the terms returned by those checks**, not just their printed names.

The complete proof exceeds the native import limit.
[BindPortal](../scripts/kernel/machine/BindPortal.form)
supplies the actual claim and proof for each provider check and builds
the applications.
[BindPorts](../scripts/kernel/machine/BindPorts.form) records the source
head for each argument. It reserves a separate slot for its checked global.
[BindJobs](../scripts/kernel/machine/BindJobs.form) reads a nonempty log
into a 3 MiB plus one byte buffer and requires successful job status.
[BindLog](../scripts/kernel/machine/BindLog.form) rejects logs above 3 MiB.
Only the private `bjInfer` address selects the assembly batch: it requires
114 `ArchInfer` hits, one expected per module. This is a count, not a proof
of module identity. Even a byte-identical name in a proof request stays
under the 1 MiB limit and needs exactly one hit per requested name.
[BindBatch](../scripts/kernel/machine/BindBatch.form) proves the final
row distinction given the observed count and non-null indexed name.

Every binder proof job uses `--proof-frame`. The grant, bundle, sector,
consumer and review counts depend on the linked program. **All** require
source reconstruction and type inference, not just a status code or a list
of theorem names.

The [rate ledger](../scripts/kernel/machine/BindRateParts.form) can span two
sources. It splits only at a complete line and requires both parts to be
written and read back. The application still imports the entire ledger.
Short local names and transparent constructor abbreviations in generated
proof sheets do not remove instruction rows or relax equality. A larger
certificate also needs room in the **host** checker: the [scratch arena](../scripts/kernel/machine/BindFresh.form)
reserves 576 MiB on demand, with a 100,663,296-step work counter; the source
retention budget is 96 MiB. These are rejection limits, not extra guest
memory or a change to the supervisor stack contract.

1. [BindFrames](../scripts/kernel/machine/BindFrames.form) checks the job's
   report, filename and byte count. [BindTape](../scripts/kernel/machine/BindTape.form)
   reads the scoped term actions. Local variables must be in scope and
   global references must resolve to earlier, completed declarations.
   A frame with unknown actions or an unfinished term is rejected.
   [BindClosed](../scripts/kernel/machine/BindClosed.form) then walks
   the actual in-memory type and body of **each** declaration. It checks
   positive binder indices against their depth and verifies global
   references by pointer equality against a *strictly earlier* table
   entry. Hints can be stale; they cannot establish scope.
2. [BindRebuild](../scripts/kernel/machine/BindRebuild.form) independently
   reads the [import closure](../scripts/kernel/machine/BindLibraries.form).
   It lexes the source, resolves variables in scope, expands the supported
   indexed propositions and constructs the explicit type and body of each
   declaration. The number, order, names, kinds and both terms must agree
   with the frame. This is deliberately a restricted, explicit fragment:
   no axioms, unresolved holes, tactic replies or unknown actions.
3. [BindReplay](../scripts/kernel/machine/BindReplay.form) checks each
   declaration, even one never used by the consumer. It checks that the
   target has a sort, requires a proposition for a theorem, infers the
   type of the body and compares it to the target. Definitions can unfold;
   theorems are opaque. Running out of space, stack depth or work cannot
   certify a term. A retry uses the same rules with a different budget
   for speculative comparisons.
4. Declaration numbers are local to a frame.
   [BindNodes](../scripts/kernel/machine/BindNodes.form)
   shares a global only when its name, declaration kind, type and body
   match, recursively including referenced globals. A hash selects a
   bucket, not equality. [BindExports](../scripts/kernel/machine/BindExports.form)
   requires each slot to be filled once by its prescribed producer.
5. [BindVerify](../scripts/kernel/machine/BindVerify.form) checks the complete
   argument vector for `BLBring`, the 22 grants and the generated pairs
   of blocks and `Packed` proofs. `installedExecution` applies
   `linkedExecution` to the first eight grants. `auditedKernel` applies
   `physicalExecution` to all 22. Both must give the expected result at
   the same byte, statement and relocation trees. The third consumer,
   `linkedKernel`, must conclude `BRunning` for the actual block tree and
   the four boot values (site, call, return and target).

[BindDomain](../scripts/kernel/machine/BindDomain.form) checks each
argument's declared type after substituting earlier arguments into the
required type. It compares syntax, not arbitrary definitional equality.
It can reject a convertible but differently written term. There is no
fallback to matching names or accepting logs alone.

[BindContext](../scripts/kernel/machine/BindContext.form) gives the last
application its common vocabulary. It retains all inductives and selects
`def` declarations by transitive token references. It copies whole spans
byte for byte in import postorder and omits theorems entirely. Form checks
the resulting pages with the application. The retrospective
[context test](../scripts/kernel/test_context.py) recomputes dependencies
from the inductives and `LiveReceipt`, `LiveProof` and `Resident` sources.
It checks coverage, not minimality, and rejects missing, altered, reordered
or foreign declarations.
This split avoids repeatedly expanding the large program and unrelated
proof bodies; concrete load tapes, offsets and proof instances still take
time to check. No time measurement here is a hardware cost bound.

### Native services during execution

The native service table has 80 installed slots. Installation and permission to
run a service are separate questions.
[NativePresent](../scripts/kernel/machine/NativePresent.form) proves `nOffer`:
given twelve panel proofs, one for each service group, the combined table
satisfies `NAvailable`. Each panel must match its prescribed layout for every
memory state and program counter. The service parameters can therefore depend on
the current state without changing the order of the installed slots.

[NativeOffer](../scripts/kernel/machine/NativeOffer.form) defines `NAvailable` by
providing an event address function and evidence that the table is prepared for
that function. [NativeMount](../scripts/kernel/machine/NativeMount.form) shows
where the address matters: `nOverlay` combines the fixed linked slots with event
entries at the interrupted program counter. An event has a zero-length
instruction tape. Its address can change between visits without requiring
instruction bytes there for the event itself.

For a native lookup, `NHit` in
[AutoKeys](../scripts/kernel/machine/AutoKeys.form) requires a row whose address
matches the current program counter, whose input accepts the incoming step
(`XFeeds`), and whose decoded operation the platform permits. `NPorts` assumes
that permission is decidable for a matching row. It does not promise permission
or supply a next machine state.

Device replies also carry assumptions. In
[NativeReplies](../scripts/kernel/machine/NativeReplies.form), `NReadPort`
requires a reply with a device state and a word. `NDraw` additionally requires a
genuine binary choice. Neither specifies the returned word, and the draw contract
proves no statistical randomness.

[NativeProcess](../scripts/kernel/machine/NativeProcess.form) ties the result to
this table. `NFact` pairs layout evidence (`NPhoto`) with a proof that, given
`NTraversal`, the stated equipment condition implies the execution contract for
that same layout. With `NAvailable` as the condition, the verifier derives the
contract for every qualifying table, not an unconditional guarantee about
physical devices.

### From guarded visits to instruction histories and back

[IXComplete](../scripts/kernel/machine/TickGoal.form) uses one collection of rows
for the ordered script and the guarded source proof. Even an unvisited row must
satisfy `IXRow`: given its bytes, agreement on live state and a preceding output
that supplies its inputs, the instruction sequence produces the source result on
the visible outputs. Scratch registers need not agree.

For a finite mixed path, [STApplicable](../scripts/kernel/machine/StreamUse.form)
requires the byte-world laws, checked access rules, valid raw operations,
compatible starting registers and a protected code image. Generated steps fetch
at the current PC. [FRBoard](../scripts/kernel/machine/FreshBoard.form) uses the
row’s data-access guard and code-window coverage to justify refetch from current
RAM after writes. A raw port operation counts as one visit.
[STTrace](../scripts/kernel/machine/StreamTrace.form) gives the packet history
and the finer instruction history with the same machine endpoint.
[VOPersist](../scripts/kernel/machine/VoyageFixed.form) fixes that endpoint and
instruction history before considering granted continuations or further finite
budgets.

The reverse claims have different premises.
[lSource](../scripts/kernel/machine/LimitVisit.form) turns a path of granted,
policy-selected offers into a guarded source path with the same visits. For a
checked ordinary image, [xReflect](../scripts/kernel/machine/TraceProgress.form)
recovers a source outcome for a modeled machine run given determinacy and an
existing source path of that length.

Given offer resolution and permission decisions,
[lResult](../scripts/kernel/machine/LimitPrefix.form) reaches the visit budget or
[stops early](../scripts/kernel/machine/LimitRun.form) because there is no offer
or the selected offer is refused. A refusal records a reason and excludes
permission. It is not necessarily a CPU fault. These results concern modeled
executions in worlds satisfying the stated contracts. They guarantee neither
continued progress nor a complete account of physical hardware.

### From Multiboot to the first generated instruction

[`cFromMultiboot`](../scripts/kernel/machine/ColdBoot.form) constructs a
finite physical execution from RIP `0x10000c` through the first CALL. It
requires **neither a source trace nor an assumption that the loops finish**.

1. [ColdMount](../scripts/kernel/machine/ColdMount.form) starts with one
   protected load of the 511 bytes up to (but not including) `0x10020b`.
   [Splitting the load](../scripts/kernel/machine/ColdSlice.form) is equivalent
   to bytewise coverage. The seven [fall-through address equations](../scripts/kernel/machine/ColdDistances.form)
   use the lengths of the actual tapes and the byte successor law. Each
   step [fetches from live RAM](../scripts/kernel/machine/ColdFetch.form).
2. [ColdArray](../scripts/kernel/machine/ColdArray.form) proves the sweeps
   for 1,024 leaf entries, 1,534 large pages and 33 gates. The proofs use
   the positive remaining count, slot stride and zero test, including the
   last iteration. They require the stated word and branch laws on those
   bounded inputs, the precise fixed and indexed write permissions and
   noninterference of the hardware fields. They do not require a prophecy
   about the next visited address or a transcript of the writes.
3. [ColdLink](../scripts/kernel/machine/ColdLink.form) checks the linked
   CALL at `0x100206` against the separately resolved `fk_1_kernelStart`
   symbol. Form adds the forward displacement to `0x10020b`. The current
   format requires the displacement to fit in 16 bits. At procedure entry
   the argument is the narrowed boot BX value, SP has dropped one word
   from `0x16d000`, and the return word has been stored. [ColdSaved](../scripts/kernel/machine/ColdSaved.form)
   proves its readback under the little-endian memory laws.

The publisher requires both the concrete `broughtUp` proof and the
[`cKernel` continuation](../scripts/kernel/machine/ColdKernel.form). These
are separate native checker roots sharing [`CReached`](../scripts/kernel/machine/ColdCall.form).
The continuation extends that same prefix with **any guarded source path**
from its actual endpoint, preserving the original window and visit order.
It does not start the supervisor over in fresh RAM. The word algebra is
fixed across the handoff. Mode and instruction availability, mapped RAM,
port and register semantics are still explicit platform contracts. The
proof does not establish that the loader met them, that all the installed
mappings implement a security policy or that every request has a safe path.

### Linked print callers

The publisher runs the [print gate](../scripts/kprint/check.sh) on the
sealed ELF. Six `kPuts` calls in [Supervisor](../scripts/kernel/Supervisor.form)
have ten literal origins: `kernelStart` has the banner and a shared refusal
call with five reaching definitions. `kExit`, `kCheckBudget`, `trapTrace`
and `kernelTrap` each contribute one call and one origin. Counting distinct
strings would miss repeated definitions at the refusal join.

The gate quotes the image with the [site list](../scripts/kprint/sites.txt),
checks [Resident](../scripts/kprint/Resident.form) with the pinned proof
closure and requires term receipts for ten sites, five bodies, admission,
totals, `k_checkN`, `k_check` and `k_trace`. It repeats the quotation and
checks input stability. The linked trace report counts 678 PCs, 1,204 states
and 24 printing states. This is not a run of the guest or a guarantee that
a physical console delivers the bytes.

### From kernelStart through the first boot test

The boot proof continues past the CALL. It constructs an execution of
the generated prologue, the call of `kPuts`, its entire byte loop, newline,
return and the test of the saved boot argument. It does not assume a
source trace for that execution.

* For every boot argument the [joined run](../scripts/kernel/machine/HeadEntered.form)
  emits `Form Kernel: x86_64` followed by LF. The saved frame pointer,
  argument and outer return word are still readable. The next PC for a
  nonzero argument is the start of the next check, **not** a claim that
  the boot data have passed validation.
* For a zero argument the **same** run continues through
  `Form Kernel: invalid boot data` and LF, then `kHalt(126)`. The
  [port effects](../scripts/kernel/machine/HeadIO.form) use four writes to
  `0xe9` per character (`03 01 00 byte`), then `04 01 00 7e` and a wide
  write to `0xf4` (127 under the usual word interpretation). This ends at
  the PC after the OUT. It does not assume the machine powers off.

[BindHead](../scripts/kernel/machine/BindHead.form) binds 16 generated
rows, both assembly services, the relative addresses, and the two
NUL-terminated strings to the linked file. The proof follows current-RAM
fetches with the original protected window. [HSystem](../scripts/kernel/machine/HeadSystem.form)
requires the loaded spans, word, displacement, byte-read, register and
port laws, and memory permissions and readback for nine eight-byte stack
slots. The slot addresses used by the execution are proved, not supplied
as a step trace. Any output observer respecting the primitive writes and
unaffected by stack stores sees the stated byte order.

The [final application](../scripts/kernel/machine/HeadComplete.form) is
modular. The generated `verifiedStart` in `Brought.form` consumes six
typed proofs: `broughtUp` from `Launched.form` at the same CALL and
callee, `hRoute`, `hCompiled`, `hLaunch`, `hProgram` and `hKernel`. The driver requires Form
to check each export as well as their composition. This keeps each
import closure within the checker limits. Regression tests change both
the input and ELF to the same wrong string and separately remove the
final application. Neither passes the gate.

### Protected execution from the loaded entry

The [guarded execution theorem](../scripts/kernel/machine/FrameCold.form)
starts with the bytes in initial RAM, not a list of future fetch results.
Choose a window of addresses to protect. A source path must fetch finite
slices covered by that window in the **original image**. Operands, stack
pointers, device choices and access permissions are evaluated in the
**current** state at each visit. The tests do not inspect a target run.

* [Ordinary write proofs](../scripts/kernel/machine/Footprint.form) are
  parametric in the memory invariant. ENTER checks the saved BP and each
  home; CALL checks the return word. A computed store checks its effective
  address and actual width. A result write checks its destination slot,
  even for division, which may fault without writing. The
  [byte mask](../scripts/kernel/machine/FrameBytes.form) tests **each** of
  1, 2, 4 or 8 successive addresses, including wrap. It assumes that a store
  preserves bytes outside this set, not that a whole block preserves code.
* The [setup](../scripts/kernel/machine/SetupMasks.form),
  [trap](../scripts/kernel/machine/TrapMasks.form) and
  [service](../scripts/kernel/machine/ServiceMasks.form) tables are indexed
  by actual operations. Preconditions include individual frame and timer
  stores, all 64 save words for FXSAVE, and finite REP iterations with
  destination permissions. Hardware fields, ports, primitive device
  effects and authorized user transitions must respect the protected
  bytes. Returning controls and comparisons must obey their stated laws.
* [fTransferPath](../scripts/kernel/machine/FramePath.form) derives live
  fetches and preservation by induction. [fPhysical](../scripts/kernel/machine/FrameRun.form)
  transfers the resulting agreement to the unprojected machine at every
  located endpoint. A fault cannot supply another location. `fFromBoot`
  covers the initial twelve setup stores before applying this reasoning
  to any guarded continuation. Its three proof inputs are the mandatory
  `kFromBoot`, `rTrapMasksChecked` and `rServiceMasksChecked` roots. They are
  checked separately to bound source expansion. The per-site certificates
  are combined by the singleton and union rules in `FrameTable`.

This proves preservation **given** the entry checks at each visited site.
It does not show that each reachable address passes, that RAM is mapped,
that a syscall is authorized, or that every program remains runnable.

### Reaching a visit limit or the first refusal

[LimitKernel](../scripts/kernel/machine/LimitKernel.form) removes the need
to supply a guarded continuation. For **each finite visit budget** (including
zero), `lKernel` starts at the same boot handoff, constructs a path and
proves its execution with live instruction fetches and the protected bytes
intact. It counts visits, not x86 instructions or clock cycles. The result
either reaches the budget or is strictly shorter and gives one of two reasons:

* There is no available offer at this state under the chosen policy.
* A selected offer fails its guard. The proof identifies the guard, shows it
  cannot hold and stops **before** executing the refused operation.

An offer must match a registered operation, current location and input
contract, with a finite fetch covered by the original image. A local policy
can filter offers, not introduce another instruction or choose its effect.
The resolver must select an offer or establish that none is available.
Neither the resolver nor a hardware guard decision needs to certify that
execution will succeed. For each generated row, the publisher requires an
[`LReady` proof](../scripts/kernel/machine/LimitTable.form) containing the
execution and write proofs **and** a decision procedure for that same
footprint. Given decidable membership of single bytes in the protected
window, [the mask rules](../scripts/kernel/machine/LimitMasks.form) can
return the actual width, address and conflicting byte of a required write.
The primitive hardware predicates instead need their own local decisions.

This is a prefix for the choices made, not a longest path across different
choices. No offer can mean a halt, a missing fetch or a policy withholding
events. A refusal need not be a hardware fault. [`lUnblocked`](../scripts/kernel/machine/LimitFull.form)
proves the full length when a preserved invariant ensures availability and
permission at each step. It does **not** establish that invariant for all
workloads, prove scheduler fairness or guarantee termination.

#### Reusing a prefix and accounting for its work

[rfProtected](../scripts/kernel/machine/RefineHistory.form) takes the
`PAExecute` dispatcher proof and `IFrom` handoff. It marks every granted
visit and the endpoint with protected-byte agreement and a physical
representative, even for an empty path. No stopping witness is needed.
[rfAgreement](../scripts/kernel/machine/RefineAgreement.form) then compares
any two such paths with the same protected window and initial image. Their
final located memories agree byte for byte **inside that window**, even when
the drivers or path lengths differ. It says nothing about other bytes,
scheduling decisions or the equality of observations outside the window.
To resume, supply `rfResume` with an `LPath` from the actual environment,
projection and state, plus `LEnd`. It retains the original drive's idle or
denied offer evidence. Full budget follows only given an inductive invariant
holding there that guarantees offers and enables them.

[rfBill](../scripts/kernel/machine/RefineBoot.form) joins `KPhysical` setup
and `STWalk` at the same state. Given base, setup and issue rules, it
charges each setup site once, then folds the actual instruction expansions
in order over an arbitrary tail. An empty expansion still needs `STIssue`
but adds no charge. This ledger measures the supplied rate, not CPU cycles.

[rfStrings](../scripts/kernel/machine/RefineStrings.form) pairs concrete
entry runs with finite iteration proofs. Forward copy reads evolving RAM,
not a snapshot when ranges overlap. Byte fill and word stores use readback
and preservation laws on equal or disjoint cells. Positive prefix scans
count matches until mismatch or exhaustion. Zero count skips comparison:
with incoming ZF clear the result is modular minus one, not zero. The x86
interpretation assumes DF clear, unsigned counts, modular arithmetic,
faithful comparisons, stable code, valid accesses and a valid return.

### Finding the next generated statement

[DriveKernel](../scripts/kernel/machine/DriveKernel.form) removes one choice
from the prefix theorem. The caller no longer has to supply the next
generated statement, a proof that it fits the available registers or a
future read of its bytes. Given a finite table made from the checked rows,
[search](../scripts/kernel/machine/DriveSearch.form) compares the current
PC and checks all nine possible input views against the previous output.
A miss rules out **every** compatible generated row in that table. This
includes checking which arguments survive a call and whether AX is live.
The machine state must be a register tuple or a stopped fault; the first
CALL and subsequent steps establish this, not an assumption about all
inhabitants of the state type.

[Instruction induction](../scripts/kernel/machine/DriveFinite.form) proves
finiteness of the fetched blocks. The loaded image and the write invariant
then supply the current bytes. The instruction environment can depend on
memory, PC and bytes, including the origin of a RIP-relative address.
`dKernel` composes the physical boot trace and this suffix at the same
unprojected CALL result under any fetch relation admitting both. It gives
the same visit-limit or first-stop alternative, not a nonempty suffix.

This requires word equality, the loaded protected image, local machine and
permission laws and an external policy for assembly and devices on a
miss. [A quiet bus](../scripts/kernel/machine/DriveBus.form) can decline
all such events. The [loaded application](#from-checked-declarations-to-one-loaded-execution)
requires coverage in both directions between the script and its table.
Interpreting the source files and ELF as those inputs is a separate
[trust boundary](#trust-boundary-and-regression-checks).

### Paying for nested calls

The publisher requires a second proof for each supervisor prologue and
CALL, including the two handwritten calls into generated code. The
[ledger](../scripts/kernel/machine/BindLedger.form) associates symbols
with frames and service minima. [BindRates](../scripts/kernel/machine/BindRates.form)
proposes the prices. [BindCharge](../scripts/kernel/machine/BindCharge.form)
and [BindBudget](../scripts/kernel/machine/BindBudget.form) use the same
ordered rows and price table as the code proofs. Form checks the actual
prologue, the caller's interval, the next PC, the signed displacement to
the named entry, the argument view and the cost inequality. The first
bundle's `chargedEntry` proof feeds the loaded execution via
[Grant22](../scripts/kernel/machine/BindGroups.form); checking the general
cost laws alone is not enough.

[The bound](../scripts/kernel/machine/StackSafety.form) is **393 eight-byte
words** below the stack pointer at either handoff. This includes saved
return addresses and base pointers, argument homes and local allocations.
The initial price is at most 225 words. A separate reserve pays at most
four charges of 42 words. [Three call sites](../scripts/kernel/machine/StackRank.form)
can use it: `spWalk` recursion requires a level of 4 through 1 and a
one-smaller child level; `elfObject` recursion requires a zero flag and
`eventReady` to `evScan` requires 8. The latter two consume the entire
remaining reserve and require it to be fresh. Every other edge must pay
for its child out of the caller's price after deducting the caller's
frame. Induction on [nested visits](../scripts/kernel/machine/StackPath.form)
requires neither an acyclic graph nor a supplied depth limit.

[Activation](../scripts/kernel/machine/StackExecution.form) turns a
checked arrival and a fetched target prologue into a two-block physical
execution. It derives the register transfer, permissions for the pushes
and argument stores, the new SP, BP and PC, and the actual saved link and
caller BP in memory. [Retirement](../scripts/kernel/machine/StackExit.form)
uses the saved words to execute the return and restore the caller.
[Preservation](../scripts/kernel/machine/StackMemory.form) requires stores
not to overlap the live records.

The [stack invariant](../scripts/kernel/machine/SpineState.form) follows
the physical stack across calls. A pending prologue already owns a return
word. An active frame owns a saved BP and return address, together with
an assertion about all suspended callers' words. An ordinary write has
to [preserve those words](../scripts/kernel/machine/SpineWrites.form).
A return reads the saved words out of the **current** RAM. A port may
use a service summary; an ordinary instruction cannot. From these local
rules Form derives the ancestry and remaining credit. Neither a caller
list nor a depth bound is an input to the step proof.

[Grant19](../scripts/kernel/machine/LiveSpine.form) takes the book from
Grant22. It supplies both the repeatable price and the [stack theorem](../scripts/kernel/machine/SpineCertified.form)
at that very call site, call encoding and target to
[physicalExecution](../scripts/kernel/machine/LiveProof.form). The latter
exports both conjuncts in `BPVerified`. On the boot witness of
`VOKernel scope VOPersist`, [spRun](../scripts/kernel/machine/SpineRun.form)
marks each source and the endpoint of **every finite granted path from the
handoff**, including the empty path. The mark includes the protected window
and [SPBound](../scripts/kernel/machine/SpineBound.form): stopped, or a
located SP at a permitted offset. The next offset (394 words) is excluded
if its address does not alias a permitted offset.

This is a conditional theorem. [SPGuard](../scripts/kernel/machine/SpineRun.form)
requires a [local classification](../scripts/kernel/machine/SpineStep.form)
for each actual permitted offer, with ownership, rank, memory and service
obligations. It does not assume the desired global bound. Conversely the
theorem does not prove every CPU transition satisfies that classification.
These statements require the indicated runtime rank tests, a writable
stack bank, correct word and address operations, load/store laws and live
state and fetch premises. The prices for assembly services are reservations,
not proofs of their internal consumption. The bound does not cover a
preexisting trap frame. It does not show that every possible execution
passes the tests or avoids all writes to active records. The rejection
suite grows a frame in both the source and ELF, drops and underprices
receipts, and changes physical register, permission and saved-word laws.

### From live CR3 to a user-write result and trap

[UserSystem](../scripts/kernel/machine/UserSystem.form) starts with a
finite request of virtual addresses and values. It uses the root from the
field read by the admitted `kRoot` service. For each byte it checks
[the live tables](../scripts/kernel/machine/UserWalk.form), not a supplied
list of translations. The four 64-bit reads use shifts 39, 30, 21 and 12,
a 9-bit index and the direct map. A grant exposes the reads, present,
user and write checks and the unique target including its page offset.
The supported profile is 4 KiB leaves, user addresses in [4 MiB, 2^47),
tables below 3 GiB and data frames in [4 MiB, 3 GiB).

The [access theorem](../scripts/kernel/machine/UserAccess.form) constructs
the committed prefix, the precise residual request on first refusal and
the resulting memory. Protected image bytes survive under the one-byte
store law and direct-map exclusion. A successful request permits either
SYSCALL or timer vector 32. A missing or protected translation admits
vector 14 with write/user code 6 or 7. The extension of a prior physical
history commits just the successful prefix, then enters the selected
frame. Under the field and memory laws the new state has the fault address
in the CR2 field used by `readFault` and the error word at the new SP.
Out-of-profile code 0 admits **no** such entry.

Only [immutable replay](../scripts/kernel/machine/UserStable.form) requires
initial ownership: start in the root table, include reachable child tables
and exclude all owned table frames from writable targets. With the
alignment and disjoint-read laws, walking the initial snapshot instead
then preserves grants, denials, the log, remainder and final memory in
both directions. No initial table snapshot is assumed valid for arbitrary
writers.

### Calling the linked pgLimit and pgWalk

The publisher applies [one page profile](../scripts/kernel/machine/PageProfile.form)
to the 9 `pgLimit` and 43 `pgWalk` rows. [BindPage](../scripts/kernel/machine/BindPage.form)
uses each issued statement, ABI projection, write mask, address and instruction bytes. It
also proves each exact byte span up to the next instruction, **including
for RET**, whose dynamic target is a saved return word, not that next PC.
Changing shift 39 to 38 in both source and machine code still translates
but fails the profile. Changing the sequential end of the successful RET
alone fails the extent proof.

`Measured.installedPages` applies both sets of 52 proofs to
[the typed receipt](../scripts/kernel/machine/PageReceipt.form). To bound
native checking cost the publisher requires four more proof terms in the
same sealed snapshot: `jSolver`, `jRunner`, `jLimitRun` and `jFinal`. Their
application gives [both file contracts](../scripts/kernel/machine/PageContract.form).
These are separate checker invocations, not a claim that the entire kernel
fits in one term. Both results construct a nonempty physical run from DI,
SI, BP, SP, PC and RAM through RET. BP is restored, SP advances a word, and
PC is the initial return word. No execution, loop invariant, exit choice
or final memory is supplied by the caller.

* [pgLimit](../scripts/kernel/machine/PageInterval.form) covers **all**
  address/count words. Under the unsigned compare and ALU interpretation
  it returns the exclusive end in AX exactly for an address in
  `[0x400000, 2^47)` and a nonzero count no larger than the space remaining.
  All four rejections return zero. Addition is reached only after the
  space check. Only five stack words need write clearance: saved BP,
  two argument homes and two temporaries.
* [pgWalk](../scripts/kernel/machine/PageRunner.form) covers an existing
  user-writable translation, for either create flag. It requires the
  initial grant, NX clear on the three upper entries and all eight bytes
  of each of the four entries in the protected window. It calls the
  linked `kRoot`, reads CR3, returns to its actual capture instruction and
  descends at shifts 39, 30 and 21. At shift 12 it returns **the leaf
  slot address**, not a byte or frame. The leaf need not be loaded by
  `pgWalk`. Reading the slot in the resulting memory yields the same
  translation, and the post-state still grants the original byte.

The contracts specify loaded code and its environment, byte increments,
relative addressing, word operations, aligned memory and separation of
stack stores from protected bytes. The walk also needs the CR3 read port,
root stability under RAM stores and the eight-byte load law. The argument
covers neither absent or restricted paths nor allocation, upgrades,
replacement or recovery. These proofs are not a general user emulator or
a priority model for faults. The external event authorizations, requests
and resumed registers above are inputs. Large pages, speculative effects,
reserved-bit faults, concurrent edits and accessed/dirty updates are outside
the hardware profile.

### From a user instruction or interrupt to kernelTrap

[BindGates](../scripts/kernel/machine/BindGates.form) constructs `Visited` for the 669 bytes from
`bootVectors` through the CALL of `kernelTrap` in the same ELF that supplies
the generated procedures. This includes the padding in every 16-byte IDT
stub. Form adds the actual rel32 to the fall-through PC and checks it
against the separately quoted one-argument symbol. The build requires
`installedTraps` and checks the seven inputs of
[QCertified](../scripts/kernel/machine/VisitFinal.form) at their exact
Form types, in separate invocations to bound proof expansion.

The [entry rules](../scripts/kernel/machine/VisitEvents.form) start at an
arbitrary user register file. SYSCALL requires a fetch of `0f 05` at the
user PC. Hardware interrupts are events, not instructions. The
[IDT proof](../scripts/kernel/machine/VisitCatalog.form) computes the
slot from the vector and distinguishes the ten hardware error-code slots
from the 23 others. The latter push a zero; the former retain the supplied
error word. SYSCALL saves the following PC in RCX, flags in R11 and 256
as its vector. The proof follows the actual SP spill and reload.

[Dispatch](../scripts/kernel/machine/VisitControl.form) reads the physical
frame. It checks the conditional PIC acknowledgement, both branches of
the saved-AX test for 15, and the PC, SP and flags snapshot. The
[delivery theorem](../scripts/kernel/machine/VisitArrived.form) reaches
the linked callee with DI pointing to the frame, SP one word below it,
the actual return address at SP, and [all 22 qword reads](../scripts/kernel/machine/VisitRecord.form)
in the callee's memory. These include the original values of registers
represented outside the explicit machine tuple, subject to the SYSCALL
substitutions above. Neither a prepared frame nor a kernel trace is an input.

This requires the loaded protected bytes, the indicated decoder and event
authorizations, and [hardware laws](../scripts/kernel/machine/VisitRun.form)
for word operations, flags, hidden registers, PIC output, the 22-word
stack bank, link slot and SP spill. It does not prove that any event must
occur, that a particular handler policy is correct, or that the caller
will resume. Tests alter the fetched instruction, a CALL displacement,
vector padding and saved words, and omit the final application.

### From the handler return or first user entry to the next CPU state

[BindGates](../scripts/kernel/machine/BindGates.form) builds `Returned` from the 229 bytes
starting at the handler's return PC (`0x1004bd`), the 21 bytes of
`bootFatal` and the 35 bytes of `kHalt`. It builds six exact byte walks:
two overlapping validation paths, the POP sequence with and without CLC,
and both parts of the fatal path. The publisher requires
[installedReturns](../scripts/kernel/machine/ReturnFinal.form) and checks
all three arguments of this application at their declared Form types:
[validation and restore](../scripts/kernel/machine/ReturnTotal.form),
[issue from protected bytes](../scripts/kernel/machine/ReturnGates.form)
and [fatal output](../scripts/kernel/machine/ReturnHalt.form). Separate
roots keep the expanded terms within the native checker's budget.

[The result](../scripts/kernel/machine/ReturnRun.form) starts with a live
frame, at DI for `kEnter` or SP for a handler return. It assumes neither
that the frame contents pass validation nor which branch is taken:

* Both entries check `(RIP | userSP) >> 47 == 0`. The handler path first
  checks CS against `0x23`. Failure reaches `bootFatal` and executes the
  modeled diagnostic and status writes with argument 127.
* Success writes CS `0x23`, SS `0x1b` and flags
  `(raw & 0x250dd5) | 0x202`. Form proves those reads after the stores,
  agreement at the 19 other frame words and preservation of the protected
  image through the installed user state. First user entry takes IRETQ.
* For handler returns, the [nine tests](../scripts/kernel/machine/ReturnGuards.form)
  decide the path. R12 and vector must both be 256. R13 must match RIP
  and RCX, R14 must match user SP, and R15 must match raw flags, sanitized
  flags and R11, with no bits set under `0xfffffffffffff528`. Only this
  case uses SYSRETQ. The proof carries the first failed comparison through
  the fallback, clears carry and follows the IRETQ path. Both cases
  restore all 15 saved registers in the specified machine model.

This uses fetch and decoder permissions, comparison, shift and flag laws,
the [frame storage laws](../scripts/kernel/machine/ReturnMemory.form) and
preservation by hidden register and privilege updates. It does not certify
arbitrary hardware return behavior, or by itself show that the generated
handler gets back to the return PC. Negative tests exchange STC and CLC in
the ELF independently, drop the final application, and change guard,
frame and result judgments in the proof sources.

### From kernelTrap through a generated gettid

For x86-64 syscall 186 the [handler theorem](../scripts/kernel/machine/TidMachine.form)
starts at the actual CALL destination and ends at its return PC
(`0x1004bd`). On the ordinary, no-pending-signal path it proves a
nonempty sequence of fetched transitions. The resulting frame has the
current task's identifier in saved AX, the task's state is 1 and the word
at task + 56 is zero. The protected image and **every** aligned word of
the specified region disjoint from the 27 writable locations survive.
Those locations comprise 24 scratch and link homes, saved AX and the two
task words. Different callees may reuse the same homes.

* [BindTid](../scripts/kernel/machine/BindTid.form) takes 55 distinct
  row judgments from the same ELF and source records as the general
  checker. It also takes the six procedure addresses, data symbols, actual
  `Gate_Table[186]` byte and instruction extents, including four separate
  RIP-relative LEA endpoints. The receipt `installedTid` combines both
  profiles with the [physical proof](../scripts/kernel/machine/TidRun.form).
  The normal build supplies all four arguments of `TLinked` by requiring
  the exact Form types of `tInstall`, `tPhysical`, `tExecution` and `tServe`.
* [Execution](../scripts/kernel/machine/TidExecution.form) uses 59 row
  transitions. The path goes through `linuxCall`, `Gate`, `taskTid`,
  `taskSelf` and `taskComplete`. It proves both visits to `taskSelf` at
  different stack depths. Each cut passes on the same memory, current
  values and ABI state. In particular the case number 2 follows from
  loading the protected byte 0x32, comparing and subtracting 0x30; no
  success trace or later load result is an input.
* Inputs include an installed image, faithful byte and word operations,
  arithmetic and placement laws, aligned address separation and exclusion
  of the protected window from stores. The starting frame has vector 256,
  CS 0x23, saved AX 186 and the correct return link below it. This path
  uses zero at `arena + 24` and `sigState + 8`, the task pointer at
  `taskMap + 8` and its identifier at `task + 8`. The identifier must not
  be one of the four distinguished completion results. This is not a
  proof that scheduling establishes those inputs or that other syscall
  paths have the same behavior.

The tests swap PID and TID in both source and ELF, substitute a real but
wrong row, omit the final receipt and corrupt individual branch, memory,
link and outcome judgments. The unmodified cases must pass as well.

### One execution from user SYSCALL through gettid and back

[RoundTrip](../scripts/kernel/machine/RoundTrip.form) proves the
[caller-visible result](../scripts/kernel/machine/RoundResult.form) for
that path. It starts with the user's actual `0f 05`, AX = 186, arbitrary
remaining input registers and the initial memory. The same physical
execution relation reaches both the return site in the kernel and a
user state with **AX equal to the original task ID**, the original SP,
and IP and CX equal to the two-byte successor. The result distinguishes
SYSRETQ from IRETQ with the actual guard and flag bits. It exposes the
sanitized saved flags separately from the raw R11 slot.

* The ELF-derived `installedCall` applies the entry proof to the same
  `tpTrap` used by the handler. The [projection](../scripts/kernel/machine/RoundArrive.form)
  supplies the saved frame and the hardware-written CALL link.
* [Transit](../scripts/kernel/machine/RoundTransit.form) transports the
  four input words from the initial memory through the protected window.
  It uses the memory actually passed to the handler, not a second initial
  state. It derives the changed AX and the other 21 saved words from the
  handler's store and preservation results.
* [Joining](../scripts/kernel/machine/RoundJoin.form) RET to validation
  needs no PC or register equality premise. Form checks the two views
  agree. The post-handler frame supplies the CS and address guards; the
  [epilogue](../scripts/kernel/machine/RoundEpilogue.form) excludes a
  spurious fatal branch. The build requires `wTrip : WTrip` and all three
  receipts (`installedCall`, `installedTid`, `installedReturns`) in the
  same invocation. They are separate Form roots to bound expansion.

This requires the entry, handler and restart contracts above, low-half
user SP and successor IP, protected coverage of the four read-only words,
and frame ownership and separation. It does not assume an already
populated trap frame, a post-handler task snapshot or a choice of return
route. It does not prove a general syscall policy, scheduling, or that
these preconditions always hold. The regression tests drop the linkage,
change the target to the next genuine row, claim PC + 1, lose a register,
change the returned identifier and substitute raw for sanitized flags.

### What the binder has to prove before it can build

The binder itself is compiled under [LinkProfile](../scripts/kernel/machine/LinkProfile.form).
For each procedure and label, Form checks that the continuation it derives
from the implementation agrees with the named plan. The profile requires
320 `law` proofs across 96 modules, including properties of **those same
definitions**. Each module has a required law. Examples include bounds on
row reads, singleton dispatch, terminator handling and ordering of evidence
writes. Most are local implications under the stated primitive and
continuation rules, not proofs of termination. The publisher replays the
required proof sources, not just the compiler's acceptance messages.
[check.sh](../scripts/kernel/machine/check.sh) also requires the independent
architecture key: changing a plan and proving a new rule for the altered
procedure cannot authorize a new Binder by refreshing source hashes alone.

The key result is conditional **soundness of acceptance**. A “paid” source
is an explicit proof job with a [receipt](../scripts/kernel/machine/BindJobEvidence.form)
for its saved name: the log check and the frame check both succeeded.
The [scheduling proof](../scripts/kernel/machine/BindScheduleProof.form)
derives receipts from the publication run; the log is not a typing oracle.
For every such [certified job](../scripts/kernel/machine/BindInvoice.form)
in a successful execution satisfying the contracts below, each
written body has the declared type in empty context under the stated
calculus and final conversion rule. Each earlier reference is tied to its
source token. The proof fixes the intermediate types and the path to the
sort in the checking trial. A compiler success message is not a derivation.
This is neither a termination result nor an unconditional verification of
the host that runs the checker.
See the [trust boundary](#trust-boundary-and-regression-checks).

For example, [bcPublish](../scripts/kernel/machine/BindMainLaw.form) starts
at `Plan_bindMain`, reconnecting its five labels, including the three
error routes. On an accepting path the argument reads must identify the
tool, source directory and ELF. The record count returned for that input
is the one passed to both proof passes and program construction. The
completed row count must match, the sector check must use the number
returned by that construction. Stability, the cross-frame check and
[review of the binder's laws](../scripts/kernel/machine/BindReview.form)
and [application of the checked producers](../scripts/kernel/machine/BindFinal.form)
must all succeed before the result can be reported.
The proof factors the direct label once before supplying the actual failure
continuations, to avoid repeatedly expanding the whole reporting path.

The supporting laws check the following steps:

* [Compiler arguments](../scripts/kernel/machine/BindLowerLaw.form),
  [file and table arguments](../scripts/kernel/machine/BindInputLaw.form),
  [each unit and source step](../scripts/kernel/machine/BindReadLaw.form)
  and the [same-build comparison](../scripts/kernel/machine/BindUnitLaw.form)
  when the assembly directory is enabled.
* [Construction of the proof inputs](../scripts/kernel/machine/BindProgramLaw.form),
  [all 22 provider calls and both applications](../scripts/kernel/machine/BindPortalLaw.form),
  [grant submission](../scripts/kernel/machine/BindGrantLaw.form) and the
  [first and last group conditions](../scripts/kernel/machine/BindBundleLaw.form).
* [Waiting for a checker](../scripts/kernel/machine/BindWaitLaw.form),
  [its result and required log entries](../scripts/kernel/machine/BindReceiptLaw.form)
  and [re-reading each retained file](../scripts/kernel/machine/BindStableLaw.form).
* [Reading the proof frame](../scripts/kernel/machine/BindFrameLaw.form),
  checking [declaration kinds and fields](../scripts/kernel/machine/BindStampLaw.form),
  and requiring [both consumers and the paid launch](../scripts/kernel/machine/BindVerifyLaw.form).

The [consumer theorem](../scripts/kernel/machine/BindConsumerLaw.form),
`bkConsumerLaw`, goes beyond checking that the calls happened. For an
accepting execution of the actual `bkSpine` plan, it derives `BKLinkedCall`:

* The type and proof come from the same theorem. Its [type and lambda
  binders](../scripts/kernel/machine/BindPairLaw.form) agree on each
  domain. The [proof body](../scripts/kernel/machine/BindHeadLaw.form)
  applies the required theorem to exactly those variables, in order.
* The [chain of dependent arguments](../scripts/kernel/machine/BindTelescopeLaw.form)
  consumes exactly eight or 22 grants. At each step the grant's theorem
  type matches the required domain under the prefix already consumed.
  The remaining type applies the supplied `bring` definition to the
  supplied result. The binder passes `BLBring` and the expected result
  for that consumer.

The [substitution proof](../scripts/kernel/machine/BindSubstLaw.form)
derives a structural match from the iterative comparison. Local variables
stay local. Entering a function type or lambda increases the depth for the
right child; entering an application does not.
[Three word stores](../scripts/kernel/machine/BindCells.form)
save the two pending children and their depth.
The [stack invariant](../scripts/kernel/machine/BindPath.form)
connects every resumed comparison to the original pair of terms.

These are **necessary conditions for acceptance**, not termination or
unconditional correctness of the binder. They quantify over local
[handler contracts](../scripts/kernel/machine/BindPass.form): e.g. a
successful call must have a possible reply for its actual arguments and
continue with that reply. The contracts allow failed calls. Error returns
must not be accepting, and comparisons, reads and stores must satisfy the
stated laws. The consumer result uses finite unfoldings of the called
plans for successful replies, stable reads of term nodes and arguments,
consistent declaration fields, stack space, address arithmetic and
single-word memory laws. It does not assume a successful comparison or
that the arguments match. Other local loop laws constrain one step, not
the number of iterations or whether a successful run exists.

The regression `test_binder_implementation` deliberately acknowledges
new hashes in a private copy. Ignoring the last stability result fails the
implementation-to-plan proof. Changing the plan as well fails `bcPublish`.
Replacing that theorem with a true but irrelevant theorem of the same
name now fails at the caller, `byExitRule`. Even when the caller gets a
renamed copy of the original proof, the profile still rejects the wrong
`bcPublish` at `ArchLaw_bcPublish`. The domain and consumer tests also change
the procedure, plan **and local proof** together. Using a proof body as
its type, saving the wrong depth, selecting the wrong argument or accepting
21 grants instead of 22 still fails an enclosing theorem. Each failure
preserves the previous assembly. The queue and review tests also re-pin
PID, saved-name, slot-scan and status mutations and require the appropriate
plan or theorem to reject them.

### Following a proof job to its receipt

`bindDrain` alone is insufficient: a zero counter need not imply empty
slots. The normal [supervisor](../scripts/kernel/machine/BindReview.form)
now ends with a separate scan of all eight PID words. This matters even
if the final batch has fewer than eight pending jobs.

[byTracked](../scripts/kernel/machine/BindTracking.form) follows one
successful explicit-proof submission through any finite sequence of
successful submissions, waits, drains and unrelated steps preserving
the live slots, ending with a successful scan. It derives a receipt for
**that submission's saved source name**, including its terminating zero.
It does not require FIFO completion. The proof covers the automatic wait
on a full queue, PID lookup, status, copying and reuse of a released slot.
The [receipt](../scripts/kernel/machine/BindJobEvidence.form) requires the
log read and marker check **and** a nonzero frame result using the same
saved name. It is not an assertion that the child must succeed.
[buActual](../scripts/kernel/machine/BindRealAck.form) connects that
observation to the state transition of the very same `bkFrame` call:
file, log, length and nonzero reply all agree. The implicit branch
leaves the state unchanged. The explicit branch need not: `bjWait`
releases the slot, and the next queue operation starts in the state
returned by the acknowledgment. The projection uses preservation of
the queue's PID words and saved bytes. The concrete frame proof below
derives this from the stores and the two memory views. The queue test
rejects a stale reply or a payment read from the wrong state.

[byPublication](../scripts/kernel/machine/BindPublication.form) starts at
status zero from the actual `bindMain` plan. It requires a nonzero comparison
result and a successful [review](../scripts/kernel/machine/BindSupervisor.form).
That yields receipts for all 17 review lines and any pending proof jobs
on entry to review. [boQueued](../scripts/kernel/machine/BindScheduleProof.form)
then follows a finite schedule backwards from **that exact entry state**.
At each cut it recovers both the jobs still held there and the source
of any explicit submission that led to the cut. It does not require a
second idle scan. In the forward direction,
[buForward](../scripts/kernel/machine/BindForward.form) proves that
any invariant preserved by the actual slot and counter writes, byte
writes and accepted frame effects holds at the state passed to
`bgFinish`. This includes the wait on a full queue, all 17 review calls
and the drain. `boJoin` applies the result to the same run as the
receipts and the output, not another accepting execution.
[dpCommand](../scripts/kernel/machine/BindBeforeProof.form) also starts
at the initial state of this invocation, before the context store. It
retains the argument branch, file, input and fee calls, both passes,
the two intervening stores, the charge and row checks, and the path
through sector construction and comparison. The comparison ends at the
same state where review begins. The proof rules out status zero on each
diagnostic and failure path.

[dpJourney](../scripts/kernel/machine/BindBeforeRoute.form) concatenates
those cuts. Given local decompositions of the called services into
private edits, waits, drains and submissions, it derives the forward
heap history and backward queue route from the same endpoints. The
review's batch guarantee then supplies the jobs held at program entry
and a walk in which every eligible explicit submission has a receipt
for its source at submission time. Private edits must preserve the queue
and the protected heap. The [local contracts](../scripts/kernel/machine/BindBeforeIntent.form)
are the interface between the outer command and its callees.

[dqReady](../scripts/kernel/machine/BindWalkReady.form) specializes
this same journey to the finite execution of lowering, proof groups and
sector checks. [dqBoard](../scripts/kernel/machine/BindWalkBoard.form)
recovers these three service contracts by simultaneous induction on the
calls and jumps of the actual bodies. It uses the same submit and drain
operations for the dynamic groups, joint proof and fixed catalog; the
catalog uses the bounded line copier and its actual file-name buffer.
It does not postulate an arbitrary queue walk for these procedures.
The non-queue services and local edits must still preserve the protected
state and queue, and the argument is conditional on successful runs,
not termination or a claim that a fixed number of jobs is submitted.
`test_entry_services` changes a submission in both code and plan, the
drain guard, group, sector and joint operands, and the heap at review.
`test_entry_endpoints` changes the actual
program count, the argument and review states, the comparison operand,
the point where a ticket is charged and the command's return state.
`test_prior_submissions` rejects a different end state, a changed
operand, or the source from a later snapshot. Premises include word equality,
nonwrapping slot layout, byte and word load/store laws, disjoint buffers
and preservation of live ticket fields by unrelated operations.

[bvJournal](../scripts/kernel/machine/BindJobJudgment.form) consumes
the same receipt with the frame operation fixed to `bvInspect`. It
derives scope and typing at **every** declaration index. The Journal
review also checks [bvCollected](../scripts/kernel/machine/BindJobCollected.form):
`dmReader dePlans bvJournal drAccess fuEntry`. This keeps the journal,
its concrete trial projection and the closed universe-admission proof
together. It also adds the eight
local execution laws, their [replay](../scripts/kernel/machine/BindLastProof.form)
and the proofs for reading posted declarations, constructing spelling
keys and scanning for them. The publication and receipt proofs exceed
the single-frame limit together. To connect them, the binder checks these
applications after draining the queue. All must check before it can report
success:

    bgCompose byChecks bvCollected : BGComplete
    boCompose (bgCompose byChecks bvCollected) boReport : BOEndToEnd
    dtClose dtProject ddBound : DTComplete
    diClose (dtClose dtProject ddBound) diApplied : DIComplete
    boCompose (bgCompose byChecks bvCollected) boReport djGrammar
      (diClose (dtClose dtProject ddBound) diApplied) : BOResult djGrammar
    boCompose (bgCompose byChecks bvCollected) boReport djGrammar
      (diClose (dtClose dtProject ddBound) diApplied) fjDevice fjInstalled
      : FJResult djGrammar fjDevice

The Gate review checks [byChecks](../scripts/kernel/machine/BindCommonGate.form)
as the closed application `byBundle fsFixedLaw : BYChecks`. The profile
checks the [gate constructor](../scripts/kernel/machine/BindPublication.form)
and the [uniform witness proof](../scripts/kernel/machine/BindCommonProof.form)
separately. The first application above consumes their result, not a
new hypothesis of uniformity. [bgCompose](../scripts/kernel/machine/BindComplete.form)
transfers the receipt result to the saved source in each of the 17 review
lines and to earlier explicit jobs under the scheduling conditions above.
The [first application](../scripts/kernel/machine/BindFinal.form) uses
references from the Gate, Journal and Source reviews. It checks the two
domains of `BGComposition` in order and the conclusion `BGComplete`.
`bgApply` now returns the actual checked term, **not** the truth value
of `bvCheck`. The [second application](../scripts/kernel/machine/BindConclude.form)
uses that term as its first argument. The second argument is `boReport`
from the Cursor review. The binder checks the exact second signature
`BGComplete -> BOReport -> BOEndToEnd`, then constructs and checks the
application. Neither a nonzero status nor independently checked proofs
of different statements can replace either argument.

[boLinked](../scripts/kernel/machine/BindJoined.form) proves the
[two derivations](../scripts/kernel/machine/BindJoinResult.form) about
the actual constructed nodes, with the **same proof address** passed
from the first inference into the second. Both spines remain observable
in trials that preserve the live fields. [boCompose](../scripts/kernel/machine/BindPackage.form)
keeps the general theorem and specializes it to the
[publication path](../scripts/kernel/machine/BindPosition.form).
[boPosition](../scripts/kernel/machine/BindPositioned.form) uses the
same parent word view at offset zero, unsigned order, execution and
receipts. The review, inference and resumed writer cannot select
independent success runs.

[bhClosed](../scripts/kernel/machine/BindVaultClosed.form) also derives
where **all nine words came from**. The first application uses two
arguments, a function, an implication and a goal. The second adds the
report, function, signature and conclusion. The [combined update](../scripts/kernel/machine/BindVaultPair.form)
starts with the [replay and export plans](../scripts/kernel/machine/BindVaultStep.form)
and passes their resulting state, not a fresh one, to `boRemember`.
Both stages use the same count and declaration table.
The final read of each word identifies an actual writer, its frame's
last reference and the matching declaration at the required name, role
and kind. The root and selected reference are typed in the same table.
This assumes a complete history of the book, separation from unrelated
writes, and alignment between its final state and the application image.
[bhWriters](../scripts/kernel/machine/BindVaultWriters.form) discharges
those history and final-read conditions for the [frame execution](../scripts/kernel/machine/BindVaultFiles.form)
on word RAM. Each writer is an actual `bkFrame` call, with that call’s
role, file read, log size, count, source rebuild and replay observations.
Intervening operations may change **all other words**; they must preserve
the nine slots. The [word-store proof](../scripts/kernel/machine/BindVaultPlane.form)
uses the same offset-zero addresses as the implementation. The final
heap itself is the input to the application. `test_writer_provenance`
re-pins wrong replies, pre/post states, lookups, images, arguments,
reference stores and write destinations.

A slot can keep its address even if the object it names has changed.
[bfCurrent](../scripts/kernel/machine/BindLifeCurrent.form) proves the
stronger result for [histories](../scripts/kernel/machine/BindLifeRun.form)
that track the allocator as well as all nine slots. It applies the
lifetime rule to the actual visit, update and writer proofs. The profile
requires the rule and all three inputs; the mandatory [Cursor review](../scripts/kernel/machine/RecheckCursor.form)
also checks and replays the application at `BFLiving`.

Each successful intern either preserves the live count or advances it
by one below the cap. Across allocation, disjoint scratch writes and
frame exports, the [induction](../scripts/kernel/machine/BindLifeFold.form)
preserves the three fields of every previously live node. Both the
writer's root and its selected declaration are still live and typed at
the final application. The trial that derived typing keeps its original
live set; it need not account for future allocations. This uses address
separation, bounded frontier arithmetic and a complete execution history,
not a premise about future **contents**. `test_allocation_lifetime`
changes the increment in the implementation, plan and local field proofs
together. The separate count proof still rejects it.

The [exit proof](../scripts/kernel/machine/BindConsecutive.form) keeps
one ordered execution, not four independent success flags.
[beDelivered](../scripts/kernel/machine/BindDelivered.form) specializes
the entry result to the final application, report formatter and write
loop. The comparison ends where review starts; the proof application
uses the image at its return, and the formatter starts in that same
state. The proof retains each formatting call, including the two loads
of the sheet and claim counts, and every short write or interrupted
retry through the final zero status. It assumes local call semantics;
it does not assert that a terminal displays the text. `test_final_trace`
changes the count, predecessor state, proof image and write cursor after
recomputing the pins and requires declaration-specific failures.

The Cursor review also checks the full application
[boReport](../scripts/kernel/machine/BindReportClosed.form):

    boJoin bfCurrent beDelivered : BOResume

`boReport : BOReport` pairs this result with the checked ledger, node,
word-view and address-split laws used in the frame footprint proof.
[duGuards](../scripts/kernel/machine/BindWatchGuards.form) supplies both
the private-edit and recorded-event preservation arguments. The report
also supplies the allocation, scratch and path composition proofs used
between the review exit and formatting. [The report operand](../scripts/kernel/machine/BindLedgerEnd.form)
carries the stability and trail proofs for those edits to the final application.

[Its conclusion](../scripts/kernel/machine/BindReportEnd.form) retains
both the receipts supplied by `BYFinal` and the exact resume image.
For every admissible history ending in that image, it identifies the
writer and the surviving typed declaration for each of the nine slots.
The [proof](../scripts/kernel/machine/BindReportJoin.form) consumes the
same nonzero call that let the writer run. `test_report_application`
changes the history origin, image and proof applications and requires
type errors, not just parser or resource-limit failures.

[boPosition](../scripts/kernel/machine/BindPositioned.form) uses those
same entry, review and resume states. Its [finish execution](../scripts/kernel/machine/BindLastConcrete.form)
starts at the review exit. [dmSupply](../scripts/kernel/machine/BindLastSupply.form)
combines the reader, journal and report laws. [dmConcrete](../scripts/kernel/machine/BindLastActual.form)
derives the local handler observations for [deLive](../scripts/kernel/machine/BindLastRun.form)
from this execution. [deReplay](../scripts/kernel/machine/BindLastProof.form)
then follows the successful calls backwards from the actual return.
The resulting `bfBetween` from review to formatting and `DJChain` with
the two ordered arguments of the final seal are conclusions. No complete
handler observation or final-heap agreement is an input to `dmSupply`.

In particular, the name scan reads the heap **after** the spelling nodes
have been built. The [write proof](../scripts/kernel/machine/BindLastStable.form)
covers the six actual insertion stores, scratch edits and arbitrary
interleavings. It protects old live fields and book slots. A
[trial's protection set](../scripts/kernel/machine/BindTrialWindow.form)
uses its own declaration row and the two links from the declaration to
its proof and partial application. It need not include allocations that
have not happened yet. [The retry](../scripts/kernel/machine/BindLastRetried.form)
starts on the failed short attempt's exit, not on a restored copy of its
input. A trial now supplies a [finite run](../scripts/kernel/machine/BindWorkTrace.form)
with its own work, quota, pool and cursor, **not** a separate promise
that it preserves scratch memory. [fxSweep](../scripts/kernel/machine/BindTrialSweep.form)
projects the ordinary RAM derivation and preservation of every invariant
closed under the admitted stores from the same execution. The induction
covers all 24 procedures, including zero results. Reset, debit, allocation,
rank and speculative comparison use the actual plans. The rank proof
is about effects, not which operand is cheaper to reduce. [dmJudgeLaw](../scripts/kernel/machine/BindLastRetried.form)
uses this result to build the edit path even for an unsuccessful attempt.

The allocator no longer takes four write permissions, six pairwise
inequalities and three promised live reads at its exit. A
[window](../scripts/kernel/machine/BindScratchBase.form) separates saved
addresses from the header and pool. It also protects every offset below
the **current** cursor. With that window and the derived slot bound, [fgGrants](../scripts/kernel/machine/BindScratchGrants.form)
proves permission for offsets 0, 8 and 16 in order, then for the header
update. The three stores leave the header unchanged; moving the header
retains the old prefix. [fgEnd](../scripts/kernel/machine/BindScratchExit.form)
uses the actual header write and the returned pointer to prove the new
fields are live on nonzero return. The exhausted branch requires neither
room nor separation of hypothetical fields. `test_scratch_window` mutates
the offsets, header, preserved prefix, intermediate heaps and return.

[fgCapacity](../scripts/kernel/machine/BindScratchProof.form) proves
the slot bound rather than taking individual comparisons of the cursor,
its field offsets and the next cursor as inputs. On the taken branch
[fgScale](../scripts/kernel/machine/BindScratchScale.form) requires the
**capacity** to be reachable from zero by whole 24-byte strides. The
proof derives reachability of the **cursor** from its history. Given
the unsigned successor and addition laws,
literal order, and one nonwrap margin at the outer limit,
[fgFit](../scripts/kernel/machine/BindScratchFit.form) uses induction
on both grid positions to exclude a reachable point strictly inside
a stride. [fgWhole](../scripts/kernel/machine/BindScratchWhole.form)
then puts the next cursor at or below the limit and proves strict order
at offsets 0, 8, 16 and 24. Alignment is essential: a byte below the
limit need not start a complete slot. `test_scratch_capacity` changes
both induction steps, the bound, the stride and the actual header read.

[fgBegin](../scripts/kernel/machine/BindTrialControl.form) starts with
an ordinary port. The three writes in the [actual reset](../scripts/kernel/machine/BindScratchZero.form)
establish the zero cursor given a least unsigned word and separation of
the work and quota cells from the header. The reset does **not** ask for
its own selector laws. [fxAccount](../scripts/kernel/machine/BindWorkAll.form)
gets both laws from the byte board and passes them to the reset proof.
The [refined invariant](../scripts/kernel/machine/BindScratchState.form)
retains them through calls. It
adds a grid position and a bound on every earlier offset without changing
any load, store or address. [fgProgress](../scripts/kernel/machine/BindScratchProgress.form)
advances it from the actual header write or keeps it on exhaustion.
[fgFund](../scripts/kernel/machine/BindScratchFund.form) preserves it
across a work debit. Each continuation receives the invariant even when
the call returns zero. No prior trial must promise the initial cursor. `test_cursor_history` changes the reset, header, stride, saved
bound and intermediate states under new pins.

On a successful capacity comparison, [fgAllocation](../scripts/kernel/machine/BindScratchProof.form)
uses the [same scale](../scripts/kernel/machine/BindScratchNumbers.form)
as the slot bound. It recovers strictness, transitivity, right zero,
associativity and cancellation, and takes the selector laws from the
invariant. Neither allocation nor a meter debit needs a fresh proof of
those laws. The exhausted branch needs no such comparison facts.
`test_trial_selector` and `test_trial_word_laws` challenge both byte
entry points, the recursive fold, the arithmetic and the stored operands.

The [production trial](../scripts/kernel/machine/BindTrialTarget.form)
reads the eight addressed bytes and joins them, rather than reading its
ghost word map. Stores update both representations. A trial starts with
agreement at legal addresses. Under the byte codec, selector, address and disjoint-lane
laws, [fxThrough](../scripts/kernel/machine/BindTrialThrough.form) proves that
agreement survives each store. [fxAccount](../scripts/kernel/machine/BindWorkAll.form)
proves it at the exit by simultaneous induction over the paired
[checking plans](../scripts/kernel/machine/BindWorkTrace.form). Each call's output
is its continuation's input. The byte arrays, local address checks and
finite run remain inputs; the final agreement and the projected run are
not. The flat reference `dvSweep` still takes an explicit word selector
contract. `test_trial_bytes`
changes read lanes, stored values, intermediate heaps, a recursive jump,
the quota and the final instantiation after updating the input pins.

The production instance no longer takes disjoint lanes, a word selector
or the byte codec on trust as independent bus laws.
[fyBoard](../scripts/kernel/machine/BindTrialSocket.form) derives them
from the bit wires, the successor and addition laws, and the low-three-bit
laws for offsets zero through seven. If two lanes of aligned words were
the same byte, the low bits would give the same offset and cancellation
would give the same word. At cold start, [fyBoot](../scripts/kernel/machine/BindTrialSupply.form)
uses the joined input bytes themselves to define the word view. For a
carried word view `fySweep` instead requires agreement at the aligned
addresses on entry. This is conditional on the supplied interpretation
of the operations and on a finite, guarded attempt, not a proof that
every machine instruction satisfies those preconditions. `test_trial_wiring`
changes the digit, lane, wire, startup and continuation proofs.

[fySweep](../scripts/kernel/machine/BindTrialSupply.form) returns the
finite bit relation, its exactness proof and `p + 0 = p` with the
[projected trial](../scripts/kernel/machine/BindWorkSpec.form). The bit
relation is the one used to wire the selector. [Row replay](../scripts/kernel/machine/BindRowProject.form)
uses the zero law for its write history and the same bits for both the
missed reads and the accepted declaration. [The final application](../scripts/kernel/machine/BindLastRetried.form)
gets these facts from the observed attempt, including on retry. Neither
caller supplies a separate bit model for the checker. Ordinary heap
operations **outside** the trial still require word selection and the
zero-offset law. `test_trial_address` swaps bit relations, offsets,
application arguments and heap endpoints under new pins.

[fgPaid](../scripts/kernel/machine/BindScratchPrice.form) now derives
protection at the work-meter store in both the recursive debit and the
direct probe. A [placement condition](../scripts/kernel/machine/BindScratchMeter.form)
requires a writable meter outside the header, scratch region and saved
fields. The bound on earlier offsets comes from the invariant above,
not a further meter premise. The selector miss law keeps the header
unchanged, so saved and temporary
fields remain readable. The guard mentions neither the stored value nor
the post-state. `test_meter_scope` changes the range, cursor, paid address,
value and corresponding rule applications under fresh pins.

Stores still need authorization to miss the persistent counter, the nine
slots and the currently live node fields. A [read](../scripts/kernel/machine/BindWork.form) requires its field
to be live when read, and successful allocation establishes three live
fields at its own exit. A guarded store may not hit a live address and
must preserve its membership at the next heap. [dvWindow](../scripts/kernel/machine/BindWorkWindow.form)
derives the entire missed-write sequence by backward induction from the
empty path at the actual output. [dvUseLaw](../scripts/kernel/machine/BindWorkCalls.form)
connects the two directions at the returned heap, not the caller's input.
The [reset rule](../scripts/kernel/machine/BindWorkProof.form) intentionally
does not carry temporary liveness across trials. No read or allocation
supplies evidence about future writes. `test_trial_lifetime` changes an
address, store, intermediate heap, fresh field and reset endpoint. `test_trial_stores` changes
counter operands and the rank debit in both the source and its matching
plan. `test_trial_attachment` changes the counters, the input heap and
the proof supplied for the checker.
`test_stateful_finish` and `test_resumed_handlers` change the proof
operands, projection, write addresses, byte source, scan heap operands,
trial state and protection window.

[bfRoute](../scripts/kernel/machine/BindFrameRoute.form)
derives the history from the successful queue execution rather than
requiring a separate list of writers. Each explicit frame carries its
file, log length, actual reply and memory effect. Private steps cover
scratch stores and node allocations, not arbitrary changes to protected
words. [boActual](../scripts/kernel/machine/BindProducers.form) applies
this result to the parent word view. It requires a clean start, the
preceding trace supplied by `dpJourney`, disjoint queue fields, frame effects
and private steps up to the resume image. `test_writer_history` changes
store destinations, induction states and endpoints after re-pinning.

The second application also includes [buJoined](../scripts/kernel/machine/BindUnifiedCall.form).
It instantiates that history rule and the queue receipt together. In
[buShot](../scripts/kernel/machine/BindSharedCall.form) one measured
`bkFrame` uses the source reader, the count read from this table, the
replay result, the first book update and the call to `boRemember`.
[buViews](../scripts/kernel/machine/BindPairedCall.form) derives both
observations from that call. Supplying a second successful frame is not
a premise. `test_single_frame` changes the source, log, intermediate
or final state or saved operand.

[duEvidence](../scripts/kernel/machine/BindWatchImage.form) starts with
one successful [guarded call](../scripts/kernel/machine/BindWatchFrame.form),
not an assumption that the returned state has the right PID values.
It follows scratch edits and node interning on either side of the two
book operations. The [ledger proof](../scripts/kernel/machine/BindWatchLedger.form)
restricts their writes to the nine offsets. Each job address therefore
reads back its prior word, and the returning word image uses the parent's
original byte plane. `buJoined` uses this same guarded action for both
the queue receipt and the writer history. This needs a disjoint layout,
private destinations off the watched words, word-only frame writes and
the reader's protection mask. `test_queue_footprint` re-pins changes to
those observations, the allocation payload and the ordered states.

The [Source review](../scripts/kernel/machine/RecheckSource.form) checks
`boCompose` at `BOClause`. The [capture proof](../scripts/kernel/machine/BindOuterCheck.form)
follows the branch for the exact Cursor filename or the Source role,
checks the corresponding last reference and orders the four additional
saves. For the report, the [comparison proof](../scripts/kernel/machine/BindFileEqual.form)
follows the two byte reads at each step and the final zero test. An
unchanged book is not evidence of equal filenames. `test_writer_filename`
changes both the procedure and its plan to load from the wrong string
or check the wrong terminator. `test_writer_provenance` changes the
filename argument to the table pointer. All three must fail by type.

`test_joint_conclusion` and `test_complete_conclusion` each add a
definitionally equal wrapper around a conclusion. The individual proofs
still type-check, but the binder rejects the changed signature.
`test_joint_implementation` and `test_complete_application` also change
the implementation and its corresponding plan together. They require
rejection by the enclosing Form laws, including when the first check
returns its success flag instead of the proof.

### From a frame to typed source declarations

[The calculus](../scripts/kernel/machine/BindCalculus.form) describes
formation, typing, substitution and conversion. Its judgments do not
mention registers, checker verdicts or fuel. [bvSound](../scripts/kernel/machine/BindDerivation.form)
proves that a successful finite execution of the [linked checking plans](../scripts/kernel/machine/BindFinite.form)
yields a derivation in that calculus. The induction covers mutually
recursive calls, not just successful examples. It treats a zero reply as
failure, not as evidence. It needs no correctness law for the rank used
to decide which side of a comparison to unfold first.

[The declaration inversion](../scripts/kernel/machine/BindVerdictProof.form)
instantiates that validity judgment with the actual payload fields, not a
checker success predicate. For every simultaneous interpretation closed
under the 57 non-declaration rules, [fvChecked](../scripts/kernel/machine/BindVerdict.form)
gives a sort of the written type, a type of the written body in empty
context, and conversion of that type to the annotation. These witnesses
share the trial image. The last rule is either a definition (tag 7) or
a theorem (tag 8 with the sort level equal to zero). With distinct
interpretations of 7 and 8 a theorem therefore needs a proposition, not
just a well-formed annotation. The proof supplies this conclusion in
[the induction over dependencies](../scripts/kernel/machine/BindDependency.form),
at the [selected row](../scripts/kernel/machine/BindFinalChosen.form) and in
[each composed proof](../scripts/kernel/machine/BindJoinRule.form).
`test_body_typing` changes the body, sort, conversion, declaration rule
and trial operands and requires the corresponding type error.

There is a quantifier distinction: `fvChecked` by itself gives a pair
of witnesses **for each** interpretation. It need not choose the same
pair each time. [fsModel](../scripts/kernel/machine/BindCommonProof.form)
proves that the pointwise [intersection](../scripts/kernel/machine/BindCommonCore.form)
of all closed families of the 17 judgments satisfies all 57 rules.
[fsUniform](../scripts/kernel/machine/BindCommonUniform.form) applies the
inversion once in this family. It fixes **three** witnesses in the same
trial: a sort `s`, the body's inferred type `u` and the annotation's
inferred type `v`. Every closed interpretation admits the same judgments:
the annotation has sort `s` and type `v`, the body has type `u`, and `u`
converts to the annotation. The origin and the theorem's level restriction
use that same `s`. This proves existence, not uniqueness of inferred types.
`test_common_judgments` challenges all eleven rule groups and the witnesses.

[Inverting formation](../scripts/kernel/machine/BindCommonInvert.form)
also gives a finite, possibly empty [reduction path](../scripts/kernel/machine/BindCommonPath.form)
from `v` to `s`. The head tag read at `s` is zero. [Edge projection](../scripts/kernel/machine/BindCommonProject.form)
justifies every step using only nine reindexing rules and three rules
for reduction (unfolding, beta and reduction on the left). No typing
oracle or checker success is a premise of an edge. `test_annotation_path`
changes the inferred type, head, context and reduction operands.

[fwAll](../scripts/kernel/machine/BindWrittenProof.form) supplies a
[receipt for every bounded source index](../scripts/kernel/machine/BindWrittenSource.form),
not just the last one. [bgDeliver](../scripts/kernel/machine/BindCertificate.form)
uses the scoped rows and token walks of its own paid job. The receipt
reads the declaration through the original table reference. The tag,
annotation and body at offsets 0, 8 and 16 index both the source walk
and the typing judgment. A different preserving trial, even one checking
a different declaration, must still read this reference, its target and
all three fields. This uses liveness of both nodes, not just preservation
of the other trial's own result.

The receipt includes the inferred type and conversion judgment in the
checking trial. In every interpretation closed under the calculus and
final conversion, [fwMeaning](../scripts/kernel/machine/BindWritten.form)
therefore gives the submitted body the written type in empty context,
with the original definition or theorem evidence. Conversion closure is
a condition on this last interpretation, not a new input to the checker.
`test_written_typing` changes both the proof terms and their conclusions,
including the slot at which the payment is issued.

The same receipt supplies [induction over earlier references](../scripts/kernel/machine/BindWrittenDescend.form).
At each step, the source token, scope checks, typing judgments and
reduction path refer to the declaration in the step's **own** trial.
[Transport](../scripts/kernel/machine/BindWrittenRestore.form) recovers the
original fields via the live reference. [Replay](../scripts/kernel/machine/BindWrittenResume.form)
then derives the typing evidence from that trial's checked declaration;
it does not identify two runs merely because they agree on the source
fields. `test_written_dependencies` changes the reference, node, trial,
source and earlier-row arguments.

[The universe interpretation](../scripts/kernel/machine/BindUniverseProof.form)
checks a consequence of those rules independently of the checker’s search.
[fuModel](../scripts/kernel/machine/BindUniverseAlgebra.form) supplies one
simultaneous model of **all 57** rules. A sort cannot take a reduction
step, forcing or evaluating a sort preserves it, and conversion between
two sorts preserves their levels. Typing or forming a sort gives a sort at
the successor level. [fuTyped](../scripts/kernel/machine/BindUniverseLevels.form)
uses this model on the witnesses from the submitted declaration itself.
It does not presume that adding one never wraps.

[fuEntry](../scripts/kernel/machine/BindUniverseEntry.form) uses the scoped
term bound (levels below 32) and unsigned successor equations. It pulls
the consequences through the preserving trial to **the original row**.
If the written annotation is a sort, the declaration cannot have theorem
tag 8. If the body is also a sort, the written level must be exactly one
above the body’s level and cannot equal it. This rules out `Type : Type`
even for distinct nodes with the same level. [fuPayment](../scripts/kernel/machine/BindUniversePayment.form)
strengthens `BGCertified` inside the same payment, preserving its old
evidence and giving these conclusions for every row and for `n - 1`.
The closed `fuEntry` proof travels through `bvCollected` and `bgCompose`
to [bgDeliver](../scripts/kernel/machine/BindCertificate.form). It is not
an assumption on the provider. Its [fuAll](../scripts/kernel/machine/BindUniverseSubject.form)
field uses that job's library, table, count and heap. `fuPayment` takes
its rows from this field. The general result uses `BNPrimitive` and the
literal distinctions and comparison in `fuDigits`.

[fuPhysical](../scripts/kernel/machine/BindUniverseProof.form) instead
requires that equal interpreted literals have equal canonical `wPack`
readbacks. [fuDecode](../scripts/kernel/machine/BindUniverseBits.form)
inspects the actual low bits of 0 through 8 and 10, and derives
`0 < 3` by unsigned induction. The specialization occurs before any
source, table or job is chosen. This does not assume that arbitrary
higher-order inhabitants of `W64` are canonical. The model is deliberately
unconstrained on many non-sort terms. This is not a consistency theorem.
`test_universe_model` and `test_universe_binding` change the sort rule,
its interpretation, native bit selection, trial fields, paid index and
journal wiring with fresh pins.

[vrSim](../scripts/kernel/machine/BindSimulation.form) relates stateful
execution of the checking plans to that derivation. It carries reads,
allocations, calls and returns through the trial's word-addressed RAM.
[vrTransfer](../scripts/kernel/machine/BindExecution.form) covers both
the first try and a retry. They try 512 and 16,384 speculative comparison
steps respectively before reducing both sides. A long structural match
matters for the reader; spending too much on speculation can exhaust
scratch on the interrupt witnesses. Both attempts have the same work
and depth limits, use the same typing rules and can reuse private storage. Only the persistent fields must
survive, not the intermediate terms of a failed attempt.

For an ordinary paid proof job, [drAccess](../scripts/kernel/machine/BindRowProof.form)
uses the same checker as the final applications. [The replay loop](../scripts/kernel/machine/BindRowScan.form)
loads both the table reference and its declaration from the current heap.
[The retry](../scripts/kernel/machine/BindRowRetry.form) uses the exit heap
of the failed short attempt. The next row starts at the exit of the
previous check. Both steps pass **the same byte array and word map**
from the preceding return. The projection and low-bit operation are
fixed throughout a walk. The initial loader is the eight-byte view of
the supplied input. [fzFirst](../scripts/kernel/machine/BindRowBegin.form)
constructs the initial word map from those bytes; agreement is not a
second input. [fzCell](../scripts/kernel/machine/BindRowCell.form)
transports an actual aligned read from the current byte array, not
a ghost-map lookup. Every scratch write must miss the protected
addresses. [drRestore](../scripts/kernel/machine/BindRowSaved.form) derives
continued agreement and the separation needed by the RAM simulation.
[drWeaken](../scripts/kernel/machine/BindRowLift.form) projects this same
observed check for the ledger, not a second hypothetical success.
`test_paid_trials` changes the heap, counters, read address, retry,
loop arguments and final projection independently. It also substitutes
the ghost map for RAM and reuses the incoming agreement at the exit.

[fpChoose](../scripts/kernel/machine/BindChoiceProof.form) retains that
same trial, the role comparison at 601, and the actual nonzero reply of
`bkExports` or `bkRoots` on the reference at `table + 24*(n-1) + 16`.
The [receipt](../scripts/kernel/machine/BindChoiceReceipt.form) travels
with the job through the file and report upgrades. The concrete format
`fjDevice` now instantiates both branches with the corresponding linked
plans instead of accepting free dispatch results. [fpLinked](../scripts/kernel/machine/BindChoiceReady.form)
proves the six producer alternatives (including the extra first group
for grant 22 and the final-reference check outside group one), and the
shared check followed by the paid, final or live consumer calls. It
retains the selected operands, replies and intermediate states. The
individual slot, bundle and lookup services here are local operations,
not a claim that they all succeed. `test_paid_dispatch` changes the
reply, group, destination, role or state; the paid and final mutations
also change the implementation and the matching plan together.

[ffToken](../scripts/kernel/machine/BindSubject.form) keeps the definition
or theorem token and the saved cursor together with its very own body
execution, row and declaration kind. The ordered fold and its pointwise
projection now agree on that kind as well as the type and witness. For a
nonempty paid frame [ffLast](../scripts/kernel/machine/BindFinalNumber.form)
derives `n - 1 < n` from the unsigned word equations. The physical
instance uses [ffNow](../scripts/kernel/machine/BindFinalIndex.form), the
identity, so the result requires no additional index premise. At that
exact reference [ffFocusLaw](../scripts/kernel/machine/BindFinalChosen.form)
returns scope, the earlier-declaration induction, the tagged source
body and the typing derivation. [ffView](../scripts/kernel/machine/BindFinalFields.form)
recovers the kind, type and witness in the original image from the
preserving trial. This [paid result](../scripts/kernel/machine/BindInvoice.form)
is about the submitted declaration; it does not assert that every last
declaration is a theorem. `test_paid_subject` changes the cursor, body
endpoint, bound, selected row, trial fields and job independently.

[ftInstalled](../scripts/kernel/machine/BindPacketBuilt.form) inverts
successful `bkTape` execution, from the count and exact byte size through
every tag, argument, stack access and call to the last return. Its
[walk](../scripts/kernel/machine/BindPacketWalk.form) records the actual
stores and interning calls. Under word read/write laws, index laws,
disjoint table columns and preservation by helpers and scratch writes,
[ftInstall](../scripts/kernel/machine/BindPacketState.form) proves that
every counted row still has its two name fields and its reference was
stored by a commit **in this run**. Disjointness is required on the
recorded footprint, not inferred just from reaching the end of the file.
The actual [tape routine](../scripts/kernel/machine/BindTape.form) checks
both ends of a floor access and the last legal start for a term push or
two-word pair load. [The store proof](../scripts/kernel/machine/BindStackAll.form)
retains the two array bases through the entire walk. On the physical
path, [feWrites](../scripts/kernel/machine/BindStackBoard.form) now needs
one interval disjoint from the table and room at its last word per
stack. It proves that all eight lanes of **every recorded store** are
inside the corresponding interval, even when the previous floor came
from memory. `test_packet_limits` widens each bound in both the routine
and its plan and also changes individual guards and witnesses.

[ftLinked](../scripts/kernel/machine/BindPacketLink.form) specializes the
paid certificate to this decoder. The image used by scope, parsing and
checking is the load operation at that decoder's exit, not an independent
table satisfying the same row count. `test_packet_table` changes the saved
floor and commit base in both code and plan and challenges the induction,
stored reference, byte count and invocation heap independently.

[flReadLog](../scripts/kernel/machine/BindNoticeProof.form) follows
`bkLabels` from bucket clearing through the stored final count. Each
accepted line starts with `checked `, has a nonempty identifier and the
exact ` by term` suffix and LF. The proof follows the actual hash chain
and insertion writes. The remaining line must end exactly at the supplied
stop; this check alone does **not** verify its report text.
[flTable](../scripts/kernel/machine/BindNoticeWritten.form) traces each
counted name and length to that pass and recovers the last-row cursor at
the start of the report. It requires ordinal, word-access, slot-layout
and bucket-address laws. [flPhysical](../scripts/kernel/machine/BindNoticeJob.form)
uses both results and the decoder on the same paid job. Under the decoder
memory conditions and preservation of the two name fields while checking
the report, each row of the **final** image has a checked name and the
reference from a commit using those same fields. `test_log_table` changes
the length store in code and plan, the prefix offset, the installation
and decoder heaps, and the log and proof lengths independently.

[frReads](../scripts/kernel/machine/BindReportBound.form) follows both
last-row loads and `bkReport`. It checks role selection, copying the
source and separator, rebuilding and comparing the file name, printing
the actual length in decimal, appending the rest of the line and LF,
and comparing the bytes through the exact end of the log. It records
all printer stores, including the temporary NUL, in order.

[The writers](../scripts/kernel/machine/BindRole.form) check both ends
of the scratch array before copying a byte or printing a digit. The
copy also checks the cursor it returns for the NUL or final LF. The
[proof](../scripts/kernel/machine/BindReportProof.form) follows the
recursive decimal return and each checked advance. `bkPath` uses 264
bytes. `bkReport` rebuilds the path in its own 616-byte line. On success,
[fqTrace](../scripts/kernel/machine/BindFenceTrace.form) yields bounds
for every store in that report. [fqEquip](../scripts/kernel/machine/BindFenceLayout.form)
uses one gap between this line and the table, in either order. Under
the eight-byte word view and local byte-store law this supplies the
preservation required by `flPhysical`. It no longer needs a separate
promise about each store. `test_report_window` widens both arrays' limits,
changes guard operands and moves the NUL in both code and plan. It also
substitutes a different buffer in the proof of disjointness.

[frPhysicalJob](../scripts/kernel/machine/BindReportComplete.form),
checked in `RecheckLabels`, applies `frPhysical` to `flPhysical`.
Its report, decoder and paid session share the source, path, file
lengths, final log cursor and table. `test_trailer_session` alters
line construction in both code and plan, the final cursor, compared
bytes, word lanes and intermediate heaps, and swaps session operands.

[fmPhysicalJob](../scripts/kernel/machine/BindByteComplete.form)
instantiates that session with one byte array per endpoint. It uses
zero-extended two- and four-byte reads, eight-lane loads and stores,
and the low byte for the printer. The table supplied to replay is
read from the resulting array. [fmBus](../scripts/kernel/machine/BindByteModels.form)
derives all three local memory laws. A word starting at `p + 1` can
overlap a word starting at `p`, so [separation](../scripts/kernel/machine/BindByteArea.form)
requires disjoint byte lanes, not just unequal starting addresses.
[fmPacket](../scripts/kernel/machine/BindBytePacket.form) normalizes
`(base + offset) + 0` at the array index rather than assuming that
different address expressions give equal reads. This uses the codec,
address cancellation and zero laws, equality cases, and the selector
law. The footprint, placement, range and interning conditions remain.
`test_frame_memory` exercises overlapping-base reasoning, word payload,
read address, width, printer byte and heap mutations under fresh pins.

[fnPhysicalJob](../scripts/kernel/machine/BindInternComplete.form)
uses the same node pool and usage word as the replayed live references.
In all three observations the decoder calls the actual finite
[bkNode](../scripts/kernel/machine/BindInternPlan.form) and
[bkWord](../scripts/kernel/machine/BindInternWord.form) plans. The slot
is computed from the triple; a hit requires matching both operands and
the tag. A miss follows the stored chain, fails on exhaustion, or writes
four node words, the counter and the selected bucket, in order. Word
construction threads the heap through every byte, including its last
call on failure. [fnReady](../scripts/kernel/machine/BindInternRow.form)
therefore replaces the table effect assumed of arbitrary callbacks by
[fnLayout](../scripts/kernel/machine/BindInternLayout.form), separation
of these possible write addresses from the three protected fields of
each row. `test_frame_interner` changes the collision
link, bucket, payload, byte, intermediate state, span, pool or endpoint.

The same [installed proof](../scripts/kernel/machine/BindInternComplete.form)
applies [fiChecked](../scripts/kernel/machine/BindInternChecked.form).
For every successful node call with nonzero result, the three reads at
that pointer in **that call's return heap** give its tag and both operands.
On a hit this follows from the comparisons in the search. On insertion
[fiDecoded](../scripts/kernel/machine/BindInternDecoded.form) follows all
six writes, including the link, counter and bucket update after the three
payload stores. It retains zero results too, without claiming any contents
for address zero. [fiPlaced](../scripts/kernel/machine/BindInternPlaced.form)
carries this evidence through the original tape with the same marks,
including each name byte and the declaration, spelling and reference calls
of a commit. No replacement trial or spelling is supplied.

Besides the word laws and literal widths in `foNumbers`, this readback needs
[room for three regions](../scripts/kernel/machine/BindInternRegions.form)
and two gaps: the pool is separate from the usage word and from the
bucket array. Lane separation inside each 32-byte record, and membership
of the actual hash bucket, are derived. This is not a uniqueness,
termination or bucket completeness proof. It does not assume that an
arbitrary heap meets the placement rules or that a later unrelated write
leaves the node alone. `test_intern_readback` changes the return heap,
payload, cursor, link order, commit arguments, slot and placement evidence.

[foBoardLaw](../scripts/kernel/machine/BindRangeBoard.form) now derives
column, link, counter, bucket and six-store separation from a common
[buffer map](../scripts/kernel/machine/BindRangeMap.form). The map gives
base and end separation, plus room for each record, not disjointness of
individual reads. The calculation uses the platform's unsigned successor,
addition and multiplication. It covers both orders of two rows, and
compares the eight byte lanes of each field even within a single row.
[foLimit](../scripts/kernel/machine/BindRangeJobs.form) gets the live
count bound from the counted log in this same job. The stronger
[projection](../scripts/kernel/machine/BindFenceLimit.form) still needs
literal and shift/remainder bounds, allocated regions and the placement
of the line and the two stack arrays outside the table. It does
not assert that arbitrary heap layouts meet those conditions.
`test_frame_layout` changes indices, addresses and intermediate images
independently after updating the corresponding hashes.

The [sixth application](../scripts/kernel/machine/BindExports.form)
uses the actual fifth proof as its function, not a flag or a fresh
lookup. Its two arguments are the [frame implementation](../scripts/kernel/machine/BindFrameDevice.form)
and [fjInstalled](../scripts/kernel/machine/BindFrameInstalled.form),
whose type is `FJReady fjDevice`. [fjInstall](../scripts/kernel/machine/BindFrameInstall.form)
combines `fnPhysicalJob` with the log count and arena protection proofs.
The two indices of the result
are the **same references** passed to the fifth and sixth calls as
the language and format. [The execution proof](../scripts/kernel/machine/BindLastSeal.form)
follows the five lookups, three constructed nodes and two applications
in the final routine, through their actual intermediate states.

`FJResult` keeps `BOIssued` for arbitrary operations **and** specializes
publication to the physical label, tape and trailer routines. The latter
use the same byte images and node pool. [The observer](../scripts/kernel/machine/BindFrameClaim.form)
allows a joint label/tape update at one successful observation and a
report update with that count at its exact log end. [fjResolve](../scripts/kernel/machine/BindFrameResolve.form)
specializes it to [FJAt](../scripts/kernel/machine/BindFramePoint.form):
for **each** such pair, it returns the name fields, commits and a map
on successful trailers for that same length. [bgDeliver](../scripts/kernel/machine/BindCertificate.form)
uses it at the actual paid job. [frSession](../scripts/kernel/machine/BindReportSession.form)
uses that map on the report in the checked session at the original
source and path, without a new execution. `test_observation_transfer`
changes the nonzero argument, arithmetic operation, source and size. This removes the three arbitrary operations
from this instance, not the requirements on memory placement, arithmetic,
file input or which handler traces occurred. `test_format_specialization`
supplies a well-typed variant that still meets the fifth result but
returns an extra implication on the sixth. Publication must reject it.

The frame device now selects the initial role and name path too.
[fhValidated](../scripts/kernel/machine/BindSpoolProof.form) unfolds
the name scanner at `at_bqqLPath` for every admitted finite depth.
`fhWrittenLaw` joins that validation to the bounded writes including the
actual intermediate heap. [fjInstall](../scripts/kernel/machine/BindFrameInstall.form)
provides the resulting `FHPoint` to `frSession`, which applies it at the
same source slot, file and nonzero result. In this instance the input
reader starts on the **post-path** image, and the unlink goes from the
**post-read** image to the actual label input. There is no assertion that
filesystem operations succeed. `test_spool_entry` changes the name call
with its flow, the scan depth, heap endpoints and the session operands.

[bvAccept](../scripts/kernel/machine/BindAdmission.form) lifts the result
to every declaration in table order. [bvFromSource](../scripts/kernel/machine/BindFromSource.form)
joins this to the [source traversal](../scripts/kernel/machine/BindOrdered.form).
At each index the exact wrapped type and witness observed by the parser
are the fields of the declaration for which the checker derived typing.
[bwSeal](../scripts/kernel/machine/BindClosedLaw.form) supplies the
scope derivation for the same index. The public [certificate](../scripts/kernel/machine/BindCertificate.form)
keeps that pointwise result and the induction over the whole table. Its
[session](../scripts/kernel/machine/BindSession.form) also retains the
actual role and file lookup, nonempty read, unlink, trailer, successful
reader invocation and trial decision for the saved name in this job.
Checking the last declaration or type-checking an example cannot produce
that evidence.

[bjCurrent](../scripts/kernel/machine/BindAncestry.form) also gives a
[closed environment](../scripts/kernel/machine/BindHeritage.form), not
just independent judgments. The induction starts without global names.
To use a global in either a type or a witness, the referring trial must
see the reference from a strictly earlier row. Its declaration must still
be live, and all three fields must agree with the checked source table.
The induction supplies the earlier derivation at that exact reference,
including its own dependencies. `bvCollected` applies this to the actual
ordered parser run. `test_typed_environment` changes the field, child,
prior index, witness and receipt count, one at a time.

Likewise, an aligned address inside the arena is not evidence that a
node has been allocated. [bwResident](../scripts/kernel/machine/BindClosed.form)
reads the live count, rejects counts above 8,388,608 **before** multiplying
by 32, and requires the offset to be strictly below that frontier. The
[scope proof](../scripts/kernel/machine/BindClosedRules.form) carries this
same count test at references, declarations and inspected terms.
`test_scope_implementation` attempts to substitute the low alignment
bits for the offset and to test the offset instead of the count.

A hash link is not proof that the selected row is one of these
judgments. `bkLabels` writes this receipt’s actual count, and `bkLookup`
checks the index against that count before reading a candidate row.
[bhLive](../scripts/kernel/machine/BindCurrent.form) derives the bound
from the store, under preservation of that field until the lookup.
[bhSelect](../scripts/kernel/machine/BindSelection.form) follows the
name scan and arbitrary collision chains to a matching length, bytes,
table position and typed declaration at the returned reference. This
requires neither a collision-free hash nor trusted initial bucket
contents. It is a partial-correctness result, not a claim of safe
termination on arbitrary corrupt pointers. `test_current_lookup`
changes the count, the bound check and the row used in the proof.

The [applied proof](../scripts/kernel/machine/BindComplete.form) supplies
the [reader](../scripts/kernel/machine/BindReader.form) itself, not a
contract saying a subparser got the right answer. Its 131 slots are the
49 procedure bodies and 82 label continuations from the same architecture
check. [Finite unfolding](../scripts/kernel/machine/BindStepTable.form)
expands calls and jumps together. This includes file reads, the import
walk, lexing, proposition expansion, local scope and term construction.
The only external call of this group is `bindIO`. Lookahead uses the two
loads of `bqqPeek`. The reader rejects a null cursor and a change to the
declaration count during expansion. [Routing proofs](../scripts/kernel/machine/BindRouting.form)
check all eight entry projections and the global addresses even when
swapped operands have the same type.

The checked conclusion includes both the general theorem and a
[byte-addressed instance](../scripts/kernel/machine/BindComplete.form).
[bmReal](../scripts/kernel/machine/BindRealized.form) supplies equality
from a finite exact bit view, the queue word and byte projections, and
the reader's load/store laws. [bdHardware](../scripts/kernel/machine/BindWired.form)
constructs that view with an eight-by-eight comparison, and derives the
word round trip. Each bit must be a binary projection, the 64 positions
must distinguish words, and each join and extraction wire must reach its
specified position. There is no assumption about equality of arbitrary
higher-order inhabitants of `W64`. `test_bit_wiring` duplicates the top
bit or byte and changes operands on both sides of the memory instance. The [reader](../scripts/kernel/machine/BindByteBus.form)
assembles a word from eight low-to-high lanes. A store writes those eight
lanes. The proof derives the count after a store and after a separate
cursor update. The read-only mask protects the table references, declaration
pointers and three declaration fields, not specified answers to reads.
In the physical frame instance the [bank proof](../scripts/kernel/machine/BindArenaProof.form)
derives those protected addresses rather than asking for protection of
any pointer that an unverified table might contain. It takes the count
bound from the successful label scan and the held references from
`bwSeal` on that very table. [Address recovery](../scripts/kernel/machine/BindArenaAddress.form)
uses subtraction, the block width and the alignment test to recover
a bounded index. [The field proof](../scripts/kernel/machine/BindArenaFreeze.form)
then covers all eight lanes of each required word. The device requires
the bank to cover table capacity and allocated blocks up to the actual
meter, with the stated word arithmetic and mask laws. The general
instance still allows a direct protection proof. `test_arena_protection`
alters the inverse arithmetic, fields and log witness under fresh pins.

[Mixed-store induction](../scripts/kernel/machine/BindOctetFold.form)
relates the queue projections to a single byte store. For nonoverlapping
word and byte regions, the projections agree after every finite sequence
of word and octet writes. After writes to authorized destinations only,
[all three widths](../scripts/kernel/machine/BindOctetProof.form) of
reader load agree with ordinary RAM, including the low four bytes of a
32-bit load. These results use the same operations as the checked
instance. They do not assert that an arbitrary host memory map satisfies
the layout requirements.
`test_memory_instance` changes the operands, recomputes the source
pin and requires the corresponding Form declaration to fail.

The same instance has a [file specialization](../scripts/kernel/machine/BindDisk.form)
for both the saved job's log and its binary frame. [biEmbedded](../scripts/kernel/machine/BindInputReader.form)
selects the actual four reader and loop entries. [biInputs](../scripts/kernel/machine/BindInputProof.form)
uses the resulting open, read and close transitions, including retries.
Under the local descriptor, range and transfer laws, a nonzero return
means the descriptor closed, the returned length is the file size and
every byte in that range agrees with the file. This does not require an
initial promise about the contents of the destination buffer. The
intervening bookkeeping may change scratch memory. `test_input_application`
changes the read pointer advance, dispatch, prefix and proof arguments.

[fhServicesLaw](../scripts/kernel/machine/BindSpoolCharges.form)
also specializes that implication **inside** the paid result. In addition
to the universal disk theorem, the continuation receives the result of
[fhLoaded](../scripts/kernel/machine/BindSpoolLoad.form) on the original
invocation at the same job. [fhAt](../scripts/kernel/machine/BindSpoolSelectors.form)
fixes both endpoints, after constructing the path and before unlink.
`frSession` applies the result to the actual nonzero frame size, path,
data pointer and capacity. The certified session then contains `BIResult`,
including `BILoad` and its conditional byte, length and close conclusion,
not an unrelated successful read. `test_paid_input` changes both heaps,
the destination, capacity, size and the final evidence selection.

The paired result additionally supplies both file conclusions at once.
[fhJournalLaw](../scripts/kernel/machine/BindSpoolLog.form) uses the same
reader table as the frame, for every pair of log endpoints. The queue
premise still observes an actual `biLog`. At payment `bgDeliver` applies
the byte theorem to the name at slot +8, log buffer, `byLogCap` and
nonzero length of that job. Thus the log and the frame guarantees occur
in the same receipt, with different legitimate I/O endpoints. Neither
one supplies a typing judgment. `test_paid_log` substitutes other
endpoints, capacity, name offset or result evidence.

For a checked source, [btEmbedded](../scripts/kernel/machine/BindRootReader.form)
projects the same 131 entries onto the library traversal and file calls.
[btSources](../scripts/kernel/machine/BindSourceFiles.form) proves the
initial open uses the submitted path, not a different slot selected by
a search. It keeps the actual name check, slot lookup, three stores and
first read. A [successful module read](../scripts/kernel/machine/BindDocuments.form)
uses capacity 131,073, returns a length from 1 to 131,072, pads with
zero just past the file, then checks the text through that endpoint.
The descriptor and byte result applies at **every** finite depth,
including reads of imports and of parents resumed after a child. The
lexer is invoked at the closure's returned state, on the output buffer
and the length computed from that same endpoint. `test_source_reads`
changes the path and its compiled plan together, the buffer, the read
entry in the larger table, and the proof's state or arithmetic arguments.

[baFlatten](../scripts/kernel/machine/BindSourceWalk.form) follows the
same traversal through name validation, the visited-file table, import
headers and comments, child visits, marking a file done and resuming
its parent. The body emitter gives a derivation for the bytes and
line separators it copies. [dcFrontend](../scripts/kernel/machine/BindFrontend.form)
uses the resulting memory, input address and length. Its twelve lexer
entries account for identifiers, keywords, word literals, punctuation,
comments, lookahead and the three fields of each token record.

[ddBound](../scripts/kernel/machine/BindRecognized.form), required by the
[Libraries review](../scripts/kernel/machine/RecheckLibraries.form), takes
the same `BXRecord` as the typed-source proof. It retains the file
and token derivations at the actual intermediate states **also for
the second lexer** when a declaration expands into more source. The
ordered trace preserves the definition or theorem tag, name, type and
body calls, their wrapped results, the associated typing judgment,
restoration of the original cursor and the final count check. This is
an implication for finite admitted executions, not a termination claim
or an assumption that every input parses. `test_source_walk` and
`test_lexical_application` change implementation and plan together.
`test_receipt_states` and `test_bound_input` change intermediate states,
operands and the proof used to connect the receipt.

The [Terms review](../scripts/kernel/machine/RecheckTerms.form) checks
`dtClose dtProject : DDBound -> DTComplete`. [dtProject](../scripts/kernel/machine/BindTermProof.form)
proves the simultaneous induction over the 41 term-reader entries.
[dtEmbedded](../scripts/kernel/machine/BindTermReader.form) selects their
actual bodies from the 131-entry table. [dtClose](../scripts/kernel/machine/BindTermReceipt.form)
uses the very same ordered trace as `ddBound`. It replaces the token,
name comparison, parameter, term and wrapping calls in every row,
including expanded rows. Each replacement preserves the operands,
returned word and both memory states. The term cases include nearest
binder lookup, the earlier-global guard, lifting under binders, alias
and local bindings, left-associated application, parameter groups,
word-literal construction and interning. The induction is universal in
the predicate closed under the [grammar](../scripts/kernel/machine/BindTermGrammar.form).
`test_grammar` checks wrong operands in the derivation and its assembly.

The [third application](../scripts/kernel/machine/BindExports.form) closes
this implication with `ddBound` from the Libraries review. It scans the
permanent node pool for each of the five exact names, rather than using
the transient table of the last frame. Repeated imports of the same
interned declaration are one node. A different commit with the same
name, a missing name, a wrong declaration kind or an inexact conclusion
is fatal. [dgCurrent](../scripts/kernel/machine/BindGraftCurrent.form)
derives the two prior judgments, both reader applications and their
specialization on the same successful `bgFinish` path. [Its witnesses](../scripts/kernel/machine/BindGraftFact.form)
include the actual proof pointer, the key's byte chain, and uniqueness
for the search count **at that call**. It uses the static name buffers,
field separation from intervening stores and the same allocation and
trial conditions as the other applications. `test_graft_implementation`
changes operands and their pinned plans together. `test_grammar_conclusion`
supplies a definitionally equal but structurally changed implication;
`test_ambiguous_global` introduces a second well-typed `dtClose`.

The [fourth application](../scripts/kernel/machine/BindMacroClosure.form)
uses that exact proof term and the exact `DTComplete` reference as its
first argument and first domain, respectively. [diApplied](../scripts/kernel/machine/BindMacroApplied.form)
instantiates the [46-entry induction](../scripts/kernel/machine/BindMacroProof.form)
on the real reader table. It does not assume a successful expansion or
a correct external expander. [The grammar](../scripts/kernel/machine/BindMacroGrammar.form)
records the input guards, comparison and scope results, recursive field
checks, constructor order, and the output calls for the definitions and
proofs. It keeps zero returns wherever a caller can observe them.
[diBatches](../scripts/kernel/machine/BindMacroBatches.form) retains the
raw call, its two states and returned pointer, and adds this derivation
before lexing the resulting bytes. The row checks still refer to that
same batch. `test_expansion` mutates the proof operands;
`test_expansion_implementation` changes a constructor argument, the
incoming goal or the supplied proof, including with a matching changed
plan. `test_expansion_conclusion` uses a convertible but structurally
different implication.

The Receipt review checks `diClose : DIClause` as the actual application
`diCombine fySweep`. The architecture requires [diCombine](../scripts/kernel/machine/BindMacroReceipt.form)
and `fySweep` separately. These are not interchangeable arguments.
The [fifth application](../scripts/kernel/machine/BindExports.form) checks
the second proof applied to `djGrammar` and the fourth proof. Its index
is [one pair](../scripts/kernel/machine/BindWorkLanguage.form): the
reader and the checker used for paid jobs and final proof trials. In the
[result](../scripts/kernel/machine/BindPackage.form), the [language](../scripts/kernel/machine/BindDialect.form)
pairs a dispatch table with a source judgment. The disk, import tree
and frame reader all use the same table at the same job. For a paid
source, [bgDeliver](../scripts/kernel/machine/BindCertificate.form)
supplies the grammar derivation at **that** count and source address
from the same `BXRecord` used for scope and typing. This does not
require the environment to provide a parse. [djLine](../scripts/kernel/machine/BindGraftTrial.form)
checks the application witness and the identical language reference in
the goal. `test_grammar_index` and `test_joint_language` change the
count, source, proof operands or goal index. `test_publication_specialization`
adds an extra implication to the result of the otherwise well-typed
provider. The four earlier applications suffice to check the arguments,
but not the result; the fifth must reject it.

The byte-addressed conclusion uses [one unsigned word model](../scripts/kernel/machine/BindUnsignedLaw.form)
for indexing, memory and I/O. Its primitives are increment, zero and
one, unsigned reachability, and the recurrence equations for addition,
multiplication and subtraction on nonwrapping successors. Addition
itself may wrap. [bnWords](../scripts/kernel/machine/BindUnsignedProof.form)
derives cancellation, the 24-byte record address, ordinal predecessor and
successor cases and the arithmetic used for bounded reads. The input
buffer must be a nonempty, nonwrapping extent. A short read consumes
less than the space remaining, and an interrupted read consumes none.
[The residual invariant](../scripts/kernel/machine/BindSpace.form)
matters because subtraction saturates: if capacity were eight, remaining
ten and transfer one, both computed offsets would be zero. Neither input
proof asks for an advance law at such an unreachable count.
`test_unsigned_machine` requires rejection of wrong residuals, strides,
prefix offsets and arithmetic arguments even under a fresh source pin.

The proof quantifies over memory, system-call effects and the possible
replies of the other frame and queue operations. The mask and separation
conditions must hold at the specified addresses. The RAM proof
requires a faithful address-bit view, nonoverlapping allocation fields,
and the local read and write guards for the current heap.
These are address and lifetime conditions, not assumed values of
successful reads or allocations. The [interning](../scripts/kernel/machine/BindHeapNode.form)
and [temporary heap](../scripts/kernel/machine/BindSnapshot.form) proofs
give field preservation for separate addresses. The [input](../scripts/kernel/machine/BindReadResult.form)
and [output](../scripts/kernel/machine/BindOutputLaw.form) proofs give
byte and length agreement through short transfers and retries under
local file, descriptor, memory and arithmetic laws. None assumes that a
read, write, proof or invocation will succeed.

### Trust boundary and regression checks

The [publisher](../scripts/kernel/build.sh) checks the host and library
pins. It compiles the kernel binder under its own [v2 architecture](../scripts/kernel/machine/LinkProfile.form).
A false success report from the compiler is not proof evidence. The
binder checks actual terms, including its own law applications, before
publication. This does **not** bootstrap trust from nothing. The
seed that compiles and checks the binder, extraction of continuation
plans, machine-code generation and host tools are still trust roots.
The profile has one external assumption:

```text
trust bindIO 4 assume ArchReady ArchAll ArchAll ArchAny ArchAny
```

It permits reads and writes anywhere in caller-visible data and constrains
neither the return nor the failure word. It imposes no runtime checks.
[BindHost](../scripts/kernel/machine/BindHost.form) supplies the handwritten
`_start` and syscall wrapper. `test_binder_trust_boundary` checks the trust
list and that no other linked binder module contains `machine` directives.
It does not prove those instructions correct.
The theorems are conditional on the stated execution, memory and
file contracts; they do not prove every handler implements its contract
on Linux, or prove consistency of the calculus. This is not a proof of
every other mode of the general Form compiler. The machine laws describe
the required CPU,
loader, memory, privilege and device behavior. They do not verify silicon,
Linux, KVM or all behavior of the running kernel.

[BindLog](../scripts/kernel/machine/BindLog.form) requires the expected
successful term checks, including row and charge order. [BindRetain](../scripts/kernel/machine/BindRetain.form)
compares the actual inputs and generated modules again after the checker
jobs for the image finish. After self-review the driver compares the
staged proof library with its source,
and the publisher rechecks its pins before replacing the artifacts. This
detects stale and mixed inputs, not a malicious host swapping a file in
and out during a read. A matching pin is never a proof of a candidate.

[Regression tests](../scripts/kernel/test_linked_bytes.py) alter source,
assembly, bytes, permissions and declarations. They try a missing charge,
a valid proof about the wrong sheet, a weaker theorem with the same name,
a wrong sector order, mismatched prices and console observations, and a
library change during checking. `test_cross_frame_definition` gives only
`Grant3` a different, provable definition of `BLStart`. Form still checks
`give3`, but the binder rejects the frame at source reconstruction.
`test_false_success` changes the source and its matching, well-scoped
frame to assert `Type : Type` while returning a real success log. It must
fail at the proof job, before the later file stability check.
`test_gate_operand` gives `byChecks` a definitionally equal but structurally
different type. The term still checks. The closed application must reject
that type before publication, not merely notice a file change later.
The tests also compare the six pages with an independent traversal of the
original definitions. These are tests of the gate, not additional proof
premises or generators used in production.

Checking ordinary regions in a Linux utility does not verify its handwritten
assembly or recover source obligations bypassed with `--unverified`. Neither
the standalone guest builder nor an arbitrary external assembler invocation
runs this host gate. The remaining whole-machine results below that have
not been ported remain open in Form.

## Linked work evidence

The [0.7 publisher](../scripts/kernel/build.sh) pins the host and evidence,
runs [model preflight](../scripts/kernel/check-model.sh) on `ModelIndex.form`
and extracts `form-kernel.work` from the same Build log as the assembly.
After supervisor layout and link checks it runs `check-model.sh ELF WORK MODEL`.
FIP and tenant links also use this gate. The protected host launcher uses
[Linux event admission](../scripts/kernel/check-linux-events.sh) with its own
raw layout and the same final image pass. See [published files](RESIDENT.md#native-applications-in-form-os).

`check-work.sh` alone covers only the ordinary part:

1. The existing source and linked-image evidence must still pass. Independently,
   [the work adapter](../scripts/kernel/Work.awk) uses GNU `nm` and `objdump`
   on that ELF. It requires exactly the named procedure entries, aligned
   frame prologues, instruction counts and matching calls, branch destinations,
   fallthroughs and returns. The wrapped ELF32 contains x86-64 code. The
   adapter does **not** establish operand semantics or replace the machine
   check. Raw entries delimit regions outside these summaries.
2. Using the same validated edges, the adapter quotes the claims into
   [SystemWork](../FormLang/SystemWork.form). `WRange` bounds a run for
   every preorder with an extensive, monotone tick. `wJoin` composes runs;
   `wFork` covers both choices by proving the range inclusions. `wLinear`
   handles any finite history of repeated trips followed by an exit. A
   stack sample is a local activation (reservation plus 16 bytes), alone or
   with one nested child. The kernel quotation uses bounded numerals up to
   4,096 and ordinary proof budgets; exceeding them rejects publication.
3. [The gate](../scripts/kernel/check-work.sh) checks the resulting file
   in a fresh directory with `./form --check`. It compares the set of
   by-term verdicts to the report: one `kernelBill_` theorem per numeric
   instruction summary (including repeat formulas) and one `kernelStack_`
   per numeric stack bound. Their statements use the **printed** numbers,
   not replacement bounds. Symbolic fields assert no numeric bound.

The full supervisor gate also checks raw machine tapes against linked
instructions and checks effect projections. [Image assembly](../scripts/kernel/check-image.sh)
merges both site plans with extracted text (excluding the Multiboot header).
The `form-model 1` map binds ELF and work digests, text base, length, entry
ordinal and ordered instruction sites. A second byte decoder checks operands
and relative targets. The map is generated, never accepted as proof input
from the caller.

### From ordinary recipes to the linked program

The [compiler](FORM-COMPILER.md#from-a-system-statement-to-a-work-graph)
interprets the ordinary instruction recipes in `bootstrap/host.txt`. The
[recipe gate](../scripts/kernel/check-recipes.sh) imports those same terms
into Form and requires 47 action laws, eight memory footprint laws, six
comparison/branch compositions, saturating subtraction and two call
transfer laws. The laws quantify over operand choices, including choices
absent from this build. They use the actions of [SystemExec](../FormLang/SystemExec.form),
not the assembler's spelling of an instruction.

The [row adapter](../scripts/kernel/Recipes.awk) enumerates complete
nonempty rows and rejects ambiguous operation sequences. For a procedure
with a work report, it selects a recipe witness from `ops=`, not from the
ELF. For compact Linux probes without a ledger it uses the checked source
intervals. A raw site supplies a tag and bytes, **not** an ordinary recipe.
Alignment is explicit. No ordinary row may be split between pages.

For each [quoted page](../scripts/kernel/QuoteModel.awk) Form checks:

1. `imMatch` equates the chosen operations and boundary tags to the ones
   in the encoded image. `imBytes` independently equates encoded text with
   the original section bytes. Neither equality implies the other.
2. `imProduce` uses the [Form encoder](../FormLang/SystemEncoder.form)
   to **generate** the program. The [ordinary operand stream](../FormLang/SystemFields.form)
   carries only addressing mode, frame size and any literal or displacement
   digits. The quotation adapter calculates these fields from the normalized
   **linked** operands, frame sizes and site addresses. For example, it turns
   a destination ordinal into the distance from the next instruction. It
   never copies ordinary instruction tails into this stream. The existing
   link pass still uses disassembly, symbols and the assembler's layout;
   this is not a source-only linker.

   Only the recipe selects the encoding family. An ordinary field cannot
   supply an opcode, a ModRM byte, an operation closure or arbitrary code.
   The Form proof first compares the planned fields with those inferred
   from the observed encoding rules, then proves the generated page exact
   for every continuation. A raw boundary has a separate field for its
   original bytes.
3. Independently, [erase the operation choices](../FormLang/SystemLayout.form)
   but retain operand functions and bytes. `imCompile` proves that loading
   the operation sequence into this richer layout recovers the same modeled
   program. `imLink` preserves its bytes at any base.
4. `imTape` checks dispatch and fetch. `imRun` relates reported and machine
   histories for every finite prefix with arbitrary left and right image
   context. The context is supplied **before** link resolution. `imDirect`
   uses a [runner](../FormLang/SystemRunner.form) that takes actions from
   the recipe sequence instead of redispatching the encoded operations.
   `imAccount` and `imResume` cover accounting and exact resumption, including
   faults, retries, interrupts and idle steps in the model.

The [coverage pass](../scripts/kernel/Coverage.awk) derives an independent
ordered list of required verdicts from the validated site map and page
boundaries. Form checks the site and octet counts on small pages, then
[adds them](../FormLang/SystemExtent.form) while joining pages into units.
For one unit, `imWhole0` is a concrete theorem. For a large image each
unit proves `imPort` on its concrete image, operations, fields and text.
A separate `imWhole0` theorem takes those interfaces as parameters and joins
them in a balanced tree. Its conclusion fixes the order and dimensions.
This is a proof in parts: the adapter matches the checked units to the
parameters; no checker invocation loads the entire supervisor as one term.
Missing, extra or reordered receipts fail the build.

[Composition](../FormLang/SystemFieldJoin.form) concatenates plans and
fields **before** generation. [SlabDone](../FormLang/SystemAssembly.form)
proves the generated image equal to the original. At every base, its linked
text equals the quoted bytes, the one-past address equals base plus byte
length and its direct runner agrees with the report on every finite prefix. [Accounting](../FormLang/SystemTapeAccount.form)
uses those same histories for space, byte, resource and dependency costs.
Splitting a run and resuming at its final state preserves its price for
any event tariff. A site count is not a bound on visits. A bill may still
contain unresolved dependencies.
[Settlement](../FormLang/SystemSettlement.form) requires zero cuts before
`sdCharge` can be used, not merely a finite prefix or a stable expansion.

### What the guarded two-run result assumes

Fix a set of visible addresses. Start two runs with identical control,
registers, stack, world and visible RAM. Hidden bytes may differ arbitrarily.
[The policy](../FormLang/SystemLowImage.form) requires public permission
decisions, admits ordinary reads only if their full span is visible, and
excludes ordinary writes overlapping linked text. Raw transitions on
nonempty instructions must preserve the public relation. Interrupt
decisions must agree and asserted interrupts must produce related steps.
Under these hypotheses `imVisible` and the joined proof give identical
public histories, event prices and peaks of public live measures. Text
integrity additionally requires raw and interrupt steps to preserve each
protected byte. It preserves initial values, not proof of correct loading.

[Counterexample](../FormLang/SystemLowExample.form): a two-byte load at
address 1 sees 0 or 256 when only byte 2 differs. The guard faults both
loads and still allows the adjacent visible read. The guard is a policy
**in the model**, not evidence that deployed page permissions enforce it.

The checker, extraction, decoding, layout and quotation adapters (including
binutils) remain trusted. Permissions, raw evaluation, interrupts, environment,
plans and tariffs are parameters, not verified hardware behavior. This does
not establish termination, branch feasibility, interrupt-stack safety or
cycles. The report is not a runtime release certificate.

```sh
python3 -B scripts/test-program.py
python3 -B scripts/test-work.py
python3 -B scripts/kernel/test_work.py
python3 -B scripts/kernel/test_model.py
python3 -B scripts/kernel/test_linked_bytes.py LinkedBytes.test_publisher
# After bash scripts/kernel/build.sh form-kernel:
python3 -B scripts/kernel/test_linux_events.py "$PWD/.lake/serverless"
```

The controls add work in a re-pinned callee, change ELF edges, rates and
peaks, and replace a recipe by an equally expensive one. They also change
only a planned slot, branch or literal while keeping all linked bytes fixed.
A small cross-unit jump fixture supplies both concrete proofs to the final
rule. Swapping equal-sized units or reusing a proof for the wrong unit
fails. Publisher controls refresh the seals after selected changes to the
adapter or proof library and still require a failure at the expected
declaration before any product is replaced. The Linux host check replays
all pinned tools. It also separates a result save from its call without
changing any bytes. The resulting stand-alone save has no recipe for a
complete source statement and must be rejected.

### Installed execution from supervisor RAM

The [joint supervisor proof](OS-PROOF.md) also checks a decoder without
per-instruction metadata. It relates execution without the modeled
permission guard to the guarded and metered runs up to the first refused
request. For reset through the first compiled argument spill it proves
that the unrestricted prefix actually succeeds. This is a separate,
mandatory application on the same code, not an extra premise on the
earlier guarded theorem.

### Supervisor user-buffer access

The ordinary guest build also checks a **direct** policy. Instead of
intersecting an arbitrary permission with the model guard above, it
uses [the supervisor's actual userOk flow](../scripts/kernel/BufferFlow.form)
as the permission in the linked machine. This is an interpretation of
**mediated data accesses**. It does not assume or prove that every CPU
load or store goes through a system call.

[The access check](../scripts/kernel/access/check.sh) takes the same ELF,
work report, model and newly checked proof directory as the preceding
model gate. It checks the identities and text origin, regenerates the
quotes and compares the pages, ordered units, sizes and Form sources.
[Install.awk](../scripts/kernel/access/Install.awk) generates a typed rule
called `admittedAccess`. It applies `imWhole0` to the ordered `SlabHas`
interfaces proved by the unit checks. Form checks the start address
(`0x10000c`, after the Multiboot header), each unit's size bound and the
sum: the exclusive end is at most `0x400000`. The partition into
power-of-two budgets is conservative. A larger build may need a different
partition. Counts printed by a script are not the proof.

[AgInstalled](../scripts/kernel/access/AccessInstalled.form) ties together
these claims:

* For a nonempty read or write, `userOk` succeeds **if and only if** the
  non-wrapping interval fits in `[2^22, 2^47)` and every byte's page is
  authorized. This covers the first and last partial page as well as the
  interior. A valid mode accepts an empty span even at a bad address. An
  invalid mode fails. The scan uses `n + 2` as sufficient recursion fuel for
  `n` bytes, not as a bound on machine instructions or elapsed time.
* [The page decision](../scripts/kernel/access/AccessRequest.form) uses the
  no-create walk, present/user bits and, for writes, the writable bit.
  A demand marker alone is not a grant. The proof checks the requested
  rights, pool or allocation result, the real `pgEntry` producer, the
  slot store and invalidation order. [The byte refinement](../scripts/kernel/access/AccessRam.form)
  uses `srStore` and `srLoad`, proves the eight-byte readback and frames
  disjoint bytes. The width proof is for the actual constructed entries,
  not arbitrary inhabitants of the higher-order word type. A retry reply
  from `pgFault` requires the authorized entry at that slot.
* `adLive` gives equal public histories, event charges and public peaks
  for every finite prefix from related states. It also preserves initial
  text bytes. The fixed observation uses the readable-byte view. `ajLive`
  permits different observations on each request, selected by public
  data, and uses the entire user interval as the public region. Both
  retain the raw and interrupt relation and byte-frame premises above.

A second mandatory [Form root](../scripts/kernel/access/AccessClients.form)
uses the same `XGrants` contract. For every reply and finite prefix,
`userText` reads only granted source bytes; it must probe again before
reading a new chunk. For `platformUname`, the 390-byte clear and all six
copy destinations fit the granted write span. These are proofs of two
actual caller flows, not of every caller, the private string destination,
or the implementation of the raw copy and clear operations.

The page model takes byte-addressed snapshots, roots and fresh allocation
results as inputs. It proves neither global allocator ownership nor
coherence across visits. It does not model physical aliasing, TLB or
concurrent hardware behavior. The page frame alone preserves initial RAM.
The loaded-image proof below also establishes which bytes are present at
the modeled start.

```sh
python3 -IB scripts/kernel/test_access_laws.py
# After bash scripts/kernel/build.sh form-kernel:
python3 -IB scripts/kernel/test_access.py
python3 -IB scripts/kernel/test_procsystem.py ProcSystem.test_native ProcSystem.test_guest
```

The proof controls reject a missing byte, an inverted probe, a 391-byte
clear after a 390-byte grant, a re-pinned floor change and a swapped unit
witness. The runtime probe compares Linux, KVM and TCG with a path
terminator or a `uname` result exactly at a page end, crossing it by one
byte into a protected page and crossing it after restoring permission.

### Installed invariants and grants

The ordinary publisher checks three distinct things:

1. **Uses of a grant.** `ArchResource_platformUname` checks the 390-byte
   write grant for the fill and six copies. `ArchResource_fxTime` checks
   two eight-byte reads under a 16-byte grant; `ArchResource_fxCheck`
   checks a four-byte read. These apply the language rules directly to the
   reflected procedures. In addition, [AccessTicket](../scripts/kernel/access/AccessTicket.form)
   and [AccessFutex](../scripts/kernel/access/AccessFutex.form) give the
   offset and mode witnesses over the corresponding plans, for arbitrary
   replies, conditional on issuance after a successful probe, liveness and
   preservation of the retained bytes at every sampled prefix.
   [Lease](../FormLang/Lease.form) proves exclusive ownership at a key,
   non-reuse of spent generations and framing of other keys. These are
   unbounded mathematical generations. A key is a base, not a physical
   alias class. This does not impose linear ownership on all user buffers.
2. **Protocol safety.** The checked `ArchInvariant_Loans` starts with
   zero holds and no carrier. [LoanSafety](../scripts/kernel/LoanSafety.form)
   allows a carrier only in the single-hold case and tracks eligibility
   when assigned. A last drop must not leave a stale carrier. The
   [composition](../scripts/kernel/access/AccessProtocol.form) also uses the
   real `localShutdown` and `localStop` plans on the ring and its loaded
   peer. [AccessShutdown](../scripts/kernel/access/AccessShutdown.form)
   restricts their stores to offsets 24, 32 and 40; [AccessDrop](../scripts/kernel/access/AccessDrop.form)
   uses the resulting frame even for an arbitrary shutdown reply. This is
   a single-ring projection. The installed lifetime below covers both rings.
3. **Execution prefixes.** [KernelAdmission](../scripts/kernel/access/KernelAdmission.form)
   proves the access and loaded-image claims on one linked slab. A second
   root, `admittedLoans`, inlines the checked `slabFinish` body of
   `imWhole0` on **the same** ordered unit arguments. This avoids
   elaborating the large binder list twice. Form checks each unit's
   dimensions and the final tree order. Both roots must pass before
   publication.

#### From modeled boot to every machine prefix

[KernelArchitecture](../scripts/kernel/access/KernelArchitecture.form)
starts at ordinal zero with an empty continuation, arbitrary registers,
RAM and auxiliary state. The [load](../scripts/kernel/access/KernelFetch.form)
places the checked text at `0x10000c` and leaves other bytes alone.
`kaStart`, `kaInvariant` and `kaSim` prove initialization, preservation and
simulation for this RAM invariant. [EdgeRam](../scripts/kernel/access/EdgeRam.form)
classifies every runner edge as unchanged RAM, a permitted store, a raw
operation or an interrupt. For an ordinary store, `erSelected` derives its
address, width and value from the same decoded instruction and registers
as the runner. Raw operations and interrupt handlers must preserve the
protected bytes. Ordinary instruction preservation is proved, not assumed.

[KiSystem](../scripts/kernel/access/KernelInstalled.form) checks two
**separate** interpretations:

* An RX guard excludes text writes while permitting other supervisor
  accesses authorized by the supplied policy.
* The [mediated policy](../scripts/kernel/access/KernelPolicy.form) runs
  `userOk` on current pre-state RAM. Page roots and allocation replies can
  change between instructions. `kaDenied` protects any byte not writable
  at this edge, even inside the user range, subject to raw and interrupt
  frames for that byte. A fixed protected set outside the user interval
  containing the text is preserved throughout the run.

In both cases the text and instruction payloads remain resident at every
finite prefix. [Readback](../scripts/kernel/access/KernelReadback.form)
proves equality of the entire modeled history when fetch payloads come
from RAM, including faults, retries and interrupts. Site boundaries,
action tape and tags still come from the checked link. This does not
verify the physical boot loader, derive a processor decoder from bytes,
or show that hardware enforces these policies.

#### Socket loan lifetime

[LoanLifetime](../scripts/kernel/access/LoanLifetime.form) proves for both
rings that a nonzero carrier implies an eight-byte hold count of exactly
one. [LoanInit](../scripts/kernel/access/LoanInit.form) checks the successful
scan iteration and initialization plans for a fresh pair and for reuse.
All four words are reset regardless of prior contents. The [internal
layout](../scripts/kernel/access/LoanLayout.form) is proved. The contract
uses a private allocation at or above `2^47`, an output ending at or below
`2^47`, nonwrapping addresses, descriptor-installation frames and a
separate entry slot. These are preconditions, not a proof that the
allocator chooses such addresses or that installation succeeds.

The [take and drop plans](../scripts/kernel/access/LoanCalls.form) clear
the carrier at offset 131088 **before** writing the count at 131080.
The [old order](../scripts/kernel/access/LoanMiddle.form) admits a checked
counterexample: zero holds with the old nonzero carrier. The induction
includes intermediate stores, nested shutdown and returns, not just the
state at call boundaries.

[LoanLink](../scripts/kernel/access/LoanLink.awk) produces checked encoding
and page equalities for all 113 linked instructions of the two mutators.
Each of the seven heap stores has a [three-tick run](../scripts/kernel/access/LoanRow.form)
including register setup. For each adjacent clear and count update,
[LoanClear](../scripts/kernel/access/LoanClear.form) proves zero carrier at
prefixes 3, 4, 5 and 6 of one linked run. [LoanExecution](../scripts/kernel/access/LoanExecution.form)
incorporates all six ticks into the two-ring induction. These windows
require the correct ring in the frame, stack slots disjoint from the clear,
fitting field addresses, granted accesses and no interrupt in the window.

[LoanResident](../scripts/kernel/access/LoanResident.form) proves the
**joint** result on one uninterrupted RX run. At any prefix `i` where the
four initialization loads are zero (`LiDone`), `lhSystem` proves text
residency and the two-ring invariant at every `i + n`. It does not restart
the machine at `i` or assume a simulation of its remaining steps.
[SuffixGuard](../scripts/kernel/access/SuffixGuard.form) only needs the
[ordinary-write rule](../scripts/kernel/access/LoanPermission.form) on
states reached from this cut, not before initialization or at arbitrary
unreachable states. It is a proof condition, not a new runtime check.

For each ring, a permitted positive-width operand must do one of these:

* miss both fields,
* miss the carrier when it is already zero,
* miss the count when it is already one, or
* write exactly eight zero bytes to the carrier.

[LoanGuards](../scripts/kernel/access/LoanGuards.form) proves the first
three alternatives safe even for partial writes of arbitrary values.
The fourth handles a first hold when the count is zero. It depends on
the actual payload. A [checked regression](../scripts/kernel/access/test/ClearOnly.form)
proves that if the count is not one, the only permitted full carrier
write is zero. An upper bound of `2^47` on all granted intervals also
suffices for a high pair.
Raw operations and interrupt effects must preserve all four words.

[LoanOperand](../scripts/kernel/access/LoanOperand.form) verifies this
choice of operand at every linked store row, including both register
setup ticks. [LoanIssue](../scripts/kernel/access/LoanIssue.form) supplies
the two-ring grants for the clear, the count update after it, recording a
carrier with a single hold, and both final endpoint writes. The frame slots
must identify the intended object. No grant for an unrelated caller or
unexecuted branch is inferred from those seven sites.

The call proofs assume serialized operations, the stated word bounds,
descriptor and peer links. They do not prove that all machine callers meet
these conditions, that every invocation reaches a successful publication
cut, or that unrestricted supervisor code obeys the local grant rule. The
[general lifting rule](../scripts/kernel/access/AccessInduction.form)
still needs initialization and simulation for any further invariant.

For the stock policy, [Induction.awk](../scripts/kernel/access/Induction.awk)
checks the required plans, policies and 34 term receipts, including the
final induction theorem. It cannot supply a proof. Form checks the terms;
[Prelude.awk](../scripts/kernel/access/Prelude.awk) also checks that the
embedded rules match the library. These tests include coherent code and
plan edits, deleted obligations and changed primitive behavior:

```sh
python3 -IB scripts/kernel/test_invariant.py
python3 -IB scripts/kernel/test_pairloan.py
python3 -IB scripts/kernel/test_access_laws.py
# After the normal supervisor build:
python3 -IB scripts/kernel/test_access.py
```

### One supervisor scheduling pass

The normal supervisor build checks the [entry](../scripts/kernel/access/SweepEntry.form)
of `taskSchedule` and one pass, from its
`sweep` label to a return or the next `sweep`. The pass is not a second
implementation. [SweepMachine](../scripts/kernel/access/SweepMachine.form)
connects the five actual [ScheduleFlow](../scripts/kernel/ScheduleFlow.form)
terms for `sweep`, `scan`, `next`, `active` and `skip`. The guest profile
checks these against [Task](../scripts/kernel/Task.form). The interpretation
records requests, replies and stores. Replies may differ on every visit,
even to the same address. Exhausting the recursion bound or using an
unsupported continuation gives a bad trace, not a successful idle.

The entry proof interprets the actual `PTS4` plan. It checks the task and
base reads, saturating subtraction and 8 KiB stride, the three states that
bypass the interrupt callback, and the save versus retirement arguments.
`sqStartExact` connects the resulting frame and index to the scan below.

For **every** reply function and starting event number:

- [sqChecked](../scripts/kernel/access/SweepPass.form) derives a handoff,
  one clock sample and one alarm poll using that sample, then a
  [well-formed scan](../scripts/kernel/access/SweepShape.form). Induction
  on the remaining probes excludes bad traces. A retry can start a new
  pass without idling.
- [sqPaid](../scripts/kernel/access/SweepLedger.form) counts 1 to 256 slot
  visits. Each advances by one from the handoff result or preceding visit,
  wrapping the word and masking to eight bits. Each slot lookup is followed
  by a state read. [The pass theorems](../scripts/kernel/access/SweepDelivery.form)
  show that no slot is repeated. If the pass idles, it has visited **all**
  256 slots and performs one idle followed by one budget check. If the
  handoff result was itself in range, it is then the last visited index.
  [sqExhaust](../scripts/kernel/access/SweepExhaust.form) exhibits a pass
  that actually idles, using all-zero replies.
- Separate laws cover the [borrower and stopped vetoes](../scripts/kernel/access/SweepGuard.form),
  [deadline branches](../scripts/kernel/access/SweepTimeout.form) and
  [retry and completion paths](../scripts/kernel/access/SweepRetry.form).

**When must a thread get service?** [Eligibility](../scripts/kernel/access/SweepResident.form)
specifies only observed values: the target slot maps to this thread, its
state reads as RUN, its leader is fixed and the leader's borrower and
stopped fields read zero. It does not require that the slot be visited.
[The response proof](../scripts/kernel/access/SweepService.form) shows
that a visit to the eligible slot restores that thread and returns zero.
Such a pass cannot idle if the slot is in range. [A concrete pass](../scripts/kernel/access/SweepExample.form)
checks both the eligibility premises and the actual terminal restore.

For [a series of completed passes](../scripts/kernel/access/SweepSeries.form),
256 probes suffice if the slot stays eligible and each incoming cursor is
the last position reached in the preceding pass. Since every pass probes at
least once, [256 completed passes also suffice](../scripts/kernel/access/SweepLimit.form).

**Where does the next cursor come from?** For one stable, unpaired task
map, [cvPlay](../scripts/kernel/access/CursorTape.form) computes it. The
inputs contain frames, initial memory observations and callback replies,
not selected slots or next cursors. Form checks the following steps:

1. [taskAt](../scripts/kernel/access/CursorSlot.form) rejects indices outside
   0–255. [Every visit](../scripts/kernel/access/CursorVisit.form) uses the
   actual lookup, at the table base plus the slot index times 8 KiB.
2. On return, [taskRestore](../scripts/kernel/access/CursorRecord.form)
   stores the thread at offset 8 in the task map. [Re-entry](../scripts/kernel/access/CursorInput.form)
   follows `taskSelf` and the scheduler entry. [Subtracting the base and
   dividing by the stride](../scripts/kernel/access/CursorOffset.form)
   recovers the index when the table pointers do not wrap. On a direct
   jump, [the trace](../scripts/kernel/access/CursorNext.form) supplies the
   actual restart argument instead. Merely visiting a slot does not save it.
3. [The unpaired handoff](../scripts/kernel/access/CursorHandoff.form)
   returns its input after the mode read. [Induction](../scripts/kernel/access/CursorChain.form)
   therefore establishes continuity for every completed pass from **any**
   initial position. A paired turn can reload a different bank's cursor;
   this conclusion does not apply across arbitrary bank changes.

[cvService and cvPassBound](../scripts/kernel/access/CursorService.form)
now require only the layout and mode conditions, enough probes or completed
activations, and the RUN, leader and veto read conditions for an in-range
slot. [cwRotation](../scripts/kernel/access/CursorExample.form) exhibits one
256-activation input that serves **every** slot for any initial position.
It uses synthetic reads and a nonzero example table, not a physical boot.

The projection tracks the current task as a logical field. It assumes
serialized execution, valid memory and a stable table, that the auxiliary
copies and effects do not alias this field, and no intervening rewrite
between restore and re-entry. It does not prove RAM ownership, that every
callee returns, or that a future activation will be delivered.

The [link check](../scripts/kernel/access/SweepLink.awk) requires the exact
cut arguments and ordered call roles. It includes the incoming call from
`kernelTrap` and every direct call and jump in `taskSchedule`, `taskAt`,
`taskSelf`, `taskRestore` and `taskHandoff`. Local rows are scoped to each
procedure. Raw targets use the authenticated export PC, which excludes
alignment padding. The check resolves these destinations independently
of the observed displacement, computes relative displacements and
checks the calculated encoding against the observed bytes, then requires
Form equalities at the corresponding [sites](../scripts/kernel/access/SweepSite.form)
of the already checked pages. Shifting the destination by one byte
fails even if opcode, ordinal and price stay the same. The [gate](../scripts/kernel/access/check.sh)
requires each named term before publication.

The transfer equalities do not show that a physical CPU produces the
modeled replies. The count is **slot visits**, not cycles or a bound on
work inside callees. Layout and source adapters remain trusted as above.

```sh
python3 -IB scripts/kernel/test_sweep.py
# After a normal supervisor build, including same-price redirection:
python3 -IB scripts/kernel/test_access.py
```

## Costed program transfer

[Executable semantics](FORM-LANGUAGE.md#executable-semantics) gives a
contract for the very rows used by the compiler. It is not a statement
that a Form instruction costs one machine instruction. The translation
proofs below connect a successful Form walk to a machine path and count
the work on **that path**, not on a separately supplied trace. A jump
that revisits a block pays for it again.

```sh
bash scripts/kernel/machine/check.sh ./form program
python3 -B scripts/test-program.py
python3 -B scripts/test-cost.py
python3 -B scripts/test-cost-native.py
python3 -B scripts/kernel/test_program_bytes.py
python3 -B scripts/kernel/test_object_homes.py
```

The first command is required by the normal kernel publisher. It checks
ten builds: sum, branch and store on both scalar targets, two placements
of the same SysV leaf, and two vector programs. It pins the library and
examples, compiles the original, generates evidence from **that build**,
and recompiles the same source with the evidence. Form must check the
required declarations and the two artifacts must be **byte-identical**.
The quotation scripts propose terms, not facts: the regression suite
changes a proposed operand, drops a high byte, undercharges a load and
omits a required proof, without changing the implementation.

To check a different contract, use one of these forms from the repo root:

```sh
gate=scripts/kernel/machine/check.sh
bash "$gate" ./form program rv64 FormLang/ProgramSum.form
bash "$gate" ./form program object FormLang/ProgramLeaf.form leaf 0 6 '6:rax,7:r10'
bash "$gate" ./form program object FormLang/ProgramLeaf.form leaf 0 6 stack
bash "$gate" ./form program rvv scripts/kernel/machine/ProgramWindow.form
```

Here the input is a source file, **not** a binary plus a separately
written model. Use one import and one literal theorem header with simple
identifiers on a single line. Supported pairs are `import Program` with
`theorem NAME : Satisfies SPEC @image :=` and `import ProgramResult` with
`theorem NAME : Returns EXPECTED @image :=`. The latter supplies the
computed `prDerived` spec on the same image. This machine transfer tool
needs a `ProgSpec` and does not accept `Finishes` alone. For `object`,
follow the filename with
the symbol, numeric base, return register(s) or `void`, and optional
[homes](FORM-HOST.md#sysv-leaf-objects). These commands check in temporary
directories; they do not publish the user's artifact or replace the
publisher's fixed inventory. They fail rather than skip unsupported cases
or oversized proof terms.

For both scalar targets [ProgramRows](../scripts/kernel/machine/ProgramRows.awk)
builds a case split at every PC and a past-end case. The reachability
[invariant](../scripts/kernel/machine/ProgramSites.form) starts at row zero
and is closed under the actual `prStep`. Access permissions are required
at reachable memory operations. The results are conditional on the stated
representation and hardware laws; they do not establish those laws for a
particular computer.

* **Scalar RV64.** [prRVSource and prRVPrice](../scripts/kernel/machine/ProgramRV.form)
  use a table of actual source steps and decoded actions (`PrRVTable`), a
  closed invariant and primitive representation laws for opcodes 0–7.
  [RvBridge](../scripts/kernel/machine/RvBridge.awk) generates `rlTable` for
  one nonempty quotation range. [rlCertified](../scripts/kernel/machine/ProgramRVTransfer.form)
  applies the transfer to the source proof, `@image` and `@payload` in the
  ELF build. [rpTransfer](../scripts/kernel/machine/RvPrice.form) counts
  the four-byte words in **visited row expansions**. The setup before
  the payload and the terminal ECALL are outside this price. Mapping,
  target arithmetic, register and RAM representation, address relocation,
  fetch and safe-store premises are explicit.
* **x86-64 SysV.** [sysTransfer](../scripts/kernel/machine/ProgramSysV.form)
  converts a scalar contract and per-PC evidence to a virtual execution
  under a closed invariant, register and memory laws and access permissions.
  [sysPhysical](../scripts/kernel/machine/ProgramSysVBill.form) uses this
  history, the physical bill and the existing stack, loader and ABI
  premises. [ObjectRows](../scripts/kernel/machine/ObjectRows.awk) handles
  opcodes 0–9, including subword accesses. Two proof roots share the same
  quotation and [generated table](../scripts/kernel/machine/ObjectBridge.awk):
  `leafHistory` produces the history and `leafPhysical` uses it with
  `leafBilled`. The split keeps the roots within checker capacity.
  [vPrice](../scripts/kernel/machine/VirtualPrice.form) counts
  visited blocks and fetched bytes; [vBill](../scripts/kernel/machine/VirtualBill.form)
  counts instructions and architectural data bytes read and written,
  including entry and return, for both direct and spilled code.
* **Mixed RV64 / RVV.** [pmPriced](../scripts/kernel/machine/ProgramMixed.form)
  uses a chain of matching row steps and determinism of the Form walk.
  [MixedBridge](../scripts/kernel/machine/MixedBridge.awk) generates `leafPriced`
  for straight-line programs with setup first, then scalar opcodes 0–5 and
  vector opcodes 17–29. The literal proof reads all eight little-endian bytes.
  The span checks must reduce successfully. [Broadcast](../FormLang/ProgramBatch.form)
  and [four-word copy](../scripts/kernel/machine/ProgramWindow.form) use the
  actual payload. Setup, lane representation, guards, mapped code, readiness
  and memory preservation remain explicit. [mpVerified](../scripts/kernel/machine/MixedPrice.form)
  folds charges and fetched bytes over decoded steps; `mpConfigFour` counts
  four instructions in the configuration prefix, **before** the VL test.
  This builds verified compact rows, not a verified vector ELF.

To see why placement matters, [ProgramLeaf](../FormLang/ProgramLeaf.form)
adds nine to argument 0 in **two Form instructions**. The gate also builds
both [placements](FORM-HOST.md#sysv-leaf-objects) and proves these whole-text
counts for the two actual straight-line objects, from entry through RET:

| `--homes` | Instructions | Data bytes read | Data bytes written | Proof |
|---|---:|---:|---:|---|
| `6:rax,7:r10` | 16 | 56 | 48 | [leafDirectCost](../scripts/kernel/machine/ProgramDirectCost.form) |
| `stack` | 38 | 32 | 232 | [leafStackCost](../scripts/kernel/machine/ProgramStackCost.form) |

The direct version reads back saved registers on return. The spill version
has a different frame and more stores. None of these counts predicts cache
misses, cycles or wall time. The ordinary host [translation checks](FORM-HOST.md#checking-emitted-code)
do **not** instantiate these transfer proofs for every new program. Use the
`program` commands above to check that additional link for a specific build.

## Native scalar SysV objects

Both kernel publishing paths compile Reset, Dispatch, Invoke and Ready
and require [a whole-object witness](../scripts/kernel/machine/ObjectProduct.form)
for each. These are the resident leaves, not inputs to the Linux-ABI
supervisor. To check another small leaf:

```sh
d=$(mktemp -d)
./form --kind rows examples/double.form "$d/double.rows"
./form --object double --return 2 examples/double.form "$d/double.o"
bash scripts/kernel/machine/check.sh ./form object "$d/double.rows" "$d/double.o" double 0 2
python3 -B scripts/kernel/test_object_bytes.py -v
```

If the compiler was given `--homes MAP` or `--homes stack`, pass the same
two arguments immediately after `object` in the checker command. The
request is input to the independent placement check, not read back from
the proposed object.

The last three object arguments are the symbol, immediate memory base and
result registers (`void`, one index or two comma-separated indices). The
[envelope reader](../scripts/kernel/machine/ObjectFile.awk) checks the
canonical relocatable, including section boundaries, padding and symbol.
[Quotation](../scripts/kernel/machine/ObjectQuote.awk) proposes an assignment,
row addresses and a decomposition of the literal ISA and text bytes. Form
checks `objectLinked` against **both** tapes. A proposed home must agree with
the read and write operands, the inverse map, arguments and results. A spill
must use the signed slot displacement from the biased frame pointer. The
[ordered suffix proof](../scripts/kernel/machine/ObjectBody.form) checks row
widths, forward and backward displacements, fall-through, jumps to the end,
and the result moves and RET. It cannot discard unreachable rows.

[Each block](../scripts/kernel/machine/ObjectMachine.form) decodes according
to its bytes and frame mode, not the desired result. The proof compares its
live register, flag and memory effects with the allocated statement, including
aliased operands, saturating subtraction, and word and subword accesses.
[Execution](../scripts/kernel/machine/ObjectRuns.form) constructs the same
sequence of byte fetches and a matching live output for every guarded source
path. `oFromEntry` executes the prologue from the loaded entry before using the
continuation. A visit is a block, not a hardware cycle.

The final gate starts **before allocation**. For each actual pair of tapes
Form derives [objectVirtual](../scripts/kernel/machine/VirtualProduct.form)
from the same certificate. It proves an ordered decoding into operations on
[original virtual registers and logical memory](../scripts/kernel/machine/VirtualISA.form),
not just the assigned x86 registers. A row update changes the destination
and preserves every different name. Heap effects use the source operands,
widths and scale. Changing an allocation, instruction or slot must still
satisfy these equations, including when source and destination alias.

[The universal theorem](../scripts/kernel/machine/VirtualLinked.form)
proves the [calling convention](../scripts/kernel/machine/VirtualSysV.form)
for **every** such `VProduct`. The driver checks both roots from the same
snapshot. Checking the generic proof once per batch avoids expanding
the 27-cell initialization proof together with all the literal operands.
A missing conclusion in either root rejects the batch.

* Start with the incoming six SysV arguments, a return word and room for
  the actual pushes. Direct temporaries inherit their assigned registers;
  spilled temporaries start at zero. [The header](../scripts/kernel/machine/VirtualEntry.form)
  establishes the saved frame and logical register agreement from the
  six or 27 pushes. The spill pointer is at SP + 104.
* Given a [logical path](../scripts/kernel/machine/VirtualPath.form) from
  row zero to the end, [induction](../scripts/kernel/machine/VirtualExecute.form)
  produces its actual fetched blocks. No allocated path or target run is
  supplied. Heap stores must preserve loaded code, saved words, the return
  address and spill slots. [Separation](../scripts/kernel/machine/VirtualRights.form)
  is expressed in local read/write laws, not a promise about final registers.
* [The exit](../scripts/kernel/machine/VirtualClose.form) handles all
  seven return templates, including the implicit AX result. The physical
  run includes the header and RET. Its live projection has the specified
  result words, restored RBX, RBP and R12–R15, caller SP + 8, the original
  return PC and the logical final heap on the permitted region. This is
  not equality of dead scratch, flags or the contents of the stack frame.

This proves the correctness of an **accepted allocation**, not that the
allocation algorithm always succeeds or a source program terminates.
Assumptions include faithful quotation and file reads, the Form checker,
word operations, register read/write laws, correct loading and relocation,
valid accesses, stack space and memory separation. There is no concurrency
or external linker proof. Large objects can still exceed Form's resource
limits and are then rejected. The standalone compiler's existing translation
checks do not themselves run this host proof driver. Raw opcode fixtures in
the tests are not evidence of verified source.

## Native scalar RV64

Both builds also emit RV64 files for the same four leaves and check the
serialized ISA against the payload in **that file**. These are additional
target checks, not code executed by the x86-64 supervisor. For one example:

```sh
./form --check scripts/kernel/machine/RvFromReset.form
./form --check scripts/kernel/machine/MonitorExecution.form
./form --check scripts/kernel/machine/MonitorFile.form
d=$(mktemp -d)
./form --kind rows FormLang/KernelReset.form "$d/reset.rows"
./form --kind elf FormLang/KernelReset.form "$d/reset.elf"
bash scripts/kernel/machine/check.sh ./form rv64 "$d/reset.rows" "$d/reset.elf"
python3 -B scripts/kernel/test_rv_bytes.py -v
```

* [Records](../scripts/kernel/machine/RvRecords.form) consume all 32 bytes
  of each input row. [Instruction rules](../scripts/kernel/machine/RvIsa.form)
  use the actual four-byte little-endian words. Proofs cover literal construction
  including signed digits and ADDIW, modular addition, saturating subtraction
  with aliases, scaled LD/SD, SFENCE.VMA, BEQ and JAL. Branches must satisfy
  **both** the source row calculation and the signed byte displacement in
  a single layout, including backward edges and jumps to the stopping ECALL.
* [Linkage](../scripts/kernel/machine/RvProduct.form) starts at payload
  offset zero. The ordinary leaf certificate eliminates to `RVImage` by
  `rvChecked`. For larger files the driver checks contiguous literal
  `RVChunk` proofs separately against the same table and asks Form to
  [compose all their interfaces](../scripts/kernel/machine/RvParts.form).
  It checks the exact ordered range census and every named proof. This
  avoids normalizing the entire execution proof on concrete machine data.
  The host is trusted to quote the inputs and match the submitted arguments
  to the linker. A missing range or exceeded checker bound is a refusal.
* [Execution](../scripts/kernel/machine/RvExecution.form) takes one
  contiguous initial load, a protected code region and a guarded source path,
  not a successful target run or a list of future fetches. It constructs a
  decoded RAM execution with the same retired-byte trace and final visible
  predicate, preserving the payload and terminal ECALL. The scratch register
  x4 is hidden. [One-step progress](../scripts/kernel/machine/RvReady.form)
  works at any entry in the sheet with the store frame law and exclusion of
  the eight SD locations from protected code. [Prefix progress](../scripts/kernel/machine/RvProgress.form)
  gives at least one four-byte word per source visit, not a cycle estimate.

### From the RV64 ELF entry to the payload

[rbFromReset](../scripts/kernel/machine/RvFromReset.form) starts at the
ELF entry, not with a preinitialized scalar machine. For every guarded
source prefix that works with the visible registers zero, it constructs
a machine path from **arbitrary incoming register values**. The trace is
the actual 240-byte entry followed by that prefix's retired instructions.
There is no supplied reset execution or replacement RAM at the boundary.

* [The ELF header](../scripts/kernel/machine/RvEntryHeader.form) fixes a
  single load segment at file offset 4,096, entry and load address
  `0x80000000`, and the file and memory sizes. The checked segment length is
  16,384 plus the payload bytes. The reader bounds the sizes before the
  32-bit addition. The vector and payload addresses are entry plus 2,048
  and 16,384 respectively.
* [RV64 entry](../scripts/kernel/machine/RvStartup.form) fetches and
  executes the 60 words. It derives the values passed to the seven CSR
  operations on MTVEC, PMPADDR0, PMPCFG0, SATP, MSTATUS and MEPC, sets
  x3, clears x5–x31, samples MINSTRET into MSCRATCH, clears x4 and takes
  MRET to `0x80004000`. [Readback](../scripts/kernel/machine/RvClearRead.form)
  establishes the zero bank from register read-after-write and preservation
  of zero under other zero writes. The counter value is not a timing claim.
* [The linker](../scripts/kernel/machine/RvCold.form) uses that bank and
  the same RAM for the payload. The [quote](../scripts/kernel/machine/RvQuote.awk)
  checks the actual header, entry and payload. Both the single-range and
  split-range roots require the checked reset law for those bytes. The
  [publisher](../scripts/kernel/machine/check.sh) checks this universal
  proof once per batch, with the same proof modules as the per-file roots,
  and emits no acceptance report if any member or proof stage fails.

### From ECALL to the monitor status store

The [monitor](../scripts/kernel/machine/MonitorExecution.form) is 200 RV64
words at `0x80000800`. The file proof compares **all 800 bytes** beginning
at file offset 6,144 with the instruction tape used by the execution proof.
The host's envelope comparison is not the evidence for that equality.

* [mtBoot](../scripts/kernel/machine/MonitorCold.form) specializes the
  reset theorem to a guarded scalar path ending at the terminal ECALL.
  [CSR readback](../scripts/kernel/machine/MonitorInstalled.form) recovers
  MTVEC and the saved counter sample. The same protected memory carries the
  vector through [payload writes](../scripts/kernel/machine/MonitorProtect.form).
  [mtEcall](../scripts/kernel/machine/MonitorEcall.form) uses the final PC,
  RAM and register bank, not a fresh monitor state. Its transition models
  a nondelegated S-mode ECALL: MEPC is that PC, MCAUSE is 9 and MTVAL is zero.
* For **either** branch at monitor entry, Form constructs a finite path to
  the finisher store. It checks the instruction fields, the 544-byte branch,
  and both decimal loops. [mtDigits](../scripts/kernel/machine/MonitorWidth.form)
  constructs at least one digit even for zero. [mtFill](../scripts/kernel/machine/MonitorFill.form)
  pushes low digits and [mtDrain](../scripts/kernel/machine/MonitorDrain.form)
  reads them back in print order. [Code preservation](../scripts/kernel/machine/MonitorCode.form)
  keeps the whole vector readable while scratch RAM changes.
* The [output predicate](../scripts/kernel/machine/MonitorSpec.form) records
  bytes sent to `0x10000000`, including leading and trailing LF. Cause 9
  prints `[rv64] instret=N` with the word difference of the two samples and
  writes `0x5555` to `0x100000`. Other causes print
  `[rv64] FAULT mcause=C mepc=P mtval=T` and write `0x13333` there.
  The proof reaches the store with the following spin instruction present.
  It does not assert that a device shuts down, that the UART drains, or that
  a particular fault occurs in a payload.

The native checker bounds normalization. It checks two roots against the
same snapshot: `mtChecked` constructs [MTChecked](../scripts/kernel/machine/MonitorWitness.form)
for the fixed tape, and [mtVerify](../scripts/kernel/machine/MonitorFile.form)
consumes it for every admitted file. The driver requires both before
reporting **any** result. The tests change a monitor byte after envelope
checking, remove each proof, and corrupt branch, digit, CSR and output rules.

Assume the ELF reader and loading, word and register laws, permitted CSR
and device effects, MRET, compatible translations, the stated data base,
successful accesses and no interference. The monitor assumes a private
20-byte descending scratch window below `0x800f0020` and the unsigned word
bound that twenty divisions by ten yield zero. The reader still checks
the page tables against the compiler layout. This does not prove a page
walker, external memory ordering, vector execution, or that arbitrary
programs respect the guards or terminate. It does not turn an unverified
fixture into verified source.

## Native mixed RV64 payloads

Both publication paths require this check, which can also run independently:

```sh
bash scripts/kernel/machine/check.sh ./form rvv
python3 -B scripts/kernel/test_rv_bytes.py -v
```

[VectorBatch](../scripts/kernel/machine/VectorBatch.form) uses all 14
vector tags, a backward jump, a conditional exit and scalar arithmetic.
Its source proof fixes the 21 compact rows. In a single normal compilation,
Form also checks `compilerVerified` for **both** `mvRows @image` (672 bytes)
and `mvBytes @payload` (216 bytes). The binary folds are interpreted directly
as [four 64-bit little-endian fields](../scripts/kernel/machine/MixedCells.form)
and [ordered octets](../scripts/kernel/machine/MixedRaw.form). The frame
reader and chart generator propose literals; neither supplies an equality.
Changing a vector add to a subtract *in both proposed streams* preserves
local agreement but fails the transport from the compiler's `@image`.

[MVVerified](../scripts/kernel/machine/MixedLink.form) packages the universal
proof and its specialization at their checked types. `mvFinish` eliminates
the package to [MVImage](../scripts/kernel/machine/MixedProduct.form).
This avoids normalizing the entire proof on the literal program a second
time. The remaining multi-second check includes every row and literal
comparison. The universal theorem is not specific to the fixture:

* [mvMeaning](../scripts/kernel/machine/MixedMeaning.form) reconciles
  [compact operations](../scripts/kernel/machine/MixedRecord.form) with
  [decoded words](../scripts/kernel/machine/MixedIsa.form), including
  OP-V operand order, immediate inversion, broadcasts and all eight
  binary operations. Scalar branches target the same mixed layout.
  [mvEnter](../scripts/kernel/machine/MixedBegin.form) configures VS,
  checks VL and establishes the two physical bounds and cleared groups
  from arbitrary incoming scratch and vector state. Only initialized
  groups can be used. A failed VL comparison reaches the setup EBREAK.
* Permissions refer to the **unscaled** word index. The four lanes fit
  iff the index is in [0,4093) or [4608,16777213), for the 128 MiB
  layout with the UART page excluded. Both [admission](../scripts/kernel/machine/MixedAllowed.form)
  and [denial](../scripts/kernel/machine/MixedDenied.form) follow fetched
  branch instructions. On denial, the offending row reaches its own
  EBREAK without performing the access. [mvSafeStore](../scripts/kernel/machine/MixedPreserve.form)
  derives code preservation for all four disjoint-from-code store footprints.
* [mvRun](../scripts/kernel/machine/MixedRun.form) starts at payload
  offset zero with one contiguous read. Every [guarded source prefix](../scripts/kernel/machine/MixedSource.form)
  yields an actual instruction path with its stated visible endpoint
  or the specified refusal. The source does not supply target fetches
  or a target run. The proof does not assume sequential retirement of
  instructions skipped by a branch.

As for scalar code, the primitive machine operations must implement the
stated RV64 laws. This includes unsigned comparisons, subtraction by 515
above the lower bound, e64m2 with four active lanes (`vstart = 0`,
VLEN at least 128), successful accesses, register-group and memory laws,
and no interference. TP, unspecified tails and dirty-status changes are
not source observables. Neither termination nor arbitrary program safety
follows from the translation proof. **No vector ELF is admitted**:
the public ELF writer requires a scalar image. The vector theorem concerns
its actual lowered payload, not ELF reset, monitor or physical hardware.

## Legacy reference checks

From the repository root, with the pinned Lean toolchain and a built
`form` executable:

```sh
lake build FormLang.Machine.LiveImage FormLang.Machine.ExecProof \
  FormLang.Machine.Generated FormLang.Machine.NaturalTrace \
  FormLang.Machine.ArenaGenerated FormLang.Machine.ObjectProgress FormLang.Machine.RVProgress
lake env lean scripts/kernel/MachineAudit.lean

d=$(mktemp -d)
./form --kind rows examples/double.form "$d/double.rows"
./form --kind elf examples/double.form "$d/double.elf"
./form --object double --return 2 examples/double.form "$d/double.o"
lake env lean --run scripts/MachineCode.lean \
  rv64 "$d/double.rows" "$d/double.elf" \
  sysv "$d/double.rows" "$d/double.o" double 0 2
```

The last three operands are the exported symbol, base address (`arg3` for the runtime
arena in RDX) and result register (also `void` or a pair such as `4,5`). The checker requires a separate
row file; it does not disassemble the output to invent its own specification.
The legacy driver accepts `vector ROWS ELF` for an independently supplied
mixed file, not as permission for the public compiler to emit one. The default compiler's
[native linkage checks](FORM-HOST.md#checking-emitted-code) are separate
from these Lean checks. The Lean theorems do **not** say that all native
validator successes imply Lean acceptance, or prove the parser and frontend
correct for arbitrary input.

To check the linked kernel and Linux programs, run `scripts/check-resident.sh`.
It regenerates files and runs the reference gates and execution and corruption
tests. To recheck just an existing application supervisor:

```sh
lake env lean --run scripts/MachineCode.lean \
  kernel scripts/kernel .lake/serverless/form-kernel.elf
```

The short `scripts/kernel/build.sh form-kernel` path intentionally needs no
Lean. It runs the native gate instead of this legacy check. The full reference bootstrap,
`scripts/bootstrap.sh --check-reference`, also runs [NativeAudit](../scripts/NativeAudit.lean)
and [the scalar, seed and mixed controls](../scripts/test-machine-code.py).
The audit requires every `FormLang/Machine` source in its imports and rejects
unexpected axiom dependencies, including in private helpers. The allowed
Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. These audits
check proofs, not assumptions about the outside world. Actual file reads,
checker execution and the correspondence between the modeled and real
machines are separate trust boundaries.

## What the generated-code proofs cover

[Generated.end_to_end](../FormLang/Machine/Generated.lean) starts at the
modeled proof-carrying compiler, **not** a successful machine check.
For every installed scalar or mixed RV64 file it derives the independent
check, the exact correspondence with the proof call's ISA snapshot and
cold execution. It retains the existing seed, service and operating-system
contracts and the destination-preservation result on failure.
`Generated.checkedBuild` also works directly from the shared-fragment receipt.
The proof uses [bounds on all lowered scalar operands](../FormLang/Machine/ScalarWords.lean)
and [inversion of compact vector jumps](../FormLang/Machine/ExpandedRows.lean),
including jumps to the terminal instruction. It does not extend the modeled
frontend's language to every input accepted by the shipped CLI.

* [Target.checked](../FormLang/Machine/Target.lean) gives unique canonical
  32-byte rows, without trusting an instruction map supplied by the emitter.
  [RVCold.rv64](../FormLang/Machine/RVCold.lean) constructs framed RAM and
  relates the scalar program to reset, loaded bytes and execution up to the
  payload ECALL. ADD wraps. Memory references need to be defined and mapped.
  [RVProgress](../FormLang/Machine/RVProgress.lean) covers nontermination and
  exact retirement prefixes. This is not an ECALL delivery or UART proof.
* [VectorBoot.cold](../FormLang/Machine/VectorBoot.lean) derives placement
  from acceptance, including the boundary with monitor scratch. It relates
  live physical prefixes and fetched ECALL, and finite and unbounded behavior
  under `Capable` and `ScalarRAM`. In particular this requires a suitable
  vector configuration, including e64m2 and VLEN of at least 128.
* [ObjectGenerated.sysv](../FormLang/Machine/ObjectGenerated.lean) proves
  the scalar SysV writer correct from a successful **generation**, without
  a checker premise. It constructs the allocation, both register and spill
  instruction sequences, branch fixups and ELF container. The source guards
  check operand and return registers, branch destinations, symbol length
  and text capacity. [ObjectAllocated.correct](../FormLang/Machine/ObjectAllocated.lean)
  proves the two allocation passes preserve argument homes and cover all
  operand and result registers. The reference command above compares the
  native object byte for byte with that writer as well as decoding it.
  This does not assume or prove that every native frontend invocation
  produces the same ISA or succeeds.
* [ArenaGenerated.sysv](../FormLang/Machine/ArenaGenerated.lean) handles
  the register-only `arg3` writer with the live RDX base for every caller.
  It checks register availability, the reserved RDX home, ABI, branch
  and capacity limits before writing. The checker compares the full
  object against this writer as well as decoding it independently.
* [Target.sysv](../FormLang/Machine/Target.lean) covers register and spilling
  x86-64 leaves. `Target.arena` checks the runtime-base object once for all
  callers. Both cover instruction counts, calls, returns and memory, including
  reverse execution for defined programs. [ObjectProgress](../FormLang/Machine/ObjectProgress.lean)
  gives progress for nonreturning programs. [NaturalTrace.sysv](../FormLang/Machine/NaturalTrace.lean)
  connects the word implementation to natural-number ISA executions when
  literals and sums fit and memory references are in range. Caller stack
  separation, code stability and the specified ABI matter. No dynamic linker
  is modeled.
* [ExecLink.covered and execution](../FormLang/Machine/ExecProof.lean) relate
  every ordinary site in accepted Linux ELF64 images to its parsed source
  row, linked instructions and execution. They also cover reverse runs and
  division faults under the stated entry conditions. The checker reports
  explicit assembly intervals separately. Their location, not arbitrary
  assembly semantics or Linux syscall behavior, is certified. See
  [CheckSystems](../scripts/kernel/CheckSystems.lean) for the link-order input.
* [LiveHost.execute](../FormLang/Machine/LiveHost.lean) locates all 57 installed
  module bodies in a verified live compiler. The 13 guest slots have a
  fuel-indexed simulation. The 44 host slots require the named path, entry,
  service and stack contracts. Proving these bodies does not prove every
  possible command-line response.

## From a kernel ELF to a running CPU

[FullImage.verified](../FormLang/Machine/FullImage.lean) starts with
`Kernel.admit inputs file = .ok image`. This legacy result concerns the earlier 41-module application
supervisor `form-kernel.elf`, **not** the separate service fixture
`resident.elf` or the host launcher. It uses the following layers:

1. Parsing, order, labels, relocations, globals and both entry points are
   bound to the same file. Every executable address has a loaded byte and
   boot-time permissions. For the fixed prefix, any changed byte with the
   suffix and inputs held fixed forces rejection. For generated code, the
   containing site has a [decoding and execution proof](../FormLang/Machine/Refine.lean).
2. [BareCPU](../FormLang/Machine/BareCPU.lean) receives the file and a world,
   not the source map. Ordinary instructions fetch from current RAM. The
   fixed boot, trap and service sequences use checked templates with specified
   architectural effects. Their steps do not represent individual hardware
   cycles. Stack provenance uses saved frame and return words in RAM.
3. [Through](../FormLang/Machine/FullImage.lean) relates *all* source boundaries
   and intervening CPU ticks, RAM and observable results, the ordered device
   stream, faults and terminal behavior. It covers repeated user returns and
   re-entry, not just reset or a successful terminating run. For any world
   and finite horizon, [Preflight](../FormLang/Machine/Preflight.lean) gives
   the prefix up to the first unmet sufficient condition. This frontier is
   not itself a hardware exception.
4. `FullImage.Safe` uses bounded
   outstanding recursive calls, separated pointer writes and translated user
   writes. [Platform.execution](../FormLang/Machine/Platform.lean) instead
   takes virtual user writes and two **source-state** obligations on the
   requested interval. [Access.Data](../FormLang/Machine/Access.lean) checks
   facts about saved table levels, interpreter flags and watched descriptor
   kinds. These and the linked call graph suffice for at most four charged
   edges; other calls use their certified frame prices. `Platform.Ranges`
   requires the requested non-slot destinations to stay within separated
   [regions](../FormLang/Machine/Destinations.lean). Neither requires a
   successful machine run. The admission check alone does not establish
   those two dynamic invariants for every possible workload.
5. [VirtualDelivery](../FormLang/Machine/VirtualDelivery.lean) walks the
   current four-level page tables for each byte. A denial preserves the
   successful prefix, identifies the first denied address and uses the
   model's explicit vector-14 policy. Translation is not silently frozen:
   [PagedUser.fixed](../FormLang/Machine/PagedUser.lean) justifies a snapshot
   only with table ownership. This is not a proof of the user program or of
   hardware fault delivery.

[LiveImage.end_to_end](../FormLang/Machine/LiveImage.lean) removes the
caller-chain and depth premises. [RankCheck](../FormLang/Machine/RankCheck.lean)
looks only at the current source operation. A recursive call can require a
relation on the page-table level, ELF loader flag or descriptor kind. A
pointer write must avoid code, protected descriptors and the live caller
stack. The proof [maintains the suspended records](../FormLang/Machine/RankStep.lean)
across ordinary steps, helpers, interrupt wakeups and repeated traps. At
every tick with a supervisor CPU state, [ZoneTick](../FormLang/Machine/ZoneTick.lean)
bounds RSP between `0x16cf50 - 3144` and `0x16d000`, including inside
prologues and returns. The 3,144 bytes come from a 1,800-byte static price
and four 336-byte recursion charges.

`LiveImage.result` quantifies over all device and virtual user responses.
Either all prefixes satisfy the local check and have the above guarantees,
or there is a first unmet check. The theorem identifies the failing call
or the first protected byte in the requested write and proves execution up
to that point. It does not prove that every workload passes those checks.

The model assumes a single core, coherent mapped memory, the specified
privileged instructions, interrupt and device contracts and the chosen
user interleavings. It does not implement a general x86 decoder, all paging
and TLB effects, DMA, arbitrary asynchronous interference or fairness.
The [executable regressions](../scripts/kernel/MachineRun.lean), including
reset, trap delivery, `gettid` and timer paths, are tests of the model against
linked bytes. Guest boot and application tests are additional evidence,
not a replacement for theorems or real-hardware qualification.
