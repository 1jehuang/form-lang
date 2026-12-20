# Machine-code proofs

Run `scripts/kernel/build.sh form-kernel` to check the generated code and
boot proof for the **actual linked supervisor ELF**. The build runs Form on the
emitted bytes and the source inputs before replacing the published files.
Checking a library lemma alone does not check a new binary.

| Question | What Form proves | Where the guarantee ends |
| --- | --- | --- |
| Did the [linked x86-64](#native-linked-x86-64) translation preserve the program? | Each certified block implements the quoted source statement. Guarded source paths give matching fetches and live state. | Form trusts the input adapters and the ISA interpretation. These checks do not verify handwritten Linux code or turn `--unverified` output into a verified program. |
| Does the [supervisor run from the installed ELF](#applying-the-physical-run-to-the-loaded-elf)? | One installed image supplies the boot state and instruction history. Each granted step extends that same history. The finite-budget theorem allows a first refusal. | This is a single-core model under explicit hardware, memory and device contracts, not a proof that all requests succeed. |
| What about [SysV objects](#native-scalar-sysv-objects), [RV64 images](#native-scalar-rv64) and [mixed payloads](#native-mixed-rv64-payloads)? | The checks relate serialized Form ISA and ABI inputs to actual emitted bytes, including the checked register assignment or vector layout. | These artifacts are separate from the supervisor. A checked payload is not a verified vector ELF. |

These are **translation and execution** theorems. They do not prove the
compiler and checker correct on every input, every syscall safe, or
processes isolated. A rejected build need not indicate a compiler bug.
See the [trust boundary](#trust-boundary-and-regression-checks)
and [open whole-machine obligations](COMPLETION.md#m2-bootable-kernel).

## Native linked x86-64

Both modes of [the publisher](../scripts/kernel/build.sh) invoke the
[Form proof driver](../scripts/kernel/machine/check.sh) before replacing
outputs. This includes checking a newly linked builder and segment checker
*before* running them. To reproduce the short path from the checkout:

```sh
scripts/kernel/build.sh form-kernel
./form --check scripts/kernel/machine/MachineRows.form
./form --check scripts/kernel/machine/TickFile.form
./form --check scripts/kernel/machine/TickKernel.form
./form --check scripts/kernel/machine/RawProofs.form
./form --check scripts/kernel/machine/GateLaws.form
./form --check scripts/kernel/machine/KernelRun.form
./form --check scripts/kernel/machine/FrameCold.form
./form --check scripts/kernel/machine/ColdLink.form
./form --check scripts/kernel/machine/HeadComplete.form
./form --check scripts/kernel/machine/LimitFull.form
./form --check scripts/kernel/machine/DriveKernel.form
./form --check scripts/kernel/machine/AskRestore.form
./form --check scripts/kernel/machine/InPaths.form
./form --check scripts/kernel/machine/RelFile.form
./form --check scripts/kernel/machine/InPositive.form
./form --check scripts/kernel/machine/InConnect.form
./form --check scripts/kernel/machine/InFinal.form
./form --check scripts/kernel/machine/StackExecution.form
./form --check scripts/kernel/machine/PageProfile.form
./form --check scripts/kernel/machine/UserSystem.form
./form --check scripts/kernel/machine/UserStable.form
./form --check scripts/kernel/machine/VisitFinal.form
./form --check scripts/kernel/machine/ReturnFinal.form
./form --check scripts/kernel/machine/RoundTrip.form
./form --check scripts/kernel/machine/GatherFile.form
./form --check scripts/kernel/machine/GatherKernel.form
./form --check scripts/kernel/machine/ByteCertified.form
./form --check scripts/kernel/machine/ByteReal.form
./form --check scripts/kernel/machine/ByteService.form
./form --check scripts/kernel/machine/InstallRelease.form
./form --check scripts/kernel/machine/SpanGuards.form
./form --check scripts/kernel/machine/SpanService.form
./form --check scripts/kernel/machine/SpanLink.form
./form --check scripts/kernel/machine/SpanRelease.form
./form --check scripts/kernel/machine/LockProof.form
./form --check scripts/kernel/machine/LoadLink.form
./form --check scripts/kernel/machine/LoadRelease.form
./form --check scripts/kernel/machine/MirrorFull.form
./form --check scripts/kernel/machine/VoyageLaw.form
./form --check scripts/kernel/machine/JointLink.form
./form --check scripts/kernel/machine/HarborChart.form
./form --check scripts/kernel/machine/HarborLift.form
./form --check scripts/kernel/machine/HarborFile.form
./form --check scripts/kernel/machine/TrapMasks.form
./form --check scripts/kernel/machine/ServiceMasks.form
bash scripts/kernel/machine/check.sh ./form kernel .lake/serverless/form-kernel.elf
python3 -B scripts/kernel/test_linked_bytes.py -v
```

The library checks cover general rules. The driver then applies them
to one real image. The publisher also checks ordinary code in the launcher,
builder, packer, seal checker and probes; the longer build includes PortCode.
The driver reports both the number of instruction-table leaves and the
number of linked propositions. Neither measures single x86 instructions,
source lines or successful boot tests.

* [Source quotation](../scripts/kernel/machine/QuoteSource.awk) reads the
  ordered roots and imports, not generated assembly. It assigns frame slots,
  expands declarations and retains full-width numeric values. The kernel
  inventory must agree with the architecture pinned in Build.form.
* [ELF input](../scripts/kernel/machine/QuoteElf.awk) reads load ranges and
  checks their extents and permissions. A symbol view identifies procedures,
  global data and declared assembly windows. [Two passes](../scripts/kernel/machine/QuoteImage.awk)
  locate statements and labels, then quote exact linked byte slices and the
  source operands. A branch width can select a witness; the displacement
  must still agree with the source target. At a RIP-relative LEA the origin
  is the end of that instruction, not the end of its whole statement.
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

### From a fetched statement to individual instructions

Every linked file now also gets a [Stepped theorem](../scripts/kernel/machine/GatherFiles.awk).
[IXProgram](../scripts/kernel/machine/TickFile.form) takes the same ordered
fragments as Delivered. It supplies an actual table, not a condition on a
possibly empty table. For **each** leaf, including unreachable rows,
`IXRow` turns loaded bytes, live inputs and register compatibility into
a sequence of instructions agreeing with the source result on the live
outputs. [IXSource](../scripts/kernel/machine/TickSource.form) also
constructs the unbatched trace for any guarded path over those rows,
with the same physical endpoint. This second proof has no device rule
available to explain away an ordinary instruction.

[The induction](../scripts/kernel/machine/TickBlock.form) covers arbitrary
nesting of straight-line bodies and allows a transfer only at the end.
A [single instruction](../scripts/kernel/machine/TickLine.form) uses one of
101 indexed encoding cases, has a first byte and a finite tail, and takes
its own fall-through, not the end of the whole statement. At a join Form
[splits the actual fetched bytes](../scripts/kernel/machine/TickJoin.form),
uses the very same intermediate PC and machine state on both sides, and
[commutes the PC update](../scripts/kernel/machine/TickFall.form) only
through the non-transfer part. A CALL therefore pushes the correct return
PC. The execution equality is for **all** continuations, including faults.

For the running kernel, [ixKernel](../scripts/kernel/machine/TickKernel.form)
transforms the physical observation result at the same installed indices.
[IXWalk](../scripts/kernel/machine/TickWalk.form) retains both the original
visits and the expanded order. Each generated packet has its own live
fetch. Each non-generated port transition still has to supply its actual
hardware rule. This applies to the setup, continuation and their union,
including observations shorter than startup and the residual histories
of a disagreement.

The unrestricted result buffers a packet from entry RAM and uses the decoded
environment, including the specified RIP source for LEA. It does **not**
model refetch from changed memory inside a packet, asynchronous delivery
between its instructions, or assert that instructions after a fault retire.
Hardware intervals are still intervals, not instruction or cycle counts.
The checker processes the finite encoding families once per file batch,
not once per execution. The [independent replay](../scripts/kernel/machine/GatherSeal.awk)
checks all fragment parameters, proof inputs, result trees and accepted
terms against the original file boundaries.

### Refetch after every write in a guarded statement

The stronger [row judgment](../scripts/kernel/machine/FreshOutput.form)
is about **current** RAM, not just the bytes available at the start of a
statement. Start with a register tuple at its actual PC, a source state
with the required live inputs, the row's permission and a protected image.
For the [byte RAM machine](../scripts/kernel/machine/FreshBoard.form),
Form derives a history in which **each instruction** has its bytes in the
RAM at that instruction. The instruction's full state agrees at the next
boundary. Each memory change is a permitted write. A synchronous fault
includes the faulting fetch but has no later fetch in this history. The
final result still agrees with the source under the row's output view.

* [Instrument the memory](../scripts/kernel/machine/FreshRAM.form) in the
  proof, not in the binary. Carry the required width and address with each
  write. A [transport proof](../scripts/kernel/machine/LimitMasks.form)
  for the actual mask, including the store address operand, lets the
  **ordinary** grant discharge the instrumented frame judgment. There is
  no second permission oracle. The final permission is also observable on
  the exceptional exit.
* [Compose](../scripts/kernel/machine/FreshJoin.form) by recovering the
  permission for the prefix before using the resulting preserved code
  window for the suffix. The fault branch never needs that suffix. The
  [link](../scripts/kernel/machine/FreshLink.form) uses the very same
  decoded block for the live-input theorem and the fetched history.
* Each checked script carries both results for the same rows. The checker
  processes the finite instruction cases separately from the large script
  join. [The closed consumer](../scripts/kernel/machine/FreshFile.form)
  supplies the exact missing argument for any such script. Publication
  requires both typed terms, including on a one-fragment host file.

This is a generated-row result, not a proof that all requests succeed or
that a hardware front end implements any particular buffering policy. It
uses the row's RIP environment, machine arithmetic and bit tests; it does
not inject asynchronous interrupts or DMA between instructions. Raw port
contracts are not converted into ordinary generated instructions.

### Keeping the physical registers across mixed execution

[StreamUse](../scripts/kernel/machine/StreamUse.form) consumes the same
per-file instruction proof. For **any finite protected source path** on
byte RAM it produces a [single trace](../scripts/kernel/machine/StreamTrace.form)
with both the original packet visits and the expanded instruction visits.
Start in the same state, or in a state agreeing on live inputs and carrying
a real register tuple with the same RAM, BP, SP and PC whenever the source
does. The induction maintains that relation and the protected bytes on both
sides. It does **not** refill discarded physical registers from the source
at statement boundaries.

* Each generated packet uses the current PC and RAM. Its substeps use
  live refetch, including the short history on a fault. A selected raw
  port remains one device visit, not a fabricated list of CPU instructions.
* [Erasing](../scripts/kernel/machine/StreamProjection.form) the expanded
  visits recovers a physical path with the same endpoints and packet
  visits. [Appending](../scripts/kernel/machine/StreamAppend.form) requires
  the exact intermediate physical state and preserves both visit orders.
* A [port](../scripts/kernel/machine/StreamPorts.form) must still satisfy
  the device and frame contracts. If its output view hides registers,
  the selected unprojected operation on a tuple must produce a tuple or a
  stopped state. Projected equality alone would not establish this. For
  identity outputs, including the three [event boundaries](../scripts/kernel/machine/StreamEvents.form),
  Form discharges this extra check without a new device assumption.

The build checks the generic induction and the application to the indexed
script interface separately. The result is conditional on the source path,
permissions and machine model. It neither forces the next guard to succeed
nor models external writes between instruction fetches.

### Native operations before projection

A service can agree with its source after discarding registers without
saying what happened to the physical tuple. The [grant proof](../scripts/kernel/machine/UprightEquipment.form)
now supplies a physical visit at the actual registers for every granted
`nBus` request, given the installed, proved and loaded device deck and
the byte-world interpretation. The decode, input reads, permission,
frame, bytes, environment and output view belong to the same row.
[Selecting the operation](../scripts/kernel/machine/UprightPanel.form)
does not assume that decoding is globally unique.

The [board proof](../scripts/kernel/machine/UprightBoard.form) covers
83 installed entries and the three event boundaries:

* 50 outputs are identity views, so their existing postconditions suffice.
* For 29 entries in the mode, validation, output, register and random/time
  banks, Form proves the unprojected operation produces a tuple or a stop
  under the existing device interfaces.
* The seven string entries use the **actual grant**. The [input proof](../scripts/kernel/machine/UprightRecover.form)
  transports its guard to the physical registers by liveness. This is not
  another request for permission. In particular the proof needs no global
  finiteness axiom for repeat counts or global restriction on incoming flags.

The checker requires the six concrete bank specializations, board assembly
and grant theorem separately, and rejects missing receipts. The larger
register specialization checks all twelve decoded operations, including
their individual register and flag witnesses; this costs more than checking
the generic rule but avoids assuming the decoder matches the operations.
The result is conditional on a grant. It does not assert device availability,
interrupt timing, entropy quality or progress beyond a stop.

### The controller chooses the physical visit

[PatrolUse](../scripts/kernel/machine/PatrolUse.form) applies the signed-off
instruction rows to every finite granted `LPath` of the kernel controller
on byte RAM. The [drive](../scripts/kernel/machine/PatrolLane.form) is
`dDrive` with `nRaw`, `nBook` and `nBus` from one deck. The theorem
starts at an arbitrary agreeing live register state with the same BP, SP,
PC and protected image as above. It returns both histories, including a
physical execution with the exact packet visits and an instruction walk
with the same unprojected endpoints. It no longer asks every device to
preserve register shape independently of its grant.

* The [route](../scripts/kernel/machine/PatrolPick.form) supplies either
  a generated key or a request to the exact board. The bus case uses
  the grant proof for that request. The [generated-key case](../scripts/kernel/machine/PatrolOffer.form)
  uses the *offered* action and its permission; a key alone does not
  prove an offer was generated, or that there is no other decoder.
* The [installation proof](../scripts/kernel/machine/PatrolInstall.form)
  uses the original installed and loaded slots, the unprojected board
  evidence and an address condition: any native entry on a generated key
  must expose its full output. The three asynchronous entries satisfy
  this for **any** interrupted PC. No unique decoder or successful future
  grant is assumed.
* [Induction](../scripts/kernel/machine/PatrolMove.form) feeds the result
  of each visit to the next, including its writes. A source path supplies
  the accepted requests, not a candidate physical run. The theorem does
  not assert that the next request, if any, will be granted.

### Excluding native entries at generated instruction addresses

The address condition above is now a theorem for the installed image.
It is not inferred from decoder uniqueness. The publisher reads the same
83 physical entries that make up `nLinkedSlots`. For each one, Form checks
[an interval witness](../scripts/kernel/machine/WardBands.form) from the
actual little-endian words. Each address is before the first assembly CALL,
strictly between the two CALLs, or after the second CALL and strictly before
the generated body. Several native entries can still share a PC.

The [chain proof](../scripts/kernel/machine/WardChain.form) propagates a
strict bound through all the placed instruction windows. The
[fence](../scripts/kernel/machine/WardFence.form) combines both CALLs with
**both** queues and uses the ordered script and its actual stock to exclude
every generated key. It needs the segment arithmetic laws below, not a
premise about which addresses occur in the table. This concerns entry PCs,
not a claim that every instruction tape is disjoint from every other tape.

[Installation](../scripts/kernel/machine/WardInstall.form) uses the same
slot layout and loaded, prepared deck. [The byte-world application](../scripts/kernel/machine/WardControl.form)
uses the CPU's literal reader and increment for placement as well as for
execution. [WardRelease](../scripts/kernel/machine/WardRelease.form)
retains the exact row table, source projection and append operation. Form
checks the concrete fence and the installation and execution consumers in
separate cuts so the 83-entry page need not be unfolded in every proof.
Independent replay compares the three addresses with the executable's
physical row order and requires all four receipts. Tests duplicate a CALL,
move the start of the body and change the order and exclusion proofs.

### One hardware prefix and its continuations

[VoyageKernel](../scripts/kernel/machine/VoyageKernel.form) refines the
paid entry result. The machine starting at Multiboot, the physical state
after the CALL, the saved RAM and the four generated visits to the first
boot test come from **one** startup proof. The conclusion retains its
source history, stack charge, continuation and observation scope.

* The [launch](../scripts/kernel/machine/VoyageInitial.form) reads the
  saved memory from the post-CALL state. A [record](../scripts/kernel/machine/VoyageLog.form)
  gives the actual physical endpoint and both a packet history and a
  finer instruction history from that state. With a fetch relation that
  includes both setup and running fetches, the physical history starts
  at the original entry. The setup itself uses the earlier setup semantics.
* [Persistence](../scripts/kernel/machine/VoyageFixed.form) chooses the
  hardware endpoint and instruction history **before** quantifying over
  continuations. [Every granted suffix](../scripts/kernel/machine/VoyageAhead.form)
  starts there, not at a reconstruction from the visible registers. For
  each finite further budget the [same prefix](../scripts/kernel/machine/VoyageBudget.form)
  is extended under the existing question interface, with the source
  result and original stop condition. This allows refusal; it proves
  neither perpetual progress nor unique future device responses.
* [Selection](../scripts/kernel/machine/VoyageApply.form) applies the
  instruction certificate to the very stock chosen by the boot proof.
  [Promotion](../scripts/kernel/machine/VoyagePromote.form) fixes the
  relation to the granted controller and persistent history. The
  [byte-level consumer](../scripts/kernel/machine/VoyageServe.form)
  discharges that controller using the installed board and address proof
  on the same decoder, RAM, port and protected window as the paid kernel.

The publisher checks these implications in five cuts, not by unfolding
all of the startup and instruction proofs again at every use. Replay
checks the exact types and requires each fresh receipt. Negative controls
substitute the old memory, a projected state, the wrong table or the
wrong history even when its type is the same as the intended argument.

### Loading the source and physical execution from one image

A boot proof must not take the native board for the source path from
one machine and the register transitions from a different one.
[JointCell](../scripts/kernel/machine/JointCell.form) puts both proofs on
**one page**. Six applications use the same bank and arguments for both
judgements: mode, validation, strings, output, registers and random.
[JointAssemble](../scripts/kernel/machine/JointAssemble.form) uses these
pages, the other five banks and the same event page to construct both
views of `nBoard`. Each view is indexed by the current memory and PC, not
by the initial values. The register page uses the separately checked
`URInitRegisters` law to avoid reducing its proofs twice.

[JointIssue](../scripts/kernel/machine/JointIssue.form) takes the one
`MWLoaded` footprint for the finite setup tape, native sites and printed
batch. Given the table's stock and pin, the window and equality laws, and
the jointly prepared deck, it produces all five results together: window
validity, setup coverage, the generated image, native availability and the
loaded physical site. The last two use the same deck and native bytes.
There is no separate assumption of native boot coverage.
[JointLink](../scripts/kernel/machine/JointLink.form) applies the generic
proof at `nLinkedSlots` and `wdSite` through a continuation; use `JVStart`
and the identity to obtain the deployment itself. This does not supply a
firmware loader, prove device grants, or certify every write as safe.

The build checks each paired application alongside the old page claim in
one Form invocation. Independent replay checks both exact declarations
and receipts as well as the board and image consumers. Mutations switch
event pages, reuse reset memory or PC, change a bank argument, or
substitute a different byte window or table.

### Applying the physical run to the loaded ELF

`Harbored.form` applies [hbPlaced](../scripts/kernel/machine/HarborFile.form)
to this build's `paidImage`. Its type names the ELF load addresses, zero
range, actual CALL and return, target and end of text. It strengthens the
paid proof rather than postulating a physical run. The original and
relocated programs keep their two-way row and path correspondence. The
strengthening takes place **inside** the elimination of the original
[run](../scripts/kernel/machine/HarborUpgrade.form), so the row stock,
CALL displacement and setup byte witness cannot be chosen again.

* [hbChart](../scripts/kernel/machine/HarborChart.form) uses the same
  `LDData`, `HeadChain` and `Assembled` inputs as the loader. It derives
  finiteness of the header, constants and **concatenated** RX tape from
  the checked chains. [hbReady](../scripts/kernel/machine/HarborReady.form)
  obtains the joint installation from the execution's own `RXReport`.
  This supplies the physical site in the window that protects setup,
  native and generated code, the file header and read-only data.
* [hbLift](../scripts/kernel/machine/HarborLift.form) keeps the load and
  RX reports, the executions on both windows and the read-only invariants.
  Only the last (paid execution and output) result is strengthened.
  [hbExact](../scripts/kernel/machine/HarborExact.form) and
  [hbDirect](../scripts/kernel/machine/HarborDirect.form) check the input
  at `ODProfile` itself, with `kgDecode`, `kmDecode` and `NAvailable`.
  The strengthened result uses the same `rxInstall` RAM, register file,
  I/O, instruction pointer and initial CPU state.
* [hbFeed](../scripts/kernel/machine/HarborFeed.form) takes the physical
  and append proofs for the stock picked above. [hbSail](../scripts/kernel/machine/HarborSail.form)
  uses the corresponding register controller and preserves the output
  report. Take the persistent execution law above as the promotion:
  this relates the paid boot and each granted extension without assuming
  a second byte image or an independent execution history.

The build checks these applications in eleven cuts. The terms are split
at explicit types so the checker need not repeatedly expand the entire
loaded image and both decoder trees. Independent replay requires the
exact applications and every fresh receipt. Negative tests swap the RX
halves, use I/O in place of RAM, shift the PC, exchange setup bytes or
change the protected region, row stock or entry point. These proofs use
the existing machine, layout, device, price and output premises; they
do not prove that every instruction is granted or that devices, firmware
and page tables always satisfy those premises.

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
   CALL at `0x100206` against the independently quoted `fk_1_kernelStart`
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

[QuoteHead](../scripts/kernel/machine/QuoteHead.awk) binds 16 generated
rows, both assembly services, the relative addresses, and the two
NUL-terminated strings to the linked file. The proof follows current-RAM
fetches with the original protected window. [HSystem](../scripts/kernel/machine/HeadSystem.form)
requires the loaded spans, word, displacement, byte-read, register and
port laws, and memory permissions and readback for nine eight-byte stack
slots. The slot addresses used by the execution are proved, not supplied
as a step trace. Any output observer respecting the primitive writes and
unaffected by stack stores sees the stated byte order.

The [final application](../scripts/kernel/machine/HeadComplete.form) is
modular. The generated `verifiedStart` theorem in `Brought.form` consumes
six typed proofs: `broughtUp` at the same CALL and callee, `hRoute`,
`hCompiled`, `hLaunch`, `hProgram` and `hKernel`. The driver requires Form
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

### Finding the next generated statement

[DriveKernel](../scripts/kernel/machine/DriveKernel.form) removes one choice
from the prefix theorem. The caller no longer has to supply the next
generated statement, a proof that it fits the available registers or a
future read of its bytes. Given a finite table made from the checked rows,
[search](../scripts/kernel/machine/DriveSearch.form) compares the current
PC and checks all twelve possible input views against the previous output
(144 pairs). These include carry for the restore code and the entropy
loop's DI/SI/CX and DI/SI/CX/AX views, neither of which requires DX.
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

### Selecting an assembly or device step

[AutoKernel](../scripts/kernel/machine/AutoKernel.form) proves the same
result without a supplied answer on a generated miss. Each
[raw row](../scripts/kernel/machine/AutoRows.form) pairs an address, bytes
and live views with a decoder, operation and write test. The decoder and
write-policy indexes are projections of **one** table. Its entries must
prove decode and register agreement, write preservation, and that an
allowed operation returns a tuple or a stopped fault.

At the current memory and PC, [search](../scripts/kernel/machine/AutoSearch.form)
checks the address, available inputs and platform authorization. On a hit,
[the proof](../scripts/kernel/machine/AutoChoose.form) constructs the
fetch from the protected bytes and submits the row with its actual write
test. A refused write is **not** erased by filtering it out of the search.
On a miss it rules out every such request. This is a selection theorem,
not a uniqueness guarantee for competing events.

Publication checks both sides of the cut: `dRun : DScans` and
`nFull : DScans -> NTraversal`. Separate native checks bound the cost of
normalizing the table search and the boot composition. The original
`dKernel : DTraversal` application is still mandatory. Word equality,
local authorization, the device and machine laws and the initial loader
state are still premises. Selection does not entail a response from a
device, or that every instruction can run.

### Constructing the native table

[The manifest](../scripts/kernel/machine/NativeManifest.form) specifies
PC, tape and both register views for each occurrence. There are 50 control
slots (including all 33 vectors), one slot per service mask and three
empty-tape events at the current PC. Slots can overlap: for instance, a
shared suffix is not a second copy of those bytes in memory. With 26
handwritten services, the ELF supplies 83 slots before adding the events.
[The quotation](../scripts/kernel/machine/QuoteNative.awk) takes the spans
from the same file as the entry proof. A Form proof for an **arbitrary**
slot predicate binds all four fields in order. Dropping a site, changing
its bytes or weakening a register view invalidates the application.

Twelve checked constructors (for example,
[ShelfRandom](../scripts/kernel/machine/ShelfRandom.form)) supply the
hardware rows, including each operation's own write test and outcome
proof under its device assumptions. [Induction](../scripts/kernel/machine/NativeComplete.form)
proves search completeness for the assembled table. [The loader
proof](../scripts/kernel/machine/NativeLoaded.form) propagates the initial
span and byte facts to every row; the events need no stored bytes.
[The execution proof](../scripts/kernel/machine/NativeRun.form) uses this
table, not an externally supplied answer for each step. The
[panel introduction](../scripts/kernel/machine/NativePresent.form) takes
twelve panel proofs and prepares the deck in exactly that order.

The publisher requires the constructors at their exact types as well as
`installedBoard : NService` on the linked file. `installedHardware` pairs
that proof with the photograph of the same slots. Separate roots keep
the finite checks within the native checker's budget. The largest ones
recheck a whole bank of operations or the full slot layout, so take
seconds rather than the time for a single decoder.

### From the generated rows to the running kernel

The generated table is no longer an input to the final prefix theorem.
For each linked file the [driver](../scripts/kernel/machine/Gather.awk)
quotes a [script](../scripts/kernel/machine/GatherStock.form) of six-field
records: PC, bytes, input and output register views, statement plan and
write mask. A leaf comes only from the instruction proof at those indices.
Prices use that very leaf. The two assembly calls are included; descriptor
checks are not executable leaves. Priced rows precede other rows, preserving
order within each group. This order is for search, **not** execution order.

[Induction on the tree](../scripts/kernel/machine/GatherFile.form) gives
one searchable table before any memory, workload or visit budget is chosen.
Every row of it is justified by the script, every script leaf is represented,
and the table has the search and readiness proofs. The loader has one
pointwise obligation: install and protect the specified byte at each covered
address of the native and generated tapes. The proof derives both initial
image predicates from that obligation. It allows overlap and proves that
covered bytes at the same address agree. It does not prove that an actual
loader or a particular address interpretation satisfies this obligation.

[The kernel consumer](../scripts/kernel/machine/GatherKernel.form) combines
this table with the three checked arguments `dRun`, `nFull` and
`installedHardware`. The result covers every finite suffix budget after
the physical CALL. It preserves the actual endpoint of the boot execution,
the live register relation and the code window through the concatenated
physical trace. It still requires the initial handoff, the word and RAM
laws, local authorization and the other platform assumptions above. A
positive endpoint requires guard decisions. A stop before a refused step
is still permitted.

The full statement input is several MiB, beyond the size of a native Form
module. [File consumers](../scripts/kernel/machine/GatherFiles.awk) take
one typed input per checked subtree and return a theorem indexed by their
ordered concatenation. [Reconciliation](../scripts/kernel/machine/GatherSeal.awk)
compares the original subjects, leaf order, subtree arguments, per-file
boundaries and actual term-checker logs. Substitution between separate
roots relies on this driver, not on a single unbounded checker invocation.
On the 270-procedure kernel the 9,329 ordinary rows and two calls used 72
paired fragments. Checking a fragment takes seconds: Form rechecks its imports and
the concrete byte, mask and instruction witnesses before the balanced joins.
The negative tests exclude a repeated sibling proof, a missing leaf, an
absent file theorem and substituting one file's fragment for another's.

### From absolute source destinations to fetched instructions

The file proofs also use a second script. It keeps each row's PC, bytes,
input and output views and write mask. The difference is **where the
operation gets its destination**. The original operation adds a signed
displacement; the new one takes a literal address from the source
label, procedure or global binding. Unchanged operations cannot be
dropped. On the 270-procedure kernel Form checked 3,723 such replacements:
2,318 conditional branches, 243 jumps, 1,000 generated calls, two assembly
calls and 160 data addresses.

* [RelAdvance](../scripts/kernel/machine/RelAdvance.form) counts the actual
  bytes up to the point used as the origin. [RelTarget](../scripts/kernel/machine/RelTarget.form)
  adds the signed offset, including the carry into the sign extension.
  The resulting eight bytes must agree with the independent literal.
  For LEA the origin is seven bytes past the start, **before** any spill.
  For branches and calls it is after the whole quoted row. The current
  format supports origins below 16 MiB and walks of one to 80 bytes.
* [RelUse](../scripts/kernel/machine/RelUse.form) consumes the original
  checked instruction leaf. It proves the same post-state for every
  starting state, including the untaken branch, register arguments,
  saved return address and spill effects. [RelPath](../scripts/kernel/machine/RelPath.form)
  transports the entire guarded source history in both directions,
  preserving memory, states, register views and the exact fetch sequence.
  Assembly and device steps retain the same authorizations.
* [RelFile](../scripts/kernel/machine/RelFile.form) takes the same sheet
  projections as the file theorem. A loaded execution of the literal
  program now implies an execution by the existing physical decoder, not
  a decoder with absolute branch operands. This needs the usual installed
  image and device contracts. [RAWorld](../scripts/kernel/machine/RelLive.form)
  specifies consistent address interpretation, word addition, iteration of
  byte addresses and RIP at the end of a leading LEA. Form computes each
  actual target; the host still identifies the source bindings and ELF
  locations. This is a translation result, not a proof that every access
  or branch in the source is safe.

The checker processes the concrete paired trees and the general release
proof in separate requests. It requires `raRelease : RARelease` at exactly the
input type of each `Absolute` application. [RelSeal](../scripts/kernel/machine/RelSeal.awk)
replays the two tree indices against the original priced and unpriced
rows and term logs, one ELF at a time. Regressions move only a literal
(not the encoded displacement), omit a branch, omit the file theorem,
reverse a sheet, change a carry operand and change a recorded PC.

### One loaded image from reset through the running kernel

[WholeFinal](../scripts/kernel/machine/WholeFinal.form) connects the
installed reset and dispatch theorems. The CALL site, its five file bytes,
return address and target are literal definitions in one generated module.
Form checks `broughtUp` and `installedRun` at **those same indices**.
The latter consumes the former, the history extension law, the two scanner
proofs, the installed hardware theorem and the released instruction script. These are mandatory
typed cuts, not additional platform assumptions. The two cuts at the CALL
are checked in separate requests: the public checker cannot fit both
transitive proofs in one request. Substituting an identity that only
returns the valid boot proof fails the required consumer judgment.

The [initial contract](../scripts/kernel/machine/WholePlan.form) uses the
same ISA, startup layout, RAM and device premises as the cold boot proof.
It takes no run to the CALL. The minimum protected set is computed, and
the proof allows any decidable extension. It asks for the actual initial byte at every occurrence in the 511-byte reset
prefix (including the CALL), native instruction tapes and generated rows.
[WholeCover](../scripts/kernel/machine/WholeCover.form) decides membership
of their union from address equality and the proved finite layouts, and
projects this observation into both decoders. The protection hypotheses
on data writes refer to the chosen policy. This does not require
writable gaps in the ELF to be immutable.

For every initial register file meeting the contract, the proof starts
at `0x10000c`, executes the three fixed loops and takes the actual CALL.
[WholeProceed](../scripts/kernel/machine/WholeProceed.form) uses its
saved stack, narrowed boot argument, target and memory for the selected
kernel execution. The suffix guarantee still stops at the visit budget or
first refusal. It does not assert that all workloads can progress, or
that the hardware, mappings, loader and devices satisfy the premises.

### Installing the complete executable segment

[InstallRelease](../scripts/kernel/machine/InstallRelease.form) starts one
step earlier. Its byte machine need not have any executable bytes resident.
[The copy](../scripts/kernel/machine/InstallMap.form) writes the file-backed
RX segment forward, a byte at a time, starting at the Multiboot header.
[The result](../scripts/kernel/machine/InstallRAM.form) has the specified
byte at every position, agrees with the old RAM at every other address and
preserves registers and device state. No decoder is used to perform the copy.
The copy needs a correct address equality test and a non-repeating address
walk, not a postulated image. This lemma concerns executable bytes only;
the full load theorem below also covers non-code data and BSS.

* [Physical order](../scripts/kernel/machine/QuoteInstall.awk) includes the
  12-byte header, all assembly bytes and every generated byte up to the
  exclusive end of the RX load. Each leaf has literal bytes and a proved
  endpoint. Adjacent leaves compose in [Form](../scripts/kernel/machine/InstallChain.form).
  The current public image has 133,176 bytes: a 1,747-byte prefix and
  131,429 generated bytes. The cut positions are not fixed in the proof.
* [Prefix projections](../scripts/kernel/machine/QuoteHeader.awk) recover
  the setup tape and all 83 native windows from disjoint pieces of the same
  prefix. Overlapping decoder views do not cause duplicate writes. The two
  assembly CALLs also appear in the priced instruction table.
* [Ordering](../scripts/kernel/machine/InstallOrder.form) accounts for the
  difference between physical order and the table's two queues. Every
  original statement contributes its own PC and tape. The checked argument
  of [InstallPack](../scripts/kernel/machine/InstallPack.form) has the same
  indexed tree as the generated, literal-target and entry proofs. Its sweep
  implies the loaded-image hypothesis of the running byte-machine theorem.
* [InstallLink](../scripts/kernel/machine/InstallLink.form) returns both a
  placement report, including the final address, and the service result
  **on the state computed by that copy**. The byte machine, relative and
  absolute programs, boot tuple, hardware and generated table are shared.
  The remaining word, address, device, guard and protection conditions still
  apply. In particular a correct copy is not proof of indefinite progress.

The build checks the constituent proofs in separate native budgets. A
single expanded proof over every byte exceeds the checker limits. The
[interface check](../scripts/kernel/machine/InstallSeal.awk) re-reads the
ELF, compares each physical PC and tape with the original quoted statement,
tracks its queue and subtree, and requires the exact inputs, result types
and checker receipts. This host-side reconciliation is still trusted.
Tests reverse the two calls, lose a window, change the setup bytes, reuse a
row, remove the call queue and swap the endpoints. Further tests change the
actual byte writes, address updates, preservation laws and list proofs.

### Keeping boot writes out of executable memory

[SpanRelease](../scripts/kernel/machine/SpanRelease.form) strengthens the
installation theorem. It uses the same installer, entry tuple, generated
table and hardware. In [SpanProfile](../scripts/kernel/machine/SpanProfile.form)
the caller no longer supplies a non-repeating copy, permissions for
individual setup writes, or disjointness of the first generated frames.

1. [SpanWalk](../scripts/kernel/machine/SpanWalk.form) uses each checked
   origin and length to prove that the entire copy advances strictly.
   [SpanProtect](../scripts/kernel/machine/SpanProtect.form) then instantiates
   byte coverage with an order predicate. Every byte of **every** decoder
   window is below the one-past endpoint, including overlapping views.
2. The endpoint must be strictly below `0x122000`. For the current public
   ELF it is `0x120838`. The adapter supplies a positive difference, checked
   by [addition with carry](../scripts/kernel/machine/SpanLiteral.form).
   Stale endpoints and images reaching that conservative limit fail closed.
3. [SpanGuards](../scripts/kernel/machine/SpanGuards.form) covers the 16
   fixed stores, all 1,024 leaf, 1,534 large-page and 33 gate iterations
   (including field offsets), and all eight bytes at each of nine entry
   stack slots. The [budget](../scripts/kernel/machine/SpanBudget.form)
   bounds the number of strides, not the number of bytes. A guard is for
   the full write width, not just its first address.
4. [SpanStart](../scripts/kernel/machine/SpanStart.form) applies those
   proofs to the copied state. [SpanService](../scripts/kernel/machine/SpanService.form)
   uses the stack proof and derives the banner RIP from the general
   seven-byte LEA rule. The publisher requires the consumer at the actual
   file endpoints and checks each universal argument at its full type.

The [arithmetic domain](../scripts/kernel/machine/SpanZone.form) starts at
any unsigned 24-bit literal and allows up to 2,048 strides of 0 to 127
bytes. The machine must implement order, non-wrapping successor in this
domain, the specified additions, literal extension and subtraction, and
the loop counters and arrays. These are machine hypotheses, not a proof
of the hardware. This separation result does not grant arbitrary later
stores or assert that all workloads avoid a stopped or refused step.
The tests change the endpoint, stack identity, widths, stride, gate field,
budget, copy cursor and history of earlier writes.

### Loading the other segments and clearing BSS

[LoadRelease](../scripts/kernel/machine/LoadRelease.form) starts with arbitrary
old RAM, not an image supplied by a caller. [LoadMap](../scripts/kernel/machine/LoadMap.form)
copies the ELF header and program headers, read-only payload and initial
writable data, clears the writable segment's memory-only suffix and then
performs the existing executable copy. The proof applies to the result of
that specific algorithm. It does not claim that a particular firmware or
external bootloader implements it.

* [LoadInitial](../scripts/kernel/machine/LoadInitial.form) proves **simultaneous**
  byte agreement for all four loads and preservation at every address
  outside their union, including gaps. It derives separation in both
  directions from checked endpoints and ordered walks. RX is copied last
  but occupies the gap after the header, not the end of RAM.
* [LoadZeros](../scripts/kernel/machine/LoadZeros.form) clears exactly the
  half-open range from the data file end to the data memory end. Its
  pointwise proof does not unroll a large array or assume that it was
  already zero. The unsigned comparison must decide the same strict order
  used in the placement proof.
* [LoadStart](../scripts/kernel/machine/LoadStart.form) invokes the protected
  CPU proof on this map. The placement result, reset state, hardware,
  generated execution and continuation refer to the same bytes. Initial
  agreement is not an invariant requiring writable data to stay unchanged.

For the current public kernel this covers 134,452 file bytes (276 header,
133,176 executable, 912 read-only, 88 initial writable) and 610,224 zero
bytes. The [adapter](../scripts/kernel/machine/QuoteLoads.awk) derives the
ranges from the ELF, not these counts. Form checks the three additional
copies and a provider for the literal payloads. In a separate budget Form
checks the execution consumer universally over those three tapes at the
same addresses. [The seal](../scripts/kernel/machine/LoadSeal.awk) reads
back each tape in order, compares every byte with the file and checks the
addresses, types and proof receipts. This reconciliation and parsing the
program headers remain trusted. Checks reject changed data in each range,
an off-by-one BSS end, a broken chain of intermediate maps, a nonzero fill
and a release for another executable extent.

### Read-only bytes throughout execution

[LoadStart](../scripts/kernel/machine/LoadStart.form) specializes the **same**
loaded machine twice. One result retains the original instruction window.
The other protects its union with the complete header, executable and
read-only payload. Neither the initialized writable area nor BSS is added
to that union. Overlaps are harmless, and gaps between loads are not
mistaken for file-backed bytes.

* [LockProof](../scripts/kernel/machine/LockProof.form) derives a membership
  decision from the same three finite copy chains. It combines their bounds
  with the literal end of the read-only data, checked below `0x122000`. This
  is why the original boot and early stack write guards still hold. The
  execution consumer takes both results from the **same** file evidence;
  the caller supplies neither an enlarged permission map nor another CPU.
* [LockFix](../scripts/kernel/machine/LockFix.form) relates every protected
  occurrence to the octet in the file, not just to a previous RAM value.
  [LockTrack](../scripts/kernel/machine/LockTrack.form) carries this fact
  through `DReaches`. For any reachable endpoint reported under the stronger
  policy, the memory in its live state agrees at **every** such occurrence.
  The transfer uses visibility of the last step and does not require all
  registers in the logical and physical states to be identical.

These are two guarantees for guarded runs, not two independent images or
a claim that both policies admit the same writes. A write to a protected
byte may be the first refusal. This is not proof that hardware paging has
made the ranges read-only or that an external device cannot modify RAM.
The negative controls substitute the wrong region, drop protection,
reverse the live-state transfer and run with the wrong window.

### From the installed image to console output

Under the stronger write policy, [LBProfile](../scripts/kernel/machine/LitBoot.form)
retains the four loads, both earlier results and the live read-only
invariant. Its startup result uses the **same** image, registers,
argument, port and decoder.

* [lbLabels](../scripts/kernel/machine/LitIndex.form) splits the first 20
  and next 31 read-only bytes, including both NULs. Form checks that
  rebuilding with the quoted suffix gives the entire tape at the actual
  constants address. [lbProof](../scripts/kernel/machine/LitProof.form)
  obtains the strings from this protected range, sixteen row records
  from the ordered sheet, and both raw service entries from the layout
  of the same image. No second copy of the loaded code or data is assumed.
* [lbRip](../scripts/kernel/machine/LitFlags.form) recognizes the leading
  `48 8d 05` and advances seven bytes for the RIP-relative LEA, for
  arbitrary displacement and remaining bytes. The proof derives the
  ordinary and relative settings at all eighteen selected blocks. It uses
  the byte machine's writes and loads for readback and derives frame
  preservation for disjoint stack slots.
* [lbDispatch](../scripts/kernel/machine/LitDispatch.form) recovers the
  original CALL handoff from the reached state. The greeting, boot test
  and zero-argument refusal use that handoff. No proposed output trace
  or successful boot is assumed. Form checks `LBSpoken`, `LBAt` and
  `LBPlaced` at the actual ELF indices in separate applications to stay
  within its module and reduction budgets. The build checks their typed
  producers and rejects a missing proof or a changed file index.

[LBTerminal](../scripts/kernel/machine/LitSystem.form) is the intermediate
contract for byte reflection, the word pop-after-push identity,
two RAM-preserving output operations and the two raw output port laws. The observer and hardware
boundaries above still apply. Reaching the next check with a nonzero
argument does not establish a running scheduler.

### Deriving the startup stack frame

[ctBuild](../scripts/kernel/machine/CellProof.form) takes the same
literal, arithmetic, ordered-band and saved-room evidence as the
placement proof. It constructs the nine addresses from the actual head
and tail calculations and derives write permission for each word at the
current protected window. [ctChain](../scripts/kernel/machine/CellChain.form)
orders the **last byte** of each word before the first of the next.
The low bytes in the 0x16cf00 band are 18, 20, 28, 30, 38, e0, e8, f0
and f8 (hex). This includes the gap after 38. Transitivity and finite
slot elimination give either orientation for distinct slots; the range
proof excludes every overlapping byte. It does not assume a total order
or that unequal base addresses suffice for non-aliasing.

[saChange](../scripts/kernel/machine/SpanService.form) carries these
facts alongside the original kernel result. The console consumes them
at that same state, not at a separately postulated machine. The older
word-law path to the address equations remains checked via `hFromWords`.
The linked tests reject incorrect addresses, a repeated endpoint,
misdirected permission, and a bogus disjointness argument.

### Running the native output bank

[odPlan](../scripts/kernel/machine/OutletPrepare.form) installs the
six-entry output shelf in the same board as the other eleven panels.
It derives both availability of that board and visibility of the output
entries. It needs those other panels and the wake contract, not a second
catalog or a list of port decisions. `wiredPorts` in the generated
receipt uses the **same** walks 17 and 18 as the startup proof. Form
checks their full tapes and the strict order of their physical PCs.
[odBoth](../scripts/kernel/machine/OutletPair.form) uses that order,
the current PC and the two image settings to derive the port grants for
`putByte` and `kHalt` at their own instruction ends. It selects the
actual first and fourth leaves, with their exact decoder, effect and mask.

[odObserve](../scripts/kernel/machine/OutletObserve.form) connects both
grants to the reached state. [odEngine](../scripts/kernel/machine/OutletEngine.form)
supplies its engine at `lbExecute` and `odStatus`: the arbitrary-fuel
kernel and `HPublished` use one machine and one boot history.
[odStart](../scripts/kernel/machine/OutletStart.form) uses the CPU's
`bmOut` for both channels, with the actual port number and value. The
RAM projection is unchanged by construction. The build checks the
producer types and the [file application](../scripts/kernel/machine/OutletUpgrade.form)
(`poweredImage`) at the ELF load and CALL indices in separate Form units.
It rejects swapped walks, changed indices, missing results and invalid
channel, decoder or bank witnesses.

This discharges the two independent output port and RAM-frame hypotheses
for this board. Word representation (including the low octet of a byte
literal), pop-after-push, orbit and the earlier machine laws still apply.
The OUT operation updates the modeled device plane. Whether a physical
device displays the bytes or powers off remains outside the theorem.

### Resuming the running kernel

[AskSweep](../scripts/kernel/machine/AskSweep.form) proves by induction that the last state is still regular: a concrete register tuple
or a stopped CPU, with a supported live-register view. This includes the
zero-budget case and both forms of refusal. The result retains the scanner
for **any** regular frontier in the same machine, not just for the entry
at `xId`. It also retains the actual checked row and device certificates.

[ExtendBoost](../scripts/kernel/machine/ExtendBoost.form) takes just this
kernel result. It recovers the physical startup prefix and the precise
entry state from the result, then proves two statements about that same
engine:

* Every admitted finite history from that entry has a corresponding source
  history and physical execution, including the boot prefix, live register
  relation and protection of the installed image. There is no premise
  about the length, regularity of the endpoint, or how the path was chosen.
* With a decision for each local guard, an additional finite budget at a
  regular frontier produces a suffix starting at the exact environment, view and
  processor state left by the prefix. [ExtendAppend](../scripts/kernel/machine/ExtendAppend.form)
  proves that appending those visits in order gives another admitted path.
  The same history theorem therefore applies to the concatenation. An
  empty continuation is allowed at a refusal; there is no fairness claim.

The normal build checks the closed `eBoost : EBoost` provider and the
startup consumer at matching types. This proof split avoids expanding
both the entire boot program and the path induction in one Form 0.4.0
request. The checks over the actual finite record families and rooted
imports still take seconds, without increasing the checker limits.

### The byte-addressed machine

[ByteReal](../scripts/kernel/machine/ByteReal.form) specializes the same
loaded-image result, rather than postulating a second execution. It keeps
both directions of the instruction-table correspondence, the CALL indices
and the finite history guarantee. The build checks the provider
`bmTranslate : BMTranslate` and the [consumer](../scripts/kernel/machine/ByteService.form)
`bmRuntime : BMTranslate -> BMClosed bmExecute`. The latter fixes precisely
the continuation used by [WholeStatement](../scripts/kernel/machine/WholeStatement.form),
including the budget and the state reached by boot. The two checks share
the same definitions but separate the cost of checking the memory laws
from that of expanding the physical kernel contract.

* [RAM](../scripts/kernel/machine/ByteOperations.form) is a map of addresses
  to octets. A store updates one, two, four or eight cells in low-byte-first
  order. The frame law follows from the actual address comparisons, even
  if the successor function wraps. Reads assemble those cells into
  zero-extended words. [Readback](../scripts/kernel/machine/ByteCertified.form)
  proves the four width-specific results after a store, even at a different
  instruction pointer. This additional result requires a successor that
  never returns to its starting address within eight steps and a
  round-tripping word codec. Framing and boot do not require the
  distinctness premise.
* [Extra registers](../scripts/kernel/machine/ByteState.form) have a
  separate tag and byte index. The proof derives the boot argument write
  and its preservation by stores, flag writes and privileged operations.
  Devices can inspect the full state but the modeled setup responses can
  replace only the device state, not RAM or the register file.
* [Decoder access](../scripts/kernel/machine/BytePort.form) requires a
  specific setup site or a row of the installed native table at the current
  state. [ByteBanned](../scripts/kernel/machine/ByteBanned.form) excludes
  a decoder at an address outside both. A matching site is not evidence
  that the data guard will succeed.

[The remaining contract](../scripts/kernel/machine/BytePlan.form) includes
word operations and equality, the codec, layout and protection conditions,
initial bytes and the native device configuration. The executable-byte
premise is discharged by the forward copy described above.
This is a proof for those machine parameters. It does not validate a
physical processor, derive page mappings from an arbitrary loader, or
exclude the first refusal. Regression tests corrupt byte offsets, widths,
register tags, device effects, fetch memory, decoder selection and the
continuation budget and require rejection at the corresponding judgments.

### Safety without deciding every device guard

The startup consumer no longer takes `LDevices`. To prove safety for every
admitted path, it is **not necessary to decide every raw guard**. Each
executed step still needs its own permission. Selection and authorization
of a device are distinct from knowing whether its data guard holds.

[AskSweep](../scripts/kernel/machine/AskSweep.form) fixes the answer type
throughout a finite scan. [AskOffers](../scripts/kernel/machine/AskOffers.form)
decides generated masks from the protected window. For a raw row it gives
the handler two continuations, one for permission and one for refusal,
both at the incoming state. [AskRecover](../scripts/kernel/machine/AskRecover.form)
applies these progress laws to the actual entry and **the same** source
and CPU histories. For every finite budget:

* A handler for these alternatives suffices to consume the result of the
  scan. The same interface works when continuing from a regular frontier
  and preserves the order of visits.
* A stable conclusion `Z` (one derivable from its double negation) needs
  no such handler. In particular, assuming that no such outcome exists
  leads to a contradiction. This does **not** compute a particular trace.
* With the original local decision procedure,
  [AskRestore](../scripts/kernel/machine/AskRestore.form) recovers the
  earlier positive execution and extension result. The publisher checks
  this implication too. Neither case supplies input, grants a permission
  or rules out a stopped CPU.

### A constructed generated execution

The universal path theorem includes the empty path. To rule out an empty
handoff as the only witness, [InPaths](../scripts/kernel/machine/InPaths.form)
also **constructs** the first four generated visits in the same dispatcher.
Starting with the actual argument and stack left by the reset CALL, they
enter the frame of `kernelStart`, form the welcome address, call `kPuts`
with its real return PC and enter its frame. The path includes the six
stack stores. Form proves the pointer can be read back from its home,
and the resulting state is ready for the scan. No future trace, budget
for these four visits or decision about raw devices is supplied.

* [Gather](../scripts/kernel/machine/Gather.awk) matches all 16 generated
  startup tuples, not just their PCs, in the ordinary instruction inventory.
  Form proves each selection in its own fragment. The generated `entryOpened`
  theorem lifts all 16 to the **same ordered file tree** used by the release.
  [GatherSeal](../scripts/kernel/machine/GatherSeal.awk) independently
  reconciles the fragment indices, parameters, projections and checker log.
  The four fall-through distances come from the same ELF walks as the
  longer boot test, including the one from the CALL to its return site.
* [InConnect](../scripts/kernel/machine/InConnect.form) transports the
  installed byte-machine theorem to the stronger postcondition. The build
  requires the exact provider types of `iPositive` and `iFinal`, not just
  their names. Separating these cuts avoids expanding the entire boot and
  dispatch library once for every projected row. The file and path checks
  still take several seconds: they check the ordered subtrees, extensions
  and decoder rules, not a sample of instruction addresses.
* [InKernel](../scripts/kernel/machine/InKernel.form) and
  [InLater](../scripts/kernel/machine/InLater.form) give both source and
  fetched histories. Any further finite scan starts at that precise state,
  appends to the four visits and retains the physical prefix from reset.
  The later scan uses the device question interface described above.

In addition to the byte-machine contract this construction needs the
signed address rules, RIP at the end of the banner LEA, distinct byte
positions within an eight-byte word and startup stack words outside the
protected code window. The protected release above derives the RIP and
stack premises from uniform laws. It stops **before** reading a character. The longer
banner and zero-argument halt proof above uses its own memory and I/O
conditions. Neither result asserts that every later access succeeds.

### Paying for nested calls

The publisher requires a second proof for each supervisor prologue and
CALL, including the two handwritten calls into generated code. The
[quotation](../scripts/kernel/machine/QuoteStack.awk) proposes stack costs
for all symbols. [A separate pass](../scripts/kernel/machine/StackPair.awk)
pairs the proofs with the original rows, checking ownership, order,
coverage and service minima. Each bundle uses the same price table. Form
checks the actual prologue, the caller's interval, the next PC, the signed
relative displacement to the named entry, the argument view and the cost
inequality. The linker and the correspondence between symbol names and
file ranges are still trusted inputs.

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

These statements require the indicated runtime rank tests, a writable
stack bank, correct word and address operations, load/store laws and live
state and fetch premises. The prices for assembly services are reservations,
not proofs of their internal consumption. The bound does not cover a
preexisting trap frame. It does not show that every possible execution
passes the tests or avoids all writes to active records. The rejection
suite grows a frame in both the source and ELF, drops and underprices
receipts, and changes physical register, permission and saved-word laws.

### Accounting for stack pointers in a running kernel

The local prices also give a statement about **the actual execution
history**, not just an independently supplied call tree. The normal build
requires `meteredImage` at the same ELF indices as `poweredImage`.
[smLift](../scripts/kernel/machine/MeterLift.form) starts at the state
reached by the setup CALL. It retains the four startup visits and the
arbitrary continuation of `IThrough`. [smStart](../scripts/kernel/machine/MeterStart.form)
applies to every finite path of that driver from this state.

Each [charge](../scripts/kernel/machine/MeterCharge.form) is for the
selected state, PC, bytes, fall-through, environment and operation. A
step can preserve SP, stop observing registers, enter a priced frame,
call a priced child with the current rank guard, return, or execute a
priced service with a local link-pop law. [smMotion](../scripts/kernel/machine/MeterMotion.form)
uses the actual x86 prologue, CALL and RET effects. It does not take an
SP bound after the instruction as a premise.

[smInspect](../scripts/kernel/machine/MeterFold.form) either accounts
for every visit or splits the original trace at the first visit with no
such charge. It preserves the paid prefix, the particular allowed but
unpaid step, and the exact suffix. At every paid boundary a live SP is
[an iteration](../scripts/kernel/machine/MeterAddress.form) of the word
decrement from `0x16d000`, at most 393 times. A stopped outcome cannot
masquerade as a live SP. This requires a grid following the machine's
word decrement, with ordinary eight-byte arithmetic for the numeric
interpretation. Local charge decisions give a direct alternative;
without them the alternative holds under double negation in Form.

A missing charge is a gap in the account, **not** proof of overflow.
The theorem does not show that all paths have charges, that witnesses
to ancestry are unique or that a service's internal transient SP is
bounded by observing its endpoints. The build tests wrong frame and
link calculations, rank changes, and dropped or duplicated visits.

### Charging the first four generated visits

There is a positive result about a particular nonempty prefix. At the
cold CALL the build checks `chargedEntry` against the actual site, bytes,
return PC and destination. The [book](../scripts/kernel/machine/FootBook.form)
uses the handoff, two entry receipts and the call between them from this
ELF's stack table. The node addresses and both allocation sizes must
agree with the fetched code. Neither receipt numbers nor procedure
ordinals are fixed by this proof.

[fpRepeat](../scripts/kernel/machine/FootCheck.form) reuses the loader,
row, device, memory and arithmetic witnesses retained by `IReplay`. It
starts with the register file and saved memory of the actual handoff.
Given the stack grid, agreement of subtraction with movement on that
grid and subtraction of zero as identity, Form proves a **paid walk**
without an assumption that those four charges succeed. In words below
the top, SP starts at 1 and takes the following values:

| Generated visit | SP depth | Reason |
| --- | ---: | --- |
| supervisor entry | 24 | save BP and allocate 22 words |
| banner LEA | 24 | address calculation, no stack change |
| call to `kPuts` | 25 | push the return PC |
| `kPuts` entry | 28 | save BP and allocate two words |

[fpAfter](../scripts/kernel/machine/FootAfter.form) rejoins the observer
at the scan instruction. For every suffix from there, a paid result or
first unpaid visit extends to the original trace in order. This does
not prove every suffix paid. The normal build requires `paidImage` at
the loaded image indices and the typed entry, walk, lift and linking
proofs in addition to `meteredImage`. Negative controls change the
receipts, stack or fall-through, and the order of visits.

### From an observed machine run back to a source history

[observedImage](../scripts/kernel/machine/MirrorFile.form) strengthens
`paidImage` at the same segment and CALL indices. This time the input is
**any finite `KPhysical` execution from the initial machine**, including
one that ends before the CALL. It does not supply a guarded source trace,
an agreed endpoint, or even a division between setup and generated code.
The [two RAM fetch rules](../scripts/kernel/machine/MirrorRead.form)
can be used together, or embedded in a common fetch relation.

[MRProof](../scripts/kernel/machine/MirrorFinish.form) gives four possible
explanations. The [source certificate](../scripts/kernel/machine/MirrorSource.form)
in each case contains an actual admitted path and its source execution,
live-register agreement and preservation of the protected bytes.

* **Match.** The certificate is about the observed endpoint itself. The
  setup prefix followed by the source visits is the observed trace.
* **Short observation.** A nonempty suffix of machine steps from the
  observed endpoint completes the certified setup and four startup visits.
* **Policy boundary.** The source driver has no offer, or a specific
  offered step fails its permission with a reason. The nonempty remaining
  machine history starts exactly there. It is not certified by this case.
* **Disagreement.** There is a [common machine prefix](../scripts/kernel/machine/MirrorFork.form),
  then two real steps from the same state which disagree on PC, bytes,
  fall-through or successor. The two tails reconstruct the entire
  candidate and observed histories. Neither is replaced by a length.

[The comparison](../scripts/kernel/machine/MirrorWalk.form) uses induction
on physical steps. [The scan](../scripts/kernel/machine/MirrorScan.form)
uses the actual number of visits, budgeting only the remainder after
startup. Local guard and step-comparison decisions suffice to produce a
witness. With neither, [the report](../scripts/kernel/machine/MirrorStatement.form)
still gives every stable consequence and rules out the simultaneous
absence of all four explanations. Local uniqueness excludes disagreement;
it is **not** assumed for the general theorem. The modeled fetch and ISA
relations may allow more than one block boundary or device response.
This is not a proof that every observation matches, that x86 hardware
implements the model, or that a refused operation traps in hardware.

The normal build requires the concrete image application and typed proofs
of `mrReady`, `mrLift` and `mrJoin`. These separate checks keep the scanner,
physical induction and installed output bridge within the Form checker
limits without sampling instructions or imposing a visit limit.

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
to the 9 `pgLimit` and 43 `pgWalk` rows. The same build quotes each issued
statement, ABI projection, write mask, address and instruction bytes. It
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

[Visited](../scripts/kernel/machine/QuoteVisit.awk) walks all 669 bytes from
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

[Returned](../scripts/kernel/machine/QuoteReturn.awk) reads the 229 bytes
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

* [QuoteTid](../scripts/kernel/machine/QuoteTid.awk) takes 55 distinct
  row judgments from the same ELF and source quotation as the general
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

### Trust boundary and regression checks

Trust includes the Form executable and term checker, file and symbol input,
the quotation scripts (including completeness, source interpretation, frame
and PC assignment, and assembling the certified sheets), and correspondence of the specified instruction effects
to a real CPU with suitable mappings, no unintended interference and stable
code. The pin makes changes to the proof library and adapters reviewable;
it does not prove those programs correct. The rejection suite changes
source, code, descriptors, a vector and permissions. It also removes, alters
and then re-pins a false proof in an isolated publisher fixture. Further
controls drop a live argument or result, read a byte twice, and use the
old PC instead of the fall-through address on the machine path. They also
reverse a PUSH, shift the vector and SYSCALL destinations, lose the return
flag, change privileged operands and store addresses, and attempt to
claim an empty write set or a mismatched decision for actual writing code. The startup tests reverse
loop exits, change the saved return PC and move the claimed callee by one
byte while leaving the actual CALL unchanged.

Checking ordinary regions in a Linux utility does not verify its handwritten
assembly or recover source obligations bypassed with `--unverified`. Neither
the standalone guest builder nor an arbitrary external assembler invocation
runs this host gate. The whole-machine results below that have not been
ported remain open in Form.

## Native scalar SysV objects

Both kernel publishing paths compile Reset, Dispatch, Invoke and Ready
and require [a whole-object witness](../scripts/kernel/machine/ObjectProduct.form)
for each. These are the resident leaves, not inputs to the Linux-ABI
supervisor. To check another small leaf:

```sh
d=$(mktemp -d)
./form --kind form examples/double.form "$d/double.rows"
./form --object double --return 2 examples/double.form "$d/double.o"
bash scripts/kernel/machine/check.sh ./form object "$d/double.rows" "$d/double.o" double 0 2
python3 -B scripts/kernel/test_object_bytes.py -v
```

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
./form --kind form FormLang/KernelReset.form "$d/reset.rows"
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
  FormLang.Machine.ObjectGenerated FormLang.Machine.ObjectProgress FormLang.Machine.RVProgress
lake env lean scripts/kernel/MachineAudit.lean

d=$(mktemp -d)
./form --kind form examples/double.form "$d/double.rows"
./form examples/double.form "$d/double.elf"
./form --object double --return 2 examples/double.form "$d/double.o"
lake env lean --run scripts/MachineCode.lean \
  rv64 "$d/double.rows" "$d/double.elf" \
  sysv "$d/double.rows" "$d/double.o" double 0 2
```

The last three operands are the exported symbol, base address and result
register (also `void` or a pair such as `4,5`). The checker requires a separate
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
* [Target.sysv](../FormLang/Machine/Target.lean) covers register and spilling
  x86-64 leaves, instruction counts, calls, returns and memory, including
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
`Kernel.admit inputs file = .ok image`. This is the 41-module application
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
