# Volatile mailbox pilot: evidence and limits

This fixture is separate from `paired.elf`. It tests whether one protected
controller can accept fresh work and reuse a private user arena without a
new loader invocation. It is **not** a release image. Neither the development
[proof gate](SERVICE-PROOFS.md) nor the original paired image pin certifies
this fixture. No shipped command uses the pilot.

## Reproduce

Use the pinned Lean toolchain, Linux x86-64, GNU binutils, a compatible C11
compiler and Python 3. The boot test additionally needs the repository's
QEMU microvm/TCG profile. Both commands build in temporary directories.

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/check-mailbox-native.sh
scripts/check-mailbox-boot.sh
```

The native test executes freshly generated guest and reset objects **on the
host**. It rejects unresolved symbols in the freestanding combined object.
The hosted replay driver compares 1,452 events across three histories against
Lean `KServiceMailbox.act`, checking words, tags, ready payloads, retained
slots, zero padding and the private arena. It compares every byte of the
606-byte retained prefix (64 control bytes and two 271-byte slots) with
`KServiceDeviceImage.encode`. Two alignment bytes and the 256-word execution
arena are excluded from the encoding. Corrupted credit and slack controls
must fail. Canonical encoding is not an integrity check against rollback.
Separate stub controls inject malformed guest returns and incomplete reset.
These are observations, not a proof of the C compiler or reset implementation.

The host also runs the same `serial_window.inc` transfer loop with scripted
port reads and writes. For a six-frame maximum-length transcript it injects
each of four line-error bits alongside ready at each of 1,649 transfers
(6,596 cutoffs). It checks the exact prefix and rechecks credits, epoch,
fuel and the empty or ready slot on the first blocked poll, before cleanup
(even on timeout). Packet and device storage must be zero after return.
Six wrong tickets, eight never-ready positions and readiness on
the millionth read exercise release and polling boundaries. Two more
sweeps combine a line error with a wrong final echo (1,649 positions)
or an oversized final header (1,377 positions). A simultaneous error
leaves the decisive byte unread. Four controls put the malformed byte
first and check that no later status read occurs. The boot port
wrappers use compiler memory barriers. Neither the host test nor the barriers
establish physical device ordering or recovery from interrupted stores.

The boot test builds one temporary ELF. Before the regression boots, it
checks the QEMU command and probes a **separate paused instance** for the
expected TCG profile, one CPU, 32 MiB, no block or network device, and the
expected device inventory. Each actual launch checks its full argument list
again. This trusts the emulator and local paths. The probe is not a same-VM
attestation or evidence about physical devices.

The pilot reuses `formboot/boot.S`, its page
maps, dispatcher, generated `form_invoke` and `form_reset`. The test-only
fixture intercepts the service hooks. The supervisor stages code and a fresh
saved frame, then `iretq` runs the generated interpreter at ring 3. One private
data page and stack are shared **over time**, not concurrently. On expected
retirement the supervisor resets and checks all 1,024 words and clears the
saved frame. Unexpected exits stop the test rather than admit another job.

Each boot first requires two probes to dirty the data and stack pages: a
user invalid-opcode fault and a spinner retired with zero timer credit. They
are selected by the fixture, not user bytes. Nine embedded requests then
exercise two logical channels and four interpreter calls. A malformed bytecode
result is different from a CPU exception. The probes do not provide a general
fault-recovery API.

## Post-boot protocol

After `MAIL` and LF, COM1 serves **one trusted peer** on a fresh account with
six slots, epoch zero and 512 fuel. No channel identifier comes from a packet.
The peer writes a little-endian u16 length and that many `KService.Wire` bytes
(maximum 268). It reads status, value and remaining credit as three bytes,
then echoes the credit byte before sending more. This one-byte ticket is
safe only for this six-slot, non-replenishing test window. It is not a secret.

The normal boot checks increment, replay, an inner truncation, invalid opcode,
decrement and cancellation. The three new interpreter calls bring the total
to seven, excluding probes. The host checks every reply and the exact final
transcript, EOF and exit status. Six boots require failure on a stale second
acknowledgement, oversized outer length, partial frame, missing first echo,
missing final echo or wrong final echo after six maximum-length frames.
The host does not patch the ELF between requests. The guest stops at window
exhaustion. It does not renew credit or run indefinitely.

A second successful boot sends six 268-byte packets. Two 256-increment
programs consume all 512 fuel. The third request is rejected, cancellation
advances the epoch, the next request uses an old epoch, and a final
cancellation consumes the last slot. The receipt reports six guest calls
including the four embedded calls. These cancellations are requests in
their own right, not interruption of a running guest.

The ten-call case uses the same two full programs, then four empty ones.
Empty programs cost a slot but no byte fuel. The receipt begins with
`000000000000000a`. Together with the queued seventh frame below, these
make four completed windows. The boot driver compares all ten pairs of
input and output captures with Lean and checks 385 single-byte output
changes, truncation, extra bytes and unread suffixes. Seven additional
boots exercise guard, wipe and diagnostic fixtures, for 17 boots in all.

## Volatile cutoff

`KServiceWindow.Window.exhausted` proves that after the final matching
acknowledgement consumes the window, any finite sequence of mailbox events
on either channel leaves the retained words unchanged and produces no
commits or serial replies. Offers may still fill pending slots in the model.
The debit occurs at commit, not acknowledgement. A separate boot queues a
seventh frame with the last acknowledgement and checks the original call
count, receipt and EOF. This observes the host pipe, not UART delivery.

`ServicePilotStoppedSession.refused_iff` relates failure of the buffered
six-frame parser to a realizable stopped history. It assumes the greeting
and all bytes up to the cutoff transfer, including any outstanding reply.
A short request or missing echo needs one failed receive. An oversized
header or wrong echo consumes no more bytes after the decisive byte.
`ServicePilotMailStop.realizes` distinguishes a frame that never reached
the mailbox from a paid request whose reply remains ready before cleanup.
For example, the missing first echo and stale second echo both end after
five guest calls, but leave five and four slots respectively.

By contrast, `ServicePilotInterrupted.classify` assumes a parsable six-packet
plan and allows **any** status stream, without fairness. The exchange
completes or stops at the first line error or timeout (status 17), even
mid-greeting or mid-reply. Only transferred RX bytes determine the mailbox
cut. The model tracks the unread suffix, guest calls and step counts, and
retains a paid reply until its matching echo.

For six maximum-length packets, `ServicePilotCutRegression.offsets` counts
`i` successful byte transfers in either direction before interruption.
Let `b = max(i - 5, 0)` exclude the greeting. With integer division,
`n = (b + 4) / 274` requests are paid but only `b / 274` released: commit
precedes three reply bytes and one echo. Both slot credits are `6 - n`,
fuel is `max(512 - 256*n, 0)` and the guest counter is `4 + min(2, n)`.

`ServicePilotCutRegression.all_cuts` gives paired witnesses exactly for
`0 ≤ i < 1649`, with identical mailbox state and guest costs. After `i`
immediate transfers, `0x23` overrides readiness (one more status read),
then the full failure diagnostic takes 15 reads. Permanent silence instead
costs 1,000,000 reads for the failed transfer and another 1,000,000 for
the diagnostic, emitting nothing. These are model witnesses, not a proof
of compiled code or physical UART behavior.

For **any** six bounded packets, `ServicePilotAckBoundary.realize` compares
a full exchange with one missing only the last echo. The admitted calls,
raw guest returns and guest step counts agree under the same placement
schedule. The latter has a ready reply at zero credit instead of an empty
slot, and terminates with status 17 rather than 16. These witnesses use
different line-status streams. `ServicePilotStoppedCapture.iff_halt` checks
the exact failure transcript and unread suffix for a completed diagnostic.
The failure message contains no counter, so the count here is a model
prediction, not a value read back from the guest.

The cutoff is not durable. `fresh_ticket` proves that any fresh six-credit
window accepts 5 as its first echo, independent of packet and account
contents. The peer must discard buffered traffic across resets. The pilot
cannot distinguish a replayed first echo from a current one after restart.

## Status-read budget

`ServicePilotSerial` models the C control flow from the first greeting
byte. Line status, lengths, commit outcomes and acknowledgement matches
are unconstrained. An error overrides readiness. A silent port consumes
exactly the per-byte allowance. For six slots the window uses at most
1,649,000,000 status reads, including transfers cut short by errors,
oversized headers or missing acknowledgements. Adding the terminal
console gives at most 1,681,000,000 reads after a successful window or
1,664,000,000 after a failed one. These are upper bounds, not measured
latencies. They assume each I/O and service invocation returns. The
model does not verify the C translation or count unrelated boot I/O.
`ServicePilotStoppedSession.Halt.bounded` includes any unanswered receive
and the failure diagnostic in the same read budget. It allows a diagnostic
timeout. It does not infer a paid reply from a partial transmission.

## Terminal erasure

The pilot now clears both arenas and job records, the supervisor stack and
all BSS (including both devices and the packet buffer) on the `failed` and
`pilot_exit` paths. It uses no incoming stack. The two ranges are
[0x107000, 0x10d000) and [0x111000, 0x11c600), totaling 71,168 bytes.
The paging structures between them are untouched. On failure the wipe and
readback precede the failure receipt. A fresh diagnostic stack is used and
wiped again at exit. Normal completion wipes after the receipt, before exit.
A receipt by itself does not establish successful erasure.

Two more TCG boots use separate temporary copies of the pilot, each with
one store count set to zero. Both must stop before the failure receipt
with debug-exit status 37, distinct from ordinary failure (35) and success
(33). These are negative fixtures, not admitted images.

`ServicePilotWipe` checks both entry jumps and the linked wipe template.
The model decodes the range operands, proves the byte effect and rejects
any nonzero byte in either scan. It assumes successful uninterrupted
forward string operations on ordinary identity-mapped RAM. Faults during
erasure, resets, other CPU and device residues and physical persistence remain
outside this guarantee. The wipe is terminal, not a per-request stack scrub.

At `wipe_exit`, including the readback-error path, a 49-byte sequence
sets RSP to 0x11b020, copies the incoming RBX status into RAX and zeroes
the other 14 general registers. `ServicePilotWipe.encoded` checks the
backend encoding and `registers` proves these values just before OUT.
`ServicePilotConsole` projects the checked diagnostic templates onto a
sequence of transmitter-ready bits. For arbitrary bits, the success path
uses at most 32 million line-status reads and the failure path at most
15 million. Each byte gets one million attempts. With intact returns,
forward string reads and completing I/O, the projected status in RAX is
16, 17 or 18. Only the success path with completed writes and a passing
final scan gives 16. This does not prove receipt by a peer or put a time
limit on a single IN or OUT. Two additional boots mask off the ready bit
on the success and failure paths. Both stop without a terminal receipt
with QEMU status 35. The model does not prove continuous x86 execution.

Register cleanup does not erase vector registers,
control state or caches, or cover an interruption before the sequence ends.

## Which evidence applies to the actual pilot?

Before QEMU starts, `check-pilot-layout.py` compares ELF64 and ELF32 load
contents and zero-fill, segment placement, entry, symbol addresses, and
storage extents. The controller has its own supervisor segment so that
the paired proof addresses do not drift as C code grows. The slot-A data,
stack and job begin at 0x107000, 0x108000 and 0x109000 respectively.

The Lean evaluator then reads that pilot ELF, checking the 37-byte resume
setup, 39-byte register restore, 66 task installation bytes, 77 device
initialization bytes, both CR3 words, all 4,096 paging entries,
user entry and the dispatcher, reset and guest procedure bytes. It checks
1,787 single-byte rejection cases, including 126 for startup, 136 for routing,
247 for guest staging, 158 for the IDT and three stubs, 16 for the page-fault gate and stub,
229 for the handler and trace, 94 for terminal guards, 41 for initial reset, 141 for retirement reset,
85 for return, 156 for terminal wipe and 122 for diagnostics. Counts include
overlapping checks. Another 32 changes to initial descriptor low halves must
be accepted because installation overwrites them. This is a file observation
in a trusted scratch directory, not a proof that a loader will consume those exact bytes on another system.

* `ServicePilotMode` checks the ELF32 entry, Multiboot checksum, startup
  instructions and GDT selectors. The requested CR3 matches job A, CR4
  is 0x20, and the OR masks request PG, WP, TS, LME and NXE without
  changing other input bits. The far jump targets 0x100049 and the stack
  immediate matches the saved frame. This assumes flat protected-mode
  entry and successful operations. It does not establish CPU acceptance,
  descriptor cache effects, or translation behavior across the switch.
* `ServicePilotEnter` pins the 247 bytes from `enter_guest` through the
  jump to `resume`. Its three guards require an input byte, at most 256
  words and matching count and gas. It checks the frame operands, job
  token, three-tick budget and resume displacement. The selected target
  is canonical for every vector. With the modeled frame construction,
  restore reaches that target. The source is always a controller arena:
  `faults.c` observes `base == d.arena/8` with the generated objects, and
  the layout gate places both 2,656-byte devices, each with its 2,048-byte
  arena, inside supervisor BSS. Neither is a C semantics proof. The model
  does not execute the saves, copies and stores instruction by
  instruction.
* `ServicePilotFrame` models successful, disjoint bulk copies and explicit
  frame stores. `ServicePilotRestore.returns` gives the register and IRET
  state for matching restore bytes. `ServicePilotRestore.handoff` adds the
  `BootTSS` projection of descriptor installation and resume. Slot A selects
  CR3 0x103000 and the saved frame. Reading the unaligned TSS stack field
  after the modeled store yields RSP0 0x10d000. This assumes successful
  operations and no intervening writes, not actual interrupt delivery.
* `ServicePilotIDT.handoff` connects the TSS readback to interrupt entry.
  With successful installation and delivery, the timer, yield and exit
  stubs produce the expected register and memory projection at 0x100239.
  A ring-3 software INT cannot select the timer gate. The proof allows
  arbitrary intervening user register changes with unchanged CS. It does
  not execute that interval, the exception stubs or the shared handler.
* `ServicePilotHandler.delivered` connects these entries to the fifteen
  native register saves and a projection of the decision to dispatch,
  enter `end_service` or fail. It assumes successful identity accesses,
  the active job root and peer pointer, and no interference. A mismatched
  synchronous vector fails. Timer delivery bypasses the trace and decrements
  a positive budget, retiring on the last tick or an invalid continuation.
  The projection does not execute all instructions, model PIC response,
  or assume `end_service` returns to the dispatcher. The pilot switches
  stacks there, unlike the paired returning hook.
* `ServicePilotTickReturn.at_call` selects a paid invocation in any boot
  prefix, even if the serial session later stops. At each live Invoke
  boundary after CALL through pending RET, consider a first raised,
  unshadowed IRQ0 instead of the next guest instruction. The disabled B
  slot follows from reset and history. The continuing handler charges A
  from three ticks to two without using either hook. The 21-step dispatch
  path stops at RET, the reload consumes it once and selects A again.
  The linked resume path and register restore read that same state. They
  agree on the interrupted PC, byte RSP, selectors and projected flags.
  The 15 saved registers are restored, the job root is unchanged and the
  IRET checks give CPL 3, IF 1, IOPL 0. These are two views of one return,
  not two IRETs.
* `ServicePilotTickCold.after_tick` joins those views on a single user state.
  Both tenants' private memory cells survive the interrupt. Supervisor
  fills may change page-table A/D bits. The dispatcher preserves the
  translation context, and the linked CR3 load leaves an empty TLB,
  including the global tag. The 16 GPRs and CF/ZF/DF agree with the live
  prefix. Translated instruction bytes still match the loaded image. The
  pending instruction decodes identically, attempts the same operand, and
  every attempted access translates all eight aligned bytes into A, not B.
  This theorem covers the pending instruction. The replay below covers
  the remaining guest instructions.
* `ServicePilotTerminal.destination` checks the seven branches at
  `end_service` against the linked template. The saved vector must match
  the supervisor expectation and RBX must identify job A. Non-129 vectors
  additionally require the two probe markers. A timer probe with remaining
  ticks branches to failure. `terminal` connects passing checks to reset
  and return under the stack and translation assumptions below. A failed
  guard goes to 0x100629 for terminal erasure instead of returning.
* `ServicePilotReset.initial_reset` checks the service CALL and initial
  reset setup. Starting after the service CALL, it projects the fixed stack
  and job-B disable store. Given stack and arena translation hits, the
  generated reset takes 11,283 backend steps through its last POP. It
  clears 8,192 arena bytes, preserves the disabled job token and storage
  above the stack, and leaves the return word pointing to 0x1003a7.
  The layout checker separately resolves the two later controller CALLs
  against `boot_cases` and `serial_cases`, not their C semantics.
* `ServicePilotStart` checks the probe templates and vector assignments.
  The projected serial CALL requires `boot_cases` to return 1 and the
  observed guest count to equal 4. Exit status 16 additionally requires
  `serial_cases` to return 1, completed diagnostics and a passing final
  scan. Three negative boots change one comparison each. Two fail before
  the greeting and the third after all six replies. These checks assume
  intact returns and do not establish the correctness of the returned values.
* `ServicePilotReset.execute` starts after the terminal checks. Given a valid
  suspended supervisor stack, successful argument loads and the specified
  translation hits, it models the stack switch and CALL. The generated
  reset takes 11,283 backend steps through the last POP, clears all 8,192
  arena bytes, preserves the captured result pair and caller continuation,
  and leaves the reset return address pointing to 0x1005a4. This does not
  establish the preceding checks, the RET, or subsequent frame cleanup.
* `ServicePilotReturn.returns` extends that reset through the arena scan,
  176-byte saved-frame erase, job-token clear and return to the suspended
  caller. It proves the six native POPs restore their respective stack
  slots and the result pair reaches RAX and RDX. The model projects the
  RETs, SCASQ and STOSQ, assuming forward direction, valid return targets,
  permitted accesses and no interference. A nonzero arena word prevents
  modeled return. No failed-path erasure or stack-residue claim follows.
* `ServicePilotPorts.trace` decodes the straight-line initialization slice
  for any incoming AL, AH and DX. The 17 writes program COM1, then the PIT,
  then the PICs. The proof assumes successful sequential execution and does
  not establish that devices accept writes or deliver ticks on time.
* `ServicePilotRestore.protected_region` excludes successful modeled user
  walks into [0x117000, 0x200000), containing the controller and mailbox
  storage. This is not proof of dynamic translation or fault handling.
* `ServicePilotCode.linked` ties the three procedures to the registered
  encoders at pilot offsets. This check alone does not cover their callers.
* `KServicePacketAccess` proves index bounds in a Lean model of dispatch.
  `KServiceStream` and `KServiceAckWire` cover a buffered exchange and echo
  under serialized ownership. These are not proofs of actual C accesses,
  UART delivery, or processor store ordering.

## From the loaded image through both startup probes

`ServicePilotProbeBoot.execute` starts the charged call history on the
machine returned by the probes, not on another copy of the image.

1. `ServicePilotInitialArena.loaded_boot` starts from the unmodified
   PT_LOAD projection, before any vector-129 store. The first reset leaves
   a zero vector and counter. Projecting its saved RET reaches 0x1003a7.
2. `ServicePilotProbeCall.fault` checks the live MOV and PUSH that mark the
   private data and stack pages. UD2 saves its own PC (0x200017). The proof
   uses the installed hardware gate for vector 6 and the linked no-error
   stub, checks both markers, and follows the reset back to 0x1003b8.
3. `ServicePilotProbeTimer.timer` permits any finite number of EB FE jumps
   at 0x200027 before each of three raised, unshadowed IRQ0s. The first
   two dispatches resume the actual interrupted machine with two ticks,
   then one. The third reaches the guard with zero credit. Here the
   expected vector is **32**, so this is a successful probe, not a normal
   call timeout. After reset the saved return points to 0x1003c9.
4. `ServicePilotProbeArm.ready` changes only the expected vector to 129.
   The same raw state, including its page-table updates, starts the four
   embedded calls with counter zero, then the serial history.

`ServicePilotProbeStream.execute` takes **any** modeled status and RX
streams through this startup, the charged calls, and the terminal scan.
It does not require a valid input, a ready UART or a preselected failure.
Status is indexed by reads, RX by successful receives. An error during
the greeting or a reply can precede a malformed byte in the candidate
input. Only the transferred prefix counts. In this namespace:

* `Result.input` and `Result.byte` identify each received byte. The bound
  is **1,626 RX bytes**: six times two length bytes, 268 payload bytes and
  one echo. TX adds the five-byte greeting and six three-byte replies to
  the 1,649-operation budget. The proof does not require prefetching.
* `finite_iff` says exactly when a finite buffer suffices. A successful
  RX poll beyond its end needs more input, not a fictitious byte or a
  timeout. `sharp` exhibits 1,625 bytes missing the last echo: always-ready
  RX needs one more byte, but an actual failed poll closes the same buffer
  with status 17. `Result.padding` permits arbitrary suffixes after 1,626
  bytes for a fixed returned startup, schedule and status stream.
* `Result.serial_iff` parses the actual received bytes. `Result.events`
  fixes the charged event list from those bytes alone. `Result.reply`
  bounds TX before diagnostics by the greeting and committed replies of
  that run, with equality on exchange success. A partial reply does not
  undo a debit. `Result.public_eq` gives the same wire result, counter,
  diagnostic, read count, status and final GPRs for fixed input and status
  streams even across different RAM and interrupt plans.
* `Result.success` requires both a complete exchange and the complete
  success receipt for status 16. A diagnostic timeout can still give 17.
  `Result.failure` uses the consumed cut, returns 17 and bounds reads
  including the diagnostic by 1,664,000,000. `Result.bounded` covers
  either path with 1,681,000,000 reads. `Result.terminal` supplies the
  wipe, scans and register tail on the actual returned state.

`ServicePilotProbeRefusal.refused_iff` separately gives an example stream
with a full failure diagnostic for each rejected buffer. The arbitrary
stream theorem does not promise that the diagnostic reaches the peer.

These are linked projections. The proof assumes installed and stable
tables, successful supervisor accesses, the stated deliveries at spinner
boundaries, and the mailbox, C-return, console and wipe contracts above.
It does not step firmware, all assembly or C, or prove a device will
generate the interrupts. A spinner without deliveries has no time bound.

## How many interrupts can a paid call survive?

During an ordinary paid call, **two timer interrupts can return to the
guest. A third ends the service in failure.** These are raised, unshadowed
IRQ0s at live Invoke boundaries after CALL through the pending RET. A gap
can be zero, including between two deliveries. The proof assumes gate
delivery, stable installed tables and successful supervisor accesses.
It does not establish physical recognition, PIC acknowledgement, a PIT
deadline or interrupt safety at arbitrary points during startup, in the
shim or in supervisor code.

* `ServicePilotTickReplay.continue_from` matches every prefix from the
  resumed cold state to the reference guest trace and supplies the rest
  through the pending RET. Each return debits the budget (3 to 2 to 1).
  `ServicePilotTickComplete.finish` connects the remaining trace to RET,
  INT 129, reset and the caller. It preserves the reply and guest step
  count, not all machine state. Page walks can update the page tables.
* `ServicePilotTickWindow.run` chooses zero, one or two returns separately
  for each paid call in any finite mailbox event history. The four embedded
  calls still pass the initial count guard. At most six serial calls follow.
  `ServicePilotTickSelect.adjacent` starts the next call from the actual
  returned state, including all 4,096 table words, the staged code's zero
  tail and a fresh budget of three. Identical call lists, setup and plans
  give identical boundary states and counts (`same_calls`).
* `ServicePilotTickSelect.at_call` selects any paid occurrence, including
  repeated requests, and allows a third tick at any fitting cut. The final
  decrement precedes the decoded call to `end_service`. Vector 32 instead
  of 129 takes the failure branch at 0x100629. Under the terminal erasure
  and port assumptions above, `ServicePilotTickFailTail.fail` gives both
  scans, the cleared ranges, register cleanup, status 17 and at most
  15 million additional reads. The selected call's normal reply and the
  rest of the reference history are **not** executed on this path.
* For completed calls, `ServicePilotTickSuccess.transport` and
  `ServicePilotTickFailure` run the final scan on the new state. With the
  same wire inputs and readiness, the counter, diagnostic bytes, status,
  reads and final GPRs agree with the original session, including stopped
  exchanges and partial writes. These are modeled observations, not proof
  that the compiled C or physical UART implements the exchange.

For the ordinary history without the two probes, the counted slices are
guest steps, 11,283 steps per initial or returning reset, and 21 per
continuing dispatch. The upper bound is 198,233 without
interrupts and 198,653 with up to 20 dispatches, including prefixes that
expire. It excludes handler overhead, controller work and port operations.
It is neither an elapsed-time bound nor an exact worst-case step count.

The dispatch limit itself is attainable. In `ServicePilotTickExamples.twenty`,
all ten calls take two interrupts just before RET. With the stated readiness
bound, the six-packet `allSix` exchange leaves the peer suffix unread and
the same charged run emits `000000000000000a FORM BOOT DONE` followed by
LF, with status 16. This is a Lean witness, not a timed emulator run.

Including startup, `ServicePilotProbeBoot.Run.work` adds two resets, four
marker stores and two continuing probe dispatches, giving **221,265 plus
the number of spinner jumps** for those slices. The same exclusions apply.
`ServicePilotProbeSession.twenty_two` exhibits all 22 continuing dispatches
under the readiness bound. The two probes leave the ten-call receipt
unchanged.

## Denied alternatives at a live guest boundary

`ServicePilotFaultWindow.at_call` selects a paid occurrence in that same
post-probe history, even when requests repeat. From the end of CALL to the
pending RET, `ServicePilotFaultBoundary.cover` includes both ends of every
guest segment, including zero-step segments after a timer return. Every
byte of the actual pending operand translates into A's private memory.
In contrast, reads, writes and fetches in the guard page
`[0x202000, 0x203000)` are denied. These are **alternative attempts**, not
failures of the decoded guest program. The prefix bound above still applies
to the counted slices. It does not count exception handling or cleanup.

Assume the processor delivers vector 14 with a supplied error word, the
installed tables stay stable and the supervisor accesses complete. The
denial alone does not establish the exception class or error code.
`ServicePilotFaultLive.data` and `.fetch` start from the live translation
state, not a freshly primed copy. The hardware gate selects 0x1001bb, while
a user software INT cannot select it. The linked stub pushes the vector
above the hardware error word and jumps to 0x100239. A data attempt saves
the current PC. A fetch saves the attempted RIP. The trace compares 14
against 129 and branches to 0x100629 without spending a timer credit.
The selected call does not return a reply or run the remaining history.

Before cleanup the handler preserves all tenant-reachable bytes. Under
the terminal assumptions above, the wipe clears both private arenas and
all 184 bytes of the supervisor CALL and saved frame. For two refusals with
the same shared text page, console status stream and starting read index,
`ServicePilotFaultIsolation.agree` proves equal tenant-visible bytes, all
16 final GPRs, diagnostic output, read count and status 17. The diagnostic
may be partial and uses at most 15 million additional reads.

`ServicePilotFaultExample.thirty` checks all ten call positions with the
same RET pending at credits 3, 2 and 1. These are 30 alternatives on one
modeled history, not 30 hardware faults or an emulator timing measurement.

## Trust boundary

The pilot trusts a serialized supervisor, its C and assembly, a working boot
loader, memory mappings, a single peer and the emulator. The supervisor's
mailbox and registers are not a proven physical implementation of Lean values.
The test has no authentication, durable commit, crash recovery, reset replay
protection, proof of all memory accesses, or timing isolation. The transfer
loop and final diagnostic each limit status reads per byte, not elapsed time.
The serial wrapper clears its private buffer and device record on ordinary
and protocol-error returns. This does not cover traps that bypass the wrapper,
supervisor stack contents, or hardware reset. Host deadlines are not kernel proofs.
See [observers](SERVICE-OBSERVERS.md), [physical blockers](SERVICE-PLATFORM.md)
and [the paired image boundary](STANDALONE-BOUNDARY.md) before comparing
this evidence to a release requirement.
