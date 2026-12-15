# Form service proof gate

## Original paired template to exact host release

Start with [ServicePlatformOnline.execute](../FormLang/Architecture/ServicePlatformOnline.lean).
`meter w fuel` takes **one instruction budget** and produces the terminal CPU,
ordered DMA replies and unused fuel, or refuses. It checks the original file
before staging and runs the two handlers to their actual dispatch PCs. The
second handler continues at the first handler's read offset. The DONE loop
stops at the first matching debug OUT, before any HLT. The evaluator does not
pre-scan UART status or receive exit lengths from the caller.

The proof charges the [fixed segments](../FormLang/Architecture/ServicePlatformOnlineRows.lean)
on entry. If the 119th ready sample ends a prefix of length `j`, the exact
charge is **28,529 + 3 × j**. `cutoff` proves smaller budgets refuse and larger
ones change only the remainder. On the always-ready example, `ready` proves
this for every budget with cutoff **28,886**. In particular, insufficient fuel
is a refusal by the model, not a claim that hardware stops or cleans up.

The [first-hit proof](../FormLang/Architecture/ServicePlatformOnlinePrior.lean)
uses reachable states. A [checked counterexample](../FormLang/Architecture/ServicePlatformOnlineDone.lean)
shows why the final PC alone would not suffice for an arbitrary image: a
jump to itself at `0x10106a` can give another successful cut.

`Online.exact` relates the metered result to the poll-limited specification
with `limit = (fuel - 28529) / 3` using natural-number arithmetic.
[ServicePlatformTemplateRun.execute](../FormLang/Architecture/ServicePlatformTemplateRun.lean)
proves that `run w limit` returns a certified terminal state `u` and DMA replies
`rs` **if and only if** the original file equals `shipped`,
`ServiceModeSwitch.Ready w.mode` holds, the schedule has exactly 782 entries,
and the first `limit` UART samples contain at least 119 ready hits. No receipt,
intermediate machine or checker verdict is an input. `ServicePlatformTemplateRun.reject`
rejects any differing optional byte, including a missing or extra byte or one
that [staging](../FormLang/Architecture/ServicePlatformTemplate.lean) would overwrite.

`ServicePlatformTemplateRun.sound` turns any successful return into `Certified`.
Its `executed` field gives **the same** `ServicePlatformBootRun.run (patch w) limit =
some (u,rs)` used below. The patched file is `staged`, satisfies the boot input
witness and passes `ServiceCapstone.check` with `ServicePortLog.writes u.log`.
By `Certified.exact`, `ServiceCertificate.released` returns a pair exactly for
status `2 * u.x.r 0 + 1` (33) and that exact UART byte list, and the pair must
be `(some 42, some 255)`. This is a modeled host decision, not security release
approval or evidence of physical execution.

[PortObserver.exact](../FormLang/Architecture/ServicePlatformPortObserver.lean)
compares independently chosen inputs at the same fuel. Given one success,
the other world returns the same complete port history, status, release,
read count and remainder exactly when its static checks pass and UART bit 5
agrees on the reads actually consumed. The [observer policy](SERVICE-OBSERVERS.md#what-the-paired-terminal-log-reveals)
separates this from DMA, account, mutual refusal and timing claims.

* [ServicePlatformBootRun.accepted](../FormLang/Architecture/ServicePlatformBootRun.lean)
  uses the staged file in place of the original. `World` supplies arbitrary
  initial RAM and scratch/register inputs, sequential DMA batches and tenant
  choices, and an indexed UART oracle. The [loader](../FormLang/Architecture/ServicePlatformBootImage.lean)
  projects fixed PT_LOAD ranges. [ServiceModeSwitch.Ready](../FormLang/Architecture/ServiceModeSwitch.lean)
  assumes uninterrupted flat protected entry at `0x100010`, CPL 0, bounded
  CR0/EFER with PE set and PG/LMA clear, PAE, long mode and NX support, legal
  controls, valid fetches and descriptors. The proof connects machine projections,
  not continuous hardware semantics.
* [ServicePlatformBoot.complete](../FormLang/Architecture/ServicePlatformBoot.lean)
  gives `ServicePlatformBoot.Complete` for that return. `Stages` links launch,
  four switches, the paid terminal run and concatenated replies. The native
  results are 42 and 255. `u.reads` is the shortest prefix reaching hit 119.
  `Stages.count` charges **28,529 + 3 × u.reads** software steps through OUT,
  counting each switch and each successful REP comparison once. This excludes
  loader work, DMA, architectural interrupt delivery, projection changes and
  optional HLT. It is not a cycle or wall-clock bound.
* `ServicePlatformTemplateRun.ready` uses the example mode, empty DMA batches,
  an all-A schedule and constant LSR 32: 119 reads and **28,886** charged steps.
  For the staged example, [ServicePlatformBootReady.ready](../FormLang/Architecture/ServicePlatformBootReady.lean)
  requires exactly `limit ≥ 119` for success, `stalled` fails at every limit,
  and `delayed` requires `limit ≥ d + 119` for its specified stream.
* [ServicePlatformBootStable.future](../FormLang/Architecture/ServicePlatformBootStable.lean)
  preserves `(u,rs)` for any oracle agreeing on the consumed prefix and any cap
  covering it. `earlier` rules out every smaller cap on the original run.
* [ServicePlatformBootCommit.cuts](../FormLang/Architecture/ServicePlatformBootCommit.lean)
  recovers the paid state and DONE path to `u`. No shorter DONE path from that
  state under the accepted oracle releases. Under **any** subsequent polling
  oracle, every such path retains `Kept`, `Held` and `NoReplay` at its endpoint.
  This does not guarantee completion under a different oracle.

## Development gate

**Development only.** Start with the Lean toolchain on PATH:

```sh
scripts/check-service-proofs.sh
# File-specific Lean execution: template read as data, never booted or modified
scripts/check-service-proofs.sh .lake/serverless/paired.elf
```

Both commands check the offline [platform snapshot and regression controls](SERVICE-PLATFORM.md).
They do not probe a live host. The first command builds the proof dependencies
and audits the transitive axioms of the named roots in
`scripts/proof-witness/Audit.lean`. It also runs
`scripts/proof-witness/PilotAudit.lean` over **every declaration** in the
`FormLang/Architecture/ServicePilot*.lean` modules, including private helpers.
An unimported pilot source fails the gate. The two reports count different
things and overlap. Only `propext`, `Quot.sound` and `Classical.choice` are
allowed. A clean audit checks dependencies, not whether a theorem models all
of a program or its assumptions hold on hardware. The separate
[pilot boot test](SERVICE-PILOT.md) compares the linked pilot with its
embedded ELF and exercises it under TCG.

The optional second command reads an existing **paired** ELF, stages two
one-byte requests in memory, compares both files byte for byte with the
embedded template and staged terms, observes the expected receipts (42, 255),
and checks mutations including both initial frames, the exit immediate and
the first byte of every registered procedure. It checks the startup CALL
targets and six comparison branches at boundary values, and rejects a
single-bit change at each of the 254 wrapper bytes. It then checks the paired
symbol inventory and its negative controls using `readelf` and `objcopy`.

The gate also [runs the complete projection](../scripts/proof-witness/Run.lean)
on that original file. It runs `meter` at 28,886 steps and refuses at 28,885.
Only after observing OUT does the witness compare the count with the separate
poll planner. `ServicePlatformOnline.run_eq` proves that, for every world and
poll limit, the [bounded stream](../FormLang/Architecture/ServicePlatformOnlineStream.lean)
version returns the same state and DMA replies or the same refusal as
`ServicePlatformTemplateRun.run`. The test checks 119 polls, the wire, debug
OUT and host release. It also checks refusal
for a modified request byte that staging would erase, a short schedule, wrong
CPL, one sample too few, a stuck UART, wrong status, and short or extended output.

`scripts/check-serverless.sh` runs this gate on its freshly built template.
See [native SERVICE lifecycle](ARCHITECTURE-COVERAGE.md#native-service-lifecycle)
for the audited contracts, instruction bounds and remaining assumptions.
It does not boot a guest or measure performance.
The concrete file verdict is an observation by the Lean evaluator, not a
proof by kernel reduction of every byte of a particular external file.

For an offline artifact rehearsal, build `lake build formcheck` and run
`python3 -B scripts/formservice/offline.py` against the same existing template.
This checks the staged native verifier, 12 image mutations, deterministic
in-memory packaging and rejection of a wrong test pin. Unlike the interactive
review workflow this does not boot QEMU or publish an archive. Local digests
are not operator approval or proof that a production artifact is trusted.

## Physical byte and device projections

`ServicePlatformConsole.all_runs` combines the staged post-DMA handoff,
projected mode switch, all nine loaded procedure bindings, quota startup,
native job results, loaded paired execution and modeled 119-byte transmit
queue. It constructs a linked pair per handoff and proves that every completed
voluntary pair from the returned supervisor state with the given restores
and gate flags satisfies the contract. The read count is
fixed by the UART readiness bits. The gate also audits the read-only DMA
disclosure and unfair IRQ starvation counterexamples,
the separate six-tick witness and refusal of timeout prefixes. See the
[x86 reference contract](SERVICE-PLATFORM.md) for premises and the separate
`--exercise` command, which runs both real VM launches and the native timing
comparison. None of these admits the host or guest for physical deployment.

## Loaded paired execution

`X64StagedRun.loaded` instantiates `ServiceLoaded.execute` for the embedded
request. Lean checks admission, setup, both frames and the exit bytes. The
execution starts at the loaded frame projection, not at firmware reset.
It requires no supplied success verdict, dispatch choices or receipt.

1. A and B each execute INT 128 and a 22-step dispatch. A resumes at
   `0x200002` on the second reload's RAM. B's saved frame survives A's
   call, INT 129, serial row, reset and terminal dispatch. B resumes on that
   dispatch's RAM, not on a fresh copy of the image.
2. Both trace guards feed the serial rows. `ServiceAccounts.checked` links
   the quota ledger to those same reset results via staged ABI entries.
   Terminal dispatches take 22 and 21 steps. Both slots are dead and both
   private regions are zero at the end.
3. One UART status stream spans both rows and DONE. `Within B lsr` requires
   a ready sample within B reads from every index. `ServiceFinish.observe`
   combines the actual transmitted row bytes with a polled console model
   for the linked DONE string and the modeled exit device. It yields the
   exact 119 bytes and status 33. The parser and release gate agree on 42/255.

`loaded_ready` bounds the listed slices at **24,855 steps** for the always-ready
device: both yield dispatches, shims, guest paths including RET, serial rows,
reset wrappers and terminal dispatches. This excludes trap/restore glue,
quota execution, DONE and host work. It is not a hardware time bound.

For the staged post-DMA handoff, `ServicePlatformLaunch.uniform` returns the
same supervisor state and step count for every snapshot padding and scratch
ledger. Its 14-word reset and four reserve/dispatch bodies take `k ≤ 829`
steps. [`Started.instructions`](../FormLang/Architecture/ServicePlatformRun.lean)
checks live instruction bytes through each pending RET. From the warmed
projected entry, [`ServicePlatformStepLaunch.run`](../FormLang/Architecture/ServicePlatformStepLaunch.lean)
connects those bodies with 44 caller instructions and five callee RETs:
`0x10040d` to `0x10011b` in `k + 49 ≤ 878` steps. For the paired image
[InstallPrice.price](../FormLang/Architecture/ServicePlatformInstallPrice.lean)
proves `k = 733`, so this segment takes exactly 782 steps.

The [image witness](../scripts/proof-witness/Check.lean) observes **782 projected
steps**, including those 44 caller instructions and five RETs, with both slots
ending at 2. It also checks that gas 257 reaches the rejection path and a
malformed startup opcode cannot step.

[`ServicePlatformStepWalk.follow`](../FormLang/Architecture/ServicePlatformStepWalk.lean)
threads agreeing auxiliary memory through any choice of one supervisor root
per instruction. Each step performs 15 ordered byte walks for the instruction
window, then applies projected data changes. With an intact endpoint, the
final memory has exactly the low-chain marks from the prior and chosen roots.
`ServicePlatformStepWalk.excess` rejects extra root choices past `0x10011b`.
Data accesses use absolute word addresses. This is not physical execution or
a model of cache behavior, trap delivery or firmware.

[`ServicePlatformFirst.first`](../FormLang/Architecture/ServicePlatformFirst.lean)
continues from `0x10011b` on the same walked RAM with the original guest pair.
Given `Handoff` and `Started`, `exact_length` says `execute` succeeds exactly
for `k + 49` startup roots. [`ServicePlatformFirstResume.run`](../FormLang/Architecture/ServicePlatformFirstResume.lean)
checks four byte windows: job selection and setup through MOV CR3 under one
separately chosen root, then stack setup and restore under A. It checks IRET
against the live GDTR bytes and GDT entries and reads RSP0 back from the
TSS at `0x1010c4` (`0x10d000`), assuming an installed TR and legal data accesses.

[`ServicePlatformFirstEntry.Returned`](../FormLang/Architecture/ServicePlatformFirstEntry.lean)
identifies INT 128 in the physical shim. [UserWalk.project](../FormLang/Architecture/ServicePlatformUserWalk.lean)
starts on handoff bytes with [projected IDT stores](../FormLang/Architecture/ServicePlatformIntDescriptor.lean)
and the CALL store. Every prefix
preserves both byte-indexed table blocks modulo accessed and dirty bits.
[UserFetch.first](../FormLang/Architecture/ServicePlatformUserFetch.lean)
reads the two bytes by consecutive CPL 3 walks under the actual restored CR3.
`ServicePlatformFirst.instruction_iff` makes the same exact-length requirement
apply to this translated decode. These are fresh walks, not cache lookups.

[ServicePlatformInt.first](../FormLang/Architecture/ServicePlatformInt.lean)
continues on the **post-fetch RAM**. The [live gate](../FormLang/Architecture/ServicePlatformIntLive.lean)
selects the stub at `0x100229`. [Delivery](../FormLang/Architecture/ServicePlatformIntDelivery.lean)
places the hardware frame, reads the nine stub bytes through root A and
reaches `0x100239` at CPL 0. Only the seven frame words can change. Both
admissions remain paid. `Agrees` links registers, DF, current job, the
frame and the positive decision to the same `Joined` witness.

[ServicePlatformYield.first](../FormLang/Architecture/ServicePlatformYield.lean)
continues the same delivered event and preserves both paid admissions.
From `ServicePlatformYieldState.State` at the common label,
[ServicePlatformYieldCall.enter](../FormLang/Architecture/ServicePlatformYieldCall.lean)
saves registers and takes the trace shortcut: vector 128 returns immediately.
The current job and peer come from live pre-CALL RAM. The dispatch CALL
replaces the trace return address `0x100295` with `0x100326`.
[ServicePlatformYieldRead.exact_block](../FormLang/Architecture/ServicePlatformYieldRead.lean)
proves equality with either root's translated pull, including failure.
On a checked low identity walk the entries may be unmarked. The first byte
of a nonempty block sets all three accessed bits once. Other paths use
ordered fresh walks.

[ServicePlatformYieldDispatch.dispatch_at](../FormLang/Architecture/ServicePlatformYieldDispatch.lean)
proves 22 native dispatcher steps for either caller on the warm ABI
projection, not translated reads of dispatcher code. After RET, reload
and TEST, A selects B (`0x113000`) with root A still active.
The physical byte projection recovers every aligned word. No cache execution
is inferred.
[ServicePlatformYieldImage.merge](../FormLang/Architecture/ServicePlatformYieldImage.lean)
preserves the DMA merge on projected bytes given matching saved registers
and the same merge relation on input RAM.

[ServicePlatformPeer.first](../FormLang/Architecture/ServicePlatformPeer.lean)
continues on that dispatcher's bytes at exactly `k + 49` startup entries.
[ServicePlatformPeerSetup.setup](../FormLang/Architecture/ServicePlatformPeerSetup.lean)
prepares B, switches from root A to B and reads the restore bytes through B.
[ServicePlatformPeerFrame.transfer](../FormLang/Architecture/ServicePlatformPeerFrame.lean)
uses retained frame slots to recover B's original continuation except for
memory. [ServicePlatformPeerEntry.enter](../FormLang/Architecture/ServicePlatformPeerEntry.lean)
uses the observed TSS `RSP0 = 0x117000` to recover the original invocation
result on the projected next gate.
[ServicePlatformUserFetch.instruction](../FormLang/Architecture/ServicePlatformUserFetch.lean)
proves the two-byte `INT 128` fetch given the user entry, shim and tables.
`Peer.first` stops at the fetch, before B's gate delivery.
[ServicePlatformPeerPaid.paid](../FormLang/Architecture/ServicePlatformPeerPaid.lean)
preserves both admissions and `saved` preserves A's 22 saved words.
[ServicePlatformPeerMerge.resume](../FormLang/Architecture/ServicePlatformPeerMerge.lean)
and `fetch` commute the respective RAM updates with the DMA merge.

[ServicePlatformSecond.first](../FormLang/Architecture/ServicePlatformSecond.lean)
continues from that same two-byte `INT 128` fetch under root B, without a
second launch. Given `Handoff` and `Started`, `exact_length` makes `k + 49`
startup roots necessary and sufficient for success. `deliver` uses B's
post-fetch RAM and reaches `0x100239` at CPL 0, before `CLD`. Only the seven
words in `[0x116fc8, 0x117000)` can change. A's 22 saved words, the quota
ledger and both paid admissions survive. `Agrees` binds the event to the
same pair's second supervisor invocation via
[MatchAt true](../FormLang/Architecture/ServicePlatformIntObserve.lean):
registers, DF, current job, seven frame words and a positive decision on
both sides, not equality of entire machines. The model assumes successful
gate delivery, not continuous hardware execution.
The [image tests](../scripts/proof-witness/Check.lean) cover warm and cold B
walks, frame overwrite boundaries and rejection of the wrong root or altered
TSS, gate, supervisor walk or stub bytes.

From B's delivered event and `Dispatched q d v true`,
[ServicePlatformBackMerge.saved](../FormLang/Architecture/ServicePlatformBackMerge.lean)
supplies the 22 unchanged A frame words at `0x10cf50` required by
[ServicePlatformBackAgreement.agree](../FormLang/Architecture/ServicePlatformBackAgreement.lean).
It links B's selection, published slot, 22 frame words and aligned quota
ledger to the same pair's second dispatch. B selects A (`0x109000`).
[ServicePlatformBackMerge.merge](../FormLang/Architecture/ServicePlatformBackMerge.lean)
carries a DMA merge on B's delivered RAM to the projected output bytes.
The [staged witness](../scripts/proof-witness/Check.lean) checks live byte
reads through B's yield CALL, then warm dispatch, both frames and the paid
ledger. It rejects a wrong root, altered code or vector and inactive A.

[ServicePlatformRejoinEntry.enter](../FormLang/Architecture/ServicePlatformRejoinEntry.lean)
uses that second dispatcher's bytes to switch back to A and restore the
frame A saved on yield. `Returned` gives user PC `0x200002`, not the
startup PC `0x200000`. `Joined` relates the restored registers to the same
paired continuation after rebasing memory.
[ServicePlatformRejoin.resume](../FormLang/Architecture/ServicePlatformRejoin.lean)
adds the translated four-byte fetch and decode of `.load 7 0`. It neither
reads the operand nor executes the load. After fetch, `Resumed` preserves
both 22-word frames, aligned quota words and both `Held` proofs (`1 false`).
Under `Handoff` and `Started`, `first` connects both selected returns
(A yields to B, then B yields back to A) and `exact_length` characterizes
`instruction` success by `ts.length = k + 49`. Both dispatches use the warm
ABI projection, not hardware execution. The cost exclusions below still apply.

Under the same `Handoff` and `Started`,
[ServicePlatformShim.first](../FormLang/Architecture/ServicePlatformShim.lean)
executes 12 translated instructions from `0x200002` to `0x200050`, counting
the resumed load and CALL once each. `exact_length` still requires exactly
`k + 49` labels. [ServicePlatformShimPrefix.before](../FormLang/Architecture/ServicePlatformShimPrefix.lean)
preserves live data from just after the load until CALL.
[ServicePlatformShimDma.first](../FormLang/Architecture/ServicePlatformShimDma.lean)
extends the quiet/device memory split through CALL.

From that entry, [ServicePlatformShimReturn.execute](../FormLang/Architecture/ServicePlatformShimReturn.lean)
gives the warm wrapper path, return destination `0x200039` and projected
output `(1, 42)`. [ServicePlatformShimPrice.price](../FormLang/Architecture/ServicePlatformShimPrice.lean)
counts exactly 60 steps (7 prologue, 45 body, 8 epilogue), excluding RET
and output stores. [ServicePlatformShimRetFrame.frame](../FormLang/Architecture/ServicePlatformShimRetFrame.lean) and `held`
preserve both 22-word frames, aligned quota words and both `Held` proofs
through projected publication. This is not physical wrapper execution or hardware
interrupt delivery and does not cover `INT 129`.

[ServicePlatformInvokeBody.trace](../FormLang/Architecture/ServicePlatformInvokeBody.lean)
connects either tenant's wrapper path to translated execution, six saved
source registers, RET and ordered publication. `cut` splits the body at
any instruction boundary, with the next fetch and suffix to the same RET.
Given `Called` and intact wrapper text in post-CALL RAM,
[ServicePlatformInvokeTrace.trace](../FormLang/Architecture/ServicePlatformInvokeTrace.lean)
replays A from `0x200050` with cuts 0 through 60. The warm `XSt`
shadow tracks registers and cache annotations. Fresh user walks on live byte
RAM supply instructions and operands without intervening external writes.
[ServicePlatformInvokeStep.Live.fetch](../FormLang/Architecture/ServicePlatformInvokeStep.lean)
uses [ServicePlatformInvokeFast.window_eq](../FormLang/Architecture/ServicePlatformInvokeFast.lean),
which equates the two fetch windows for every root, PC, RAM and length.

At every cut, `Keeps` preserves bytes outside `[0x108fc8, 0x108ff8)`.
At RET, `Trace.slots` identifies all six saved words with A's original registers.
[ServicePlatformInvokeLeave.ret](../FormLang/Architecture/ServicePlatformInvokeLeave.lean)
reads the translated return slot and resumes at `0x200039`.
[ServicePlatformInvokeExit.ordered](../FormLang/Architecture/ServicePlatformInvokeExit.lean)
proves the status store, result store and fetch of `INT 129` at `0x200042`,
stopping before delivery. For staged pages and `Keeps`,
[ServicePlatformInvokeStatus.status](../FormLang/Architecture/ServicePlatformInvokeStatus.lean)
gives `(41, 1) → (1, 1) → (1, 42)`. `ServicePlatformInvokeExit.agree`
proves final agreement with projected publication at every aligned word
except the data PTE at `0x106008`, where RAM records the dirty bit.

The [staged witness](../scripts/proof-witness/Check.lean) (`checkRejoin`,
`702d903` extended by `c4999b5`) checks A's 15 saved registers, user return
and translated shim through CALL on warm and cold peer paths. Warm-only controls observe
a changed load operand and reject wrong roots, invalid return fields,
corrupt opcodes, denied text, data or stack access and gas `257`.
`checkInvoke` (`510d9c4`) checks both paths through the six saves and restores,
RET target and stack pointer, result registers, final words, dirty bit,
next PC `0x200044` and selected protected words. Warm controls observe a
changed RET target and the status-only intermediate store. They reject wrong
CPL, a corrupt wrapper opcode, a supervisor return slot, read-only output
and a wrong exit vector.

[ServicePlatformIntDma.first](../FormLang/Architecture/ServicePlatformIntDma.lean)
extends the result to checked, sequential device batches through startup.
At the label the reservation is byte-identical to quiet execution, with
the exact device-only replies and exterior bytes.
[ServicePlatformYieldDma.first](../FormLang/Architecture/ServicePlatformYieldDma.lean)
preserves this split through selection of B. Its `compare` proof derives
the matching saved registers from the two restores and deliveries rather
than assuming them. [ServicePlatformPeerDma.first](../FormLang/Architecture/ServicePlatformPeerDma.lean)
keeps the same split through B's restore and fetch. Its witness retains
both denied operations and the subsequent successful readback.
[ServicePlatformSecondDma.first](../FormLang/Architecture/ServicePlatformSecondDma.lean)
preserves the RAM split and device replies through B's gate. Its `witness`
retains the example transcript and the exterior byte `0xa5` at `0x800000`. These
results require no bypass or interference after the final checked batch
before the first job gate. The bound below excludes the device batches,
switches, restores, user fetches and interrupt wrappers.

In [`ServicePlatformRun`](../FormLang/Architecture/ServicePlatformRun.lean),
`Started.cost` bounds `p.counted + 44 + k` at **25,684 steps** for an
always-ready device. That 44 counts yield dispatches, not startup.
`Started.connected` adds the 49 startup instructions, giving a bound of
`23897 + 2 * BootSerialReturn.rowBound B`, or **25,733 steps** for `B = 1`.
[ServicePlatformShimOutcome.bound](../FormLang/Architecture/ServicePlatformShimOutcome.lean)
tightens that same startup-inclusive count to
`23679 + 2 * BootSerialReturn.rowBound B`, or **25,515 steps** for `B = 1`.
The underlying [ServiceOutcome.Pair.counted](../FormLang/Architecture/ServiceOutcome.lean)
includes both guest RETs but excludes reset RETs, output stores, wrapper glue
and quota calls. Live replay is not a second charge.

### From A's live invoke to B selection

[ServicePlatformInvokeDma.first](../FormLang/Architecture/ServicePlatformInvokeDma.lean)
carries the checked device transcript through A's invoke without new traffic
inside the wrapper. [ServicePlatformExitDma.first](../FormLang/Architecture/ServicePlatformExitDma.lean)
connects the two output stores to [A's vector 129 gate](../FormLang/Architecture/ServicePlatformExitGate.lean).
[ServicePlatformExitTail.finish](../FormLang/Architecture/ServicePlatformExitTail.lean)
replays `Receipt.line 0x201000 1 42` with 52 to `52 * B` UART polls.

Under `Handoff`, `Ready` and `Within B lsr`,
[ServicePlatformExitOutcome.execute](../FormLang/Architecture/ServicePlatformExitOutcome.lean)
chooses the launch before the device schedule. For that launch, `first` gives
`Complete` and `exact_length` gives a unique successful row budget exactly
when the schedule has `k + 49` entries and guest fuel is 60. From that row's
return, `reset` proves 11,283 steps plus the reset RET.
[Retired](../FormLang/Architecture/ServicePlatformExitReset.lean) records zeroed
A private bytes, all 22 saved B words preserved and B selected (`0x113000`)
before switching CR3. Retirement uses a separate ledger model, not physical
quota execution. `witness` gives 52 polls and `0xa5` at `0x800000`.

Unlike the two-job **25,515** bound, `ServicePlatformExitOutcome.subtotal`
counts startup, both yield dispatches, A's shim, guest including RET, two
stores, one receipt, reset including RET and terminal dispatch. `bound` gives
`12303 + BootSerialReturn.rowBound B` (13,221 for `B = 1`), excluding delivery,
wrapper glue, switch/restore and quota calls.

[ServicePlatformContinueEntry.resume](../FormLang/Architecture/ServicePlatformContinueEntry.lean)
restores B's saved user state from the machine selected by A's terminal
dispatch. This uses successful modeled gate delivery for A, not a proof of
physical delivery. B's restored registers match the original `p.d.guest.x`
after rebasing memory. Under CR3 `0x10d000`, four translated instruction
bytes at `0x200002` decode as `.load 7 0`. This fetch leaves A's private
bytes zero and B's private bytes intact. The supervisor walk's `Outside`
predicate alone misses two text-walk accessed bits:
[ServicePlatformContinuePaid.frame](../FormLang/Architecture/ServicePlatformContinuePaid.lean)
allows changes at `0x10f008` and `0x110000` even away from the TSS and
current-pointer stores. `counterexample` shows the latter byte changes on
zero RAM.

Under the same launch and UART hypotheses,
[ServicePlatformContinue.first](../FormLang/Architecture/ServicePlatformContinue.lean)
threads A's receipt and DMA replies through B's fetch. `exact_length` gives
a unique successful row budget iff the schedule length is `k + 49` and
fuel is 60. `execute` chooses the pair and launch before the schedule and
final batch. `witness` retains the 52 polls and `0xa5` at `0x800000` on
B's post-fetch RAM. The subtotal above still excludes the restore.

[ServicePlatformContinueWarm.start](../FormLang/Architecture/ServicePlatformContinueWarm.lean)
rebases B's original start witness on that RAM. `live` supplies `Live` for
[ServicePlatformShimTrace.trace_at](../FormLang/Architecture/ServicePlatformShimTrace.lean),
a generic 12-step theorem for either tenant given the resumed PC, CPL 3
and matching CR3. It executes the LOAD and 11 more steps through CALL to
`0x200050`. [ContinueCall.safe](../FormLang/Architecture/ServicePlatformContinueCall.lean)
proves that every cut of this suffix keeps the saved frames, B admission
and A wipe. [ContinueOutcome.execute](../FormLang/Architecture/ServicePlatformContinueOutcome.lean)
uses just B's retained request to reach that CALL on the original schedule.

### Both translated publications on one schedule

[ServicePlatformResultTrace.complete](../FormLang/Architecture/ServicePlatformResultTrace.lean)
connects that delayed CALL and the [projected B outcome](../FormLang/Architecture/ServicePlatformContinueReturn.lean)
to the same byte runner as A. `Pending.fuel` requires exactly 62 body steps.
`cut` covers 0 through 62 inclusive, with no earlier RET. Every cut and
both store states preserve A's wipe, B's admission, the ledger, both saved
frames, return slot and exterior bytes. RET resumes at `0x200039`. The
stores give `(0, 1) → (1, 1) → (1, 255)`, matching the pair's B result.
Decoding `INT 129` gives next PC `0x200044`, not B interrupt delivery,
a second receipt, device shutdown or continuous physical execution.

Under `Handoff`, `Ready` and `Within B lsr`,
[ServicePlatformResult.execute](../FormLang/Architecture/ServicePlatformResult.lean)
(`f468b0e`) fixes the pair, console and launch before the schedule and final
batch. For that start, `exact_length` gives a unique successful **A** row
budget iff the schedule has `k + 49` entries and the two body fuels are
respectively 60 and 62. `wrong_length` rejects any other length. `first`
ties both publications to the same device replies and device-only exterior
RAM. `Complete` adds only B's shim, body, RET and stores to A's subtotal:
`subtotal k n + 12 + 62 + 1 + 2 ≤ 12380 + BootSerialReturn.rowBound B`.
The same exclusions apply. This is separate from the two-job bound above.

The [staged witness](../scripts/proof-witness/Check.lean) checks delayed B
restore, LOAD and CALL after A's reset (`196cecc`, `9dd93be`, `262eaa5`).
[ContinueRecord.kept](../FormLang/Architecture/ServicePlatformContinueRecord.lean)
proves all four B metadata words survive dispatch. In contrast, `checkReturnB`
rejects stale selection, a substituted root or noncanonical saved RIP.
`checkInvokeB` (`31abc30`) checks both paths through the six saves and
restores, RET, intermediate status, persistent dirty bit, final result,
next PC, A scrub and ledger. Cold-path controls reject fuel 61 or 63,
a corrupt opcode, write-protected stack or output, and a wrong vector.

### B delivery, final dispatch and the live DONE loop

[ServicePlatformFinal.execute](../FormLang/Architecture/ServicePlatformFinal.lean)
extends the publication result through modeled B `INT 129` delivery, its
second row, reset and the final dispatcher TEST. Under `Handoff`, mode
`Ready` and `Within B lsr`, it fixes one pair, launch, startup count `k`
and console cursor `j` before **any** schedule of length `k + 49`, final
batch and warm root. `exact_length` characterizes success for that start:
the length must match and the four fuels must be `(60, p.a.m, 62, p.d.m)`.
`Complete` gives both private regions zero, both slots inactive, intact
tables and linked text, and no selected job. ZF selects `0x101044`.
Replies and nonreserved bytes agree with the device-only run.
[FinalDma.witness](../FormLang/Architecture/ServicePlatformFinalDma.lean)
instantiates the busy schedule with the example mode, silent hook, B root
and always-ready UART. It preserves the fault/readback transcript and
changes `0x800000` from zero to `0xa5`.

[FinalAccounts.close](../FormLang/Architecture/ServicePlatformFinalAccounts.lean)
uses the two reset endpoints. A's finish ledger feeds B's scan, not a fresh
ledger from B's frame. Both finish calls succeed, both reserve retries fail,
and each account satisfies `Held … 1 true` and `NoReplay`. These are
sequential ABI projections, not quota instructions executed between rows.

For actual row read counts `a` and `b`, [FinalClock.price](../FormLang/Architecture/ServicePlatformFinalClock.lean)
gives `715 + 3a` and `716 + 3b`. [FinalBudget.price](../FormLang/Architecture/ServicePlatformFinalBudget.lean)
gives `total = k + 24287 + 3(a + b)` with `104 ≤ a + b ≤ 104B`.
This subtotal excludes interrupt delivery, both guards, switch glue,
quota hooks and DONE. These are projected instructions, not device latency
or hardware cycles.

[End.observe](../FormLang/Architecture/ServicePlatformFinalRun.lean) checks
the selected PC and live finish block, then **models** sending the live
message starting at read `a + b`. It returns `some (wire, 33, j)` without
executing DONE. [FinalReply](../FormLang/Architecture/ServicePlatformFinalReply.lean)
separates the 104 executed row bytes from the 15-byte suffix. `release`
returns `some (some 42, some 255)` for status 33 and the exact stream.
`refused` rejects any other status or bytes. `prefix` rejects every proper
prefix at every status. This checks equality, not authenticity or delivery.

The instruction proofs start separately. [DoneLive.initial](../FormLang/Architecture/ServicePlatformDoneLive.lean)
uses the returned CPU, both logs and their combined cursor.
[DoneLoop.banner](../FormLang/Architecture/ServicePlatformDoneLoop.lean)
reads the live NUL-terminated message and executes the putc calls under
`Within`. It appends exactly the banner, without the NUL, and reaches
`0x101066` with EBX = 16 in `171 + 3d` steps for `d` additional reads.
Only the return word may change in memory. [DoneExit.exit](../FormLang/Architecture/ServicePlatformDoneExit.lean)
adds MOV and OUT (`0xf4 ← 16`, modeled status `2 × 16 + 1 = 33`) to reach
`0x10106a`. Only if execution continues does a separate modeled HLT step
fall through to `0x10106b`. Given a path to that exclusive endpoint,
[DoneCuts.exact_run](../FormLang/Architecture/ServicePlatformDoneCuts.lean)
accepts exactly its fuel, neither a shorter prefix nor extra steps. It
does not predict a physical halt, device exit or host response.

### Executed receipt: stop at OUT, not HLT

[Terminal.execute](../FormLang/Architecture/ServicePlatformTerminal.lean)
joins final dispatch to DONE for the staged `Handoff`, mode `Ready` and
`Within B lsr`. It fixes the pair, launch and counts before the schedule,
last batch and root. [TerminalRun.run](../FormLang/Architecture/ServicePlatformTerminalRun.lean)
returns the state just after OUT at `0x10106a` and the DMA replies.
`exact_length` requires exactly `k + 49` batches in the schedule and all
five exact fuels. One extra step for HLT fails this runner.

[TerminalReply.exact](../FormLang/Architecture/ServicePlatformTerminalReply.lean)
requires both the exact 119 UART bytes and a **last** event `0xf4 ← 16`
to release 42 and 255. Even the complete banner before OUT is insufficient.
`Finished.cuts` splits the execution at every earlier DONE step: release
fails and `Kept` still holds (wiped private bytes, inactive slots, intact
user tables and device-only agreement outside reserved memory).
[SerialCuts.every](../FormLang/Architecture/ServicePlatformSerialCuts.lean)
also covers stalls after a successful final dispatch, without assuming
eventual completion. Every reachable DONE prefix retains `Kept` and writes
a prefix of the wire. Release fails away from the OUT and HLT endpoints.

### How many UART samples suffice?

[ServicePlatformSerial.execute](../FormLang/Architecture/ServicePlatformSerial.lean)
chooses one launch with `k ≤ 829` from `Handoff`. For every scratch state,
`gf`, status stream, schedule, last batch, root and read limit:

```
AcceptedBy ram scratch gf lsr s last t limit ↔
  s.length = k + 49 ∧ 119 ≤ hits lsr limit
```

`AcceptedBy` asks whether **some** fuels make the projected runner succeed
within the limit. [SerialCount](../FormLang/Architecture/ServicePlatformSerialCount.lean)
counts THRE-ready samples at indices strictly below the limit. The consumed
count `j` ends at the 119th hit. Stalls may be arbitrarily long and no
later readiness is required. [SerialLate](../FormLang/Architecture/ServicePlatformSerialLate.lean)
shows the boundary: after `D` misses, 119 consecutive hits suffice at
`D + 119` reads, but 118 followed by silence never suffice. For a matching
schedule, `Serial.planned` equates the offline [plan](../FormLang/Architecture/ServicePlatformSerialPlan.lean)
with a successful run at the returned counts within the limit. This is
not an assembly timeout. A stalled device can leave the machine polling.

For specified fuels, `Serial.exact` requires the schedule length above
and `(60, n, 62, l, i)` with [SerialBudget.Costs](../FormLang/Architecture/ServicePlatformSerialBudget.lean).
If `a`, `b`, `d` are reads consumed by A, B and DONE respectively, then
`j = a + b + d`, `n = 715 + 3a`, `l = 716 + 3b` and `i = 173 + 3d`.
The projected subtotal through OUT is `k + 24460 + 3j`, at most
`25289 + 357B` under `Within B lsr`. It still excludes interrupt delivery,
both guards, switch glue and quota hooks.

[SerialSafety.safe](../FormLang/Architecture/ServicePlatformSerialSafety.lean)
ties success to the receipt, `Kept`, device-only replies and exactly `j`
polls in `j + 120` events. With other inputs fixed, agreement on samples
`0 ≤ q < j` [replays the same success](../FormLang/Architecture/ServicePlatformSerialTransfer.lean).
[SerialNoStale.future](../FormLang/Architecture/ServicePlatformSerialNoStale.lean)
rules out any other successful fuels, state or replies on that extension.
No agreement at index `j` or beyond is needed.

Given `Handoff` and a successful `ServicePlatformTerminalRun.run`,
[ServicePlatformRouteCharge.paths](../FormLang/Architecture/ServicePlatformRouteCharge.lean)
recovers both [Routed](../FormLang/Architecture/ServicePlatformRoute.lean)
traces and the DONE path from that same run. B starts polling at A's actual
read count.
The 28 instructions from CLD through the receipt
CALL deliver the guard state at `0x100383`. The [guard](../FormLang/Architecture/ServicePlatformRouteStep.lean)
uses that state rather than sampling a new frame. It executes 11 decoded instructions
to the formatter at `0x1003cc`, checking vector 129, status 1 and the value
range. The row retains the incoming branch state, including the loaded
result pointer and computed CF and ZF (both clear), rather than restoring
pre-guard flags. Operand reads use the aligned warm word view, not fresh
byte translations or page walks.

With a matching `ServicePlatformLaunch.Run`, `ServicePlatformRouteCharge.price`
adds the two guards without changing row fuels or the prior totals:
`subtotal k n l i = ServicePlatformFinal.total k n l + i + 2 * 11`
`= k + 24482 + 3j`, between `k + 24839` and `25311 + 3j` inclusive.
`charged` adds both 28-step entries. `setup` adds both 15-step return
classifiers and call setups, giving
`ServicePlatformRouteCharge.throughSetup k n l i = k + 24568 + 3j`. The original subtotal already includes both
reset bodies and their RETs. These are projected instruction counts, not
cycles, physical quota enforcement or a hardware release test.

### One normalized exit from CLD through reset RET

[ServicePlatformHandler.execute](../FormLang/Architecture/ServicePlatformHandler.lean)
requires both `Routed lsr m x t n i` and `ServicePlatformExitCuts.Input i m x (entry t) y`.
For one handler it proves a single run from `start x` to `returned t y`:
`count n = 28 + 11 + n + 15 + 11284`. After entry and guard, the `n`-step
receipt row returns to `0x100295`. The classifier and setup execute two
nested CALLs, saving `0x100307` then `0x100521`. Reset takes 11,283 steps
plus RET, preserving the row's read cursor and log.

`ServicePlatformHandler.cut` supplies a state for every prefix up to `count n`.
Another oracle reaches that state if it agrees below the prefix's read count.
The suffix reaches the same return state on the **original** oracle.
[ServicePlatformHandlerStop.exact](../FormLang/Architecture/ServicePlatformHandlerStop.lean)
makes this the unique fuel reaching `0x100521`. The next instruction is
outside the runner's model, not a hardware halt. The [step function](../FormLang/Architecture/ServicePlatformHandlerStep.lean)
uses a static delivery snapshot for non-reset caller code and a warm
supervisor view. Only reset fetches instructions from live current words.

The [staged witness](../scripts/proof-witness/Check.lean) uses `ServicePlatformRouteStep.handler`
in `checkExitRow` and `checkShutdownB` and checks saved registers, stack,
return PC, CR3 and DF. `checkResetCall` checks both jobs' nested frames.
Controls cover bad stack, CS, root, vector, status, range and instruction
bytes. The zero/zero pair reaches the formatter with CF clear and ZF set.

The continuation uses the first A-root case and identity `gf` for B delivery. Cold means cleared low-walk
accessed bits with stale TSS and changed saved state, not a cold boot.
`checkExitB`, `checkShutdownB` and
`checkDone` cover three continuations, not three hardware measurements:

| B path and UART readiness | A / B row steps | DONE including HLT | Total reads |
|---|---:|---:|---:|
| Warm, every read | 871 / 872 | 219 | 119 |
| Warm, every second read | 1027 / 1028 | 264 | 238 |
| Cold, every read | 871 / 872 | 219 | 119 |

### Paired settlement and dispatch through OUT

**Proof.** Unlike `FinalAccounts.close` above, which connects separate ABI
projections, [ServicePlatformPaid.first](../FormLang/Architecture/ServicePlatformPaid.lean)
threads the executing CPUs through both exits. It assumes `Handoff`, `Started`,
`Within B lsr`, `Console p j` and a schedule of length `k + 49`. In this warm
word model, `Complete.exact` accepts exactly the four fuels `(60, n, 62, l)`.
Here `n` and `l` count whole handlers through dispatch, not just serial rows.

In `Complete.chain`, each [Sent](../FormLang/Architecture/ServicePlatformSettleDispatch.lean)
continues past reset RET: 1024 SCAS iterations check the wiped words, then
[finish and stale reserve](../FormLang/Architecture/ServicePlatformSettlePair.lean)
both execute on the live ledger, returning 1 and 0 respectively. A's dispatch
selects B. `Selected` and `Entered` carry that state into B's restoration
and translated call without assuming a fresh ledger. B's dispatch selects
no job and supplies the CPU for [DONE](../FormLang/Architecture/ServicePlatformDone.lean).
`Complete.report` gives the wire and final OUT (`0xf4`, value 16), before HLT.

Replies and nonreserved bytes match the device-only run. Both private regions
are zero, both slots inactive and user tables intact. Both quota rows satisfy
`Held … 1 true` and `NoReplay`. [ServicePlatformPaidKeep.kept](../FormLang/Architecture/ServicePlatformPaidKeep.lean)
preserves these memory and quota properties at every successful DONE prefix
even with a different polling oracle. It does not require that oracle to progress.

[PaidSerial.execute](../FormLang/Architecture/ServicePlatformPaidSerial.lean)
removes the progress premise for bounded acceptance. One launch under
`Handoff` fixes `k ≤ 829` for all schedules and status streams. Acceptance
by the poll limit is equivalent to schedule length `k + 49` and at least
119 ready samples before that limit. For any successful run,
[PaidSafety.safe](../FormLang/Architecture/ServicePlatformPaidSafety.lean)
gives `n + l + i = 26858 + 3 * reads ≥ 27215`, counting only the two
normalized exit handlers and DONE through OUT. [PaidPrice.native](../FormLang/Architecture/ServicePlatformPaidPrice.lean)
counts 140 finish and 61 stale-reserve steps before their RETs. With both
RETs settlement costs 1,258 / 1,259 steps, dispatch 31 / 30, and each
handler 12,627 plus its own receipt row. This excludes boot, delivery,
yields, switching, guest execution and HLT.

**Two voluntary yields.** [ServicePlatformVoluntary.execute and `accepted`](../FormLang/Architecture/ServicePlatformVoluntary.lean)
start from complete live, warmed inputs at each voluntary interrupt, without
mid-path cache replacements. Exactly 80 instructions reach `0x100337`,
where the existing block model takes over for peer restore.
[VoluntaryTimeline.cut](../FormLang/Architecture/ServicePlatformVoluntaryTimeline.lean)
splits the run at any prefix: no UART reads accrue and only the full run
reaches that PC. [VoluntaryDma.passes and `exact_length`](../FormLang/Architecture/ServicePlatformVoluntaryDma.lean)
chain both restores and, under `Handoff` and `Started`, characterize DMA
success by schedule length `k + 49` and fuels `(80, 80, 60)`.
[PaidRun.run](../FormLang/Architecture/ServicePlatformPaidRun.lean) fixes both
yield fuels at 80 before the paid exits.
[VoluntaryCharge.price](../FormLang/Architecture/ServicePlatformVoluntaryCharge.lean)
adds exactly 160 to the handler + DONE subtotal: `27018 + 3 * reads ≥ 27375`.
Boot, delivery, switching (including restore), guest execution and HLT remain excluded.

[PaidLog.total](../FormLang/Architecture/ServicePlatformPaidLog.lean)
counts the polls, 119 wire writes and one debug OUT.
[PaidReply.native](../FormLang/Architecture/ServicePlatformPaidReply.lean)
binds the released answers to the original requests. Strict DONE prefixes
cannot release them, and [PaidCuts.every](../FormLang/Architecture/ServicePlatformPaidCuts.lean)
covers stalled prefixes even without eventual readiness.
[PaidDma.witness](../FormLang/Architecture/ServicePlatformPaidDma.lean)
constructs its handoff, changes exterior byte `0x800000` from zero to
`0xa5` and retains both `Held` and `NoReplay` results through OUT.

**Observed fixture.** In the [staged witness](../scripts/proof-witness/Check.lean),
only the cold, always-ready pair takes this path. From `0x100521`, `checkSettle`
observed 1258 / 1259 steps (A / B), then `checkRetire` observed 31 / 30 more
through dispatch. The fixture checks both quota rows after each dispatch and
passes the resulting CPUs to B and DONE. The witness matched the minimum
13,498 + 13,499 + 218 = 27,215 before adding yields. The paired witness
(`d0f05b1`) checks both 80-step paths and uses their outputs for restore.
These are modeled steps, not a
continuous physical execution or a timing guarantee.

### Live installation, synchronous stubs and four switches

**Installation.** Given `ServicePlatform.Handoff` and a `Ready` mode input,
[InstallMode.count](../FormLang/Architecture/ServicePlatformInstallMode.lean)
counts 15 successful opcode guards in the 57-byte mode projection. `truncated`
rejects 56 bytes. This is separate from the uninterrupted setup starting at
`0x100049`. [InstallBoot.setup](../FormLang/Architecture/ServicePlatformInstallBoot.lean)
runs five landing instructions (DS, ES and SS must be 16), seven task-register
setup instructions through LTR, then the gate writer on the patched RAM.

* [InstallCertificate.table](../FormLang/Architecture/ServicePlatformInstallCertificate.lean)
  ties the live IDTR, both service selectors, busy byte `0x8b`, task base
  `0x1010c0` and subsequent `issue` to one state. Starting at `0x10007d`
  with SP `0x10cf50`, the gate loop and LIDT reach `0x1000c9` **iff**
  the cut is 385 steps. [InstallFrame.other](../FormLang/Architecture/ServicePlatformInstallFrame.lean)
  preserves the **patched** input outside `[0x10cf48,0x10cf50)` and the
  low eight bytes of each 16-byte gate at `0x102000 + 16*v` for vectors
  0–32, 128 and 129. Untouched high halves rely on the handoff image.
* [InstallPorts.exact](../FormLang/Architecture/ServicePlatformInstallPorts.lean)
  consumes 77 bytes in 36 steps. The 17 UART, PIT and PIC setup writes
  are a separate log, not receipt bytes. One decoded CALL at `0x100116`
  stores `0x10011b` at `0x10cf48` and targets `0x10040d`.
* [ServicePlatformDma.startup](../FormLang/Architecture/ServicePlatformDmaLaunch.lean)
  runs setup at the supplied landing PC (default `0x100049`) and passes
  its returned PC, CPU and byte RAM to `run`. `InstallBoot.ready` and
  `ServicePlatformDma.prepared` prove agreement with `input ram` and
  `seed ram` at the default entry, not a replacement launch. Device batches
  start at the CALL target, one per instruction plus a final batch at the cut.
  `InstallBoot.words` uses handoff words, executed SP and return address on
  a prepared, warmed abstract machine. This is not continuous hardware
  execution, cache initialization or a proof against interruptions during setup.

**Synchronous delivery.** [NormalizeWitness.yield_at and exit_at](../FormLang/Architecture/ServicePlatformNormalizeWitness.lean)
recover the actual event from successful `runAt` and `deliverAt` respectively.
After modeled hardware delivery the job's walk gathers the following windows:

| Event | Selected PC | Bytes | Exact software cut |
| --- | --- | --- | --- |
| Two-byte INT 128 | `0x100229` | `6a 00 68 80 00 00 00 eb 07` | PUSH 0, PUSH 128, JMP (3) |
| INT 129, saved IP `0x200044` | `0x100232` | `6a 00 68 81 00 00 00 fc` | PUSH 0, PUSH 129 (2), CLD checked but not executed |

`execute` rejects every other fuel. Each successful inner `run` prefix
reaches `0x100239` iff complete, preserves source GPRs and gate-transformed
flags, and agrees with **post-walk** RAM outside `[8*rsp0-56,8*rsp0-40)`.
This frame excludes both software slots and does not undo hardware stores.

**Switch subtotal.** [SwitchChain.safe](../FormLang/Architecture/ServicePlatformSwitchChain.lean)
requires the handoff, `ServicePlatformLaunch.Run` and successful
`ServicePlatformPaidTerminal.run`. Its `Flow` links the startup return to A,
then the two INT 128 handlers to B and A, then A's paid INT 129 handler to B.
The four switch/IRET paths add `30 + 28*3` to the two yields and paid tail:
`30 + 28*3 + (80 + 80 + n + l + i) = 27132 + 3*u.reads ≥ 27489`.
This excludes everything through the startup RET, delivery, guest work and
HLT. It is neither a launch price nor a hardware time bound.

**Fixture, not a universal claim.** The [paired check](../scripts/proof-witness/Check.lean)
(`a4706f6`) exercises the live launch, all 35 gates, both normalization
windows and mutations. It does not qualify a physical platform for release.

### Separate loader and interrupt projections

`ServiceLoaderTrace.Entries.quota` preserves the launched ledger through both
yields. `ServiceAccounts.close` starts retirement from guest A's entry ledger,
not a fresh initialization. Table indexing, translation-only cache preparation
and the retirement ABI are [explicit projections](SERVICE-PLATFORM.md#proved-conditional-on-the-models).

The successful path excludes asynchronous interruptions. `ServiceInterrupts`
separately proves timer and ordinary fault cases from normalized non-nested
entry, with identity translations, a returning trace effect where needed,
and live, bounded quota state for retirement. Malformed reports and failed
guards have distinct rejection proofs. `X64StagedRun.supervisor` checks
linked blocks and static fetch walks on both roots, not cache coherence or
continuous instruction delivery. The ledger and register/cache projections
remain separate from a whole-machine execution.

## Steps toward a standalone service

The gate also audits the following interfaces. They are not yet one persistent x86 loop:

* `ServiceLoader.staged_restore` copies the checked ELF segments over arbitrary
  RAM and derives either initial restore and the first INT 128 fetch. This
  models the loader's effect, not firmware or mode-switch execution.
* `ServicePreempt.Timers.bounded` reaches a nonresumable decision within twice
  the initial budget in a sufficiently long normalized timer history. The
  model requires budget and quota preservation, not a wall-clock deadline.
* `ServiceReuse.no_stale` proves identical private bytes across different
  completed histories after bounded restaging. It does not execute an allocator.
* `KServiceSession` connects canonical wire decoding (at most 268 bytes for
  accepted packets), compiled Form calls and the account ledger. Malformed
  packets leave the bank unchanged. The caller still supplies authenticated
  ownership, private staging, retained state and owner-only response routing.
  Empty calls consume an epoch but no byte fuel. This is not a rate limiter.
* `KServicePrefix` splits a session at any frame boundary and proves replay
  rejection across intervening traffic, including malformed frames, as long
  as the bank is retained. It does not protect against snapshot rollback.
* `KServiceAdmission` bounds a window of attempts independently of byte fuel.
  Each admitted frame costs one global and one owner slot before decoding,
  including malformed frames. Chunking preserves the result. The first
  exhausted owner blocks the suffix, so fairness, physical buffer limits,
  credit renewal and integration into the boot image remain open.
* `KServicePump.poll` takes one frame on channel 0 or 1. `none` means leave
  it pending, not rejection. On `some (reply, state)` retain the state before
  delivering the reply on the original channel. Only seven counters persist:
  global slots, two owner slot counts, two epochs and two fuel balances.
  Starting in range, each stays representable in 64 bits. `drive` matches
  the admission prefix, remaining credits and compiled-call relation.
  `scripts/proof-witness/Pump.lean` exercises both channels in one Lean run,
  including invalid code followed by reuse. This is not linked device I/O,
  a physical layout proof, or a guest boot. The caller still owns routing,
  trusted channel selection, exclusive state access and response delivery.
* `KServiceArbiter.tick` chooses between **separate** input mailboxes before
  calling `poll`. With two global slots left, a continuously pending eligible
  packet is selected within two ticks even if the peer immediately refills.
  This adds one retained priority bit. It cannot unblock a shared FIFO or
  guarantee an interrupt, a device transfer, or a deadline in real time.
* `KServiceABI.advance` carries seven unsigned 64-bit values and the priority
  bit across deliveries. A producer reports overflow instead of truncating to
  268 bytes. Overflow spends a slot but leaves the account bank unchanged.
  Reply bytes are (tag, value): 0 rejected, 1 cancelled, 2 invalid, 3 result.
  Only results may carry a nonzero value. The channel is separate. The proof
  covers logical words and completed deliveries, not a C struct, atomic
  device transactions or resistance to rollback of the retained state.
* `KServiceMailbox` gives each trusted channel an empty, pending or ready
  slot. A ready reply stays readable until a matching release. Its ticket is
  the remaining channel credit count, so a delayed release cannot erase a
  newer reply within one uptime without replenishment. It is not a secret.
  Only the channel owner may release its slot. The proof assumes serialized
  events and atomic publication of the selected slot and controller words.
  It does not cover torn writes, resets, host crashes or physical erasure.

* `ServiceLoaderTrace.staged_execute` threads actual segment-loaded RAM
  through both modeled yields and terminal lanes. `staged_result` gives the
  same contract, including the guest cost bound, for any such linked pair.
  `staged_from` accepts the ready state and retained frames from startup.
  These results do not execute firmware, setup, cache changes, instruction
  fetches or console hardware continuously.
* `ServiceTimerChain` links timer frames, handler and wrapper dispatch to
  normalized histories. With three credits each, the conditional retirement
  bounds are five and six calls. Interrupt delivery and protected intermission
  and hook frames are premises, not consequences.
* `ServiceReuseChain.loaded` threads retired RAM through finite warm pairs.
  All 1,024 private words per lane are covered. Checked, padded inputs and
  trusted record refresh are required. Supervisor scratch is not scrubbed by
  this theorem.
* `KServiceMailboxProgress`, `KServiceMailboxPrivacy` and
  `KServiceMailboxBounds` cover interleaved offers, polls and releases.
  An eligible pending input commits within two supplied polls with two global
  credits. A committed frame costs a global and an owner slot even on rejection.
  Committed bytes are bounded by 268 times the global debit, not total I/O.
  Privacy compares identical ordered owner commits, not identical offers.
* `KServiceSlotLayout` and `KServiceSlotPublish` fix 271 bytes per slot,
  with a stable ready image and zero padding. Matching release clears the
  logical image. `KServiceFraming` bounds the outer stream frame to 270 bytes
  including its little-endian length. Oversize is terminal after the header.

* `KServiceWindow` composes buffered packets for a single trusted peer.
  With sufficient credits and at most 256 initial owner slots, a completed
  window exists and its replies and final words are unique. Every such
  window refines `KServiceSession.Run` and splits at each acknowledged
  boundary without reinitializing the bank. The six-slot pilot consumes
  both credits and transfers at most 1,649 bytes including the greeting,
  excluding diagnostics. Equality requires six 268-byte packets. This
  counts data bytes, not status polls, retries or elapsed time.

For the separate executable checks see the [mailbox pilot](SERVICE-PILOT.md).
The proof gate includes theorems about the pilot's entry and mode-switch operands, saved frame, restore
slice, TSS handoff, IDT selection, trap frames, handler decisions, terminal guards, diagnostic polling and exit status, memory and GPR erasure, reset and caller return on the suspended supervisor stack, initialization port writes, procedure bytes and
successful user page walks. Only the separate
boot test checks those predicates on a freshly linked pilot. This does not
verify the C compiler, the complete assembly, or continuous guest execution.

**Scope of the pilot checks:**

* `ServicePilotLoopTargets` executes two decoded regions of the embedded
  pilot. The 392-step interrupt-table setup starts at VA 0x100053. It includes
  the TSS patch and bounds all 35 gate calls, including their return slot.
  The controller head starts at 0x11d000 and bounds both forward REP store
  loops. Both preserve the two user descriptors and GDTR word. These are
  projected instruction steps, not cycle counts, successful interrupt delivery,
  or a proof that the firmware reaches these entry points.
* `ServicePilotTrapLink.call_readback` checks the modeled store at user
  0x204ff8, its cold translation to 0x108ff8, the cached load and return word
  0x200005. This four-operation projection omits the intervening guest body.
  The table view carries A/D changes back to aligned raw table words only.
* **Startup.** `ServicePilotInitialArena.boot` starts from the embedded ELF
  loaded over arbitrary RAM, with trusted vector 129 selection and modeled
  supervisor translation fills. The first reset clears A's arena in 11,283
  steps with RET still pending. Firmware and the vector 6 and 32 probes are
  outside this history. `ServicePilotStart.routing` takes C returns as inputs:
  serial entry requires boot = 1 and four calls. Success also needs serial = 1.
* **One load.** `ServicePilotBootWindow.prefix_run` threads the raw machine
  through four embedded calls and any finite serial mailbox event trace.
  Only the account is fresh. `ServicePilotBootWindow.execute` specializes
  this to six acknowledged packets. The history covers up to ten calls and
  772 code bytes in total. The 198,233-step bound covers guest code and resets
  (including the initial wipe), not supervisor glue, polling or time. The
  schedule supplies placement and scratch state, not answers. Calls assume
  uninterrupted execution, stable TSS and successful INT 129 delivery.
* **Live guest.** `ServicePilotInvokeSafety.at_call` selects any invocation
  in that history. Each returns the engine answer and clears A's arena,
  saved frame and live token. From just after CALL through the pending RET,
  `ServicePilotLiveDecode.every_prefix` decodes the next instruction from
  live bytes. `ServicePilotOneLoad.Decoded` relates translated fetch queries
  to the same ELF without interleaving fetch effects. For each attempted
  data or stack access, `ServicePilotInvokeSafety.Boundary.access` proves
  alignment and translation of all eight bytes into A, not B. Loads read
  staged bytes, POPs recover saved registers and RET targets the INT 129 site.
* **Alternative first tick.** At any such boundary, given raised, unshadowed
  IRQ0, stable tables and modeled gate delivery without competing events,
  `ServicePilotPrefixTimer.first_tick` selects dispatch with EOI intent and
  two ticks left. It does not prove interrupt arrival, EOI, dispatch or resume.
* **Charged history.** Unlike the uninterrupted window above,
  `ServicePilotProbeBoot.execute` threads the loaded reset and both probes
  (vectors 6 and 32) into ordinary calls with per-call timer plans.
  `ServicePilotTickSelect.body_at_call` selects an occurrence in that body.
  With bounded readiness, `ServicePilotProbeSession.twenty_two` attains
  the 22 continuing dispatch limit (two probes plus two per call) with
  status 16 and a ten-call receipt. The 221,265 plus spinner jumps bound
  counts guest work, resets, marker stores and continuing dispatch slices,
  not handler overhead, controller work, I/O, terminal cleanup or time.
* **Arbitrary serial input.** `ServicePilotProbeStream.execute` combines
  that startup with arbitrary status and receive streams, including errors
  before malformed bytes. `Result.events` fixes charges from actual RX,
  `Result.reply` binds exchange TX to the same committed log, and
  `Result.terminal` applies the scan to the charged return. `finite_iff`
  distinguishes a real failed receive from an undersupplied input buffer.
  The sharp 1,626-byte input bound is not the 1,649 RX+TX attempt bound.
  This assumes completing I/O and the pilot projections, not C refinement.
* **Alternative fault.** `ServicePilotFaultWindow.at_call` covers every
  charged cut of the selected call. `ServicePilotFaultWindow.guard_fetch`
  substitutes a denied guard fetch for the pending instruction, not a fault
  in the normal trace. Assume hardware delivers vector 14 with the supplied
  error word and the terminal assumptions below hold. No reply or reset
  follows for that call. For two refusals sharing the user text page, UART
  status stream and starting read index, `ServicePilotFaultIsolation.agree`
  gives equal tenant-reachable bytes, register words, read counts and emitted
  diagnostics, both at status 17. See the [pilot walkthrough](SERVICE-PILOT.md).
* **Terminal.** `ServicePilotFinalScan.terminal` models wiping and scanning
  two ranges, then executes the register tail. It assumes intact control flow,
  successful forward string operations on identity-mapped RAM and completing
  I/O. `ServicePilotReceiptHeader.receipt` equates pre-OUT status 16 with
  the full 32-byte success diagnostic, not physical erasure or host delivery.
* **Successful capture.** Under `ServicePilotWirePoll.Within` (each direction
  ready within 1,000,000 error-free reads from every index),
  `ServicePilotSession.execute` handles six frames with matching peer echoes
  on one status stream. `ServicePilotCapture.check_iff` equates acceptance
  with matching the modeled status-16 output and exact unread input suffix.
  Output is `MAIL\n`, six three-byte replies, then the 16-digit hexadecimal
  call count and ` FORM BOOT DONE\n`. Only invalid bytecode and result replies
  add to the four embedded calls. A seventh frame stays unread.
* The audit includes counterexamples, not just positive results. Exact table
  preservation is false (`adKeep_false`). Raw byte addresses cannot be
  treated as table-cell indices (`src_not_ready`). Do not use the obsolete
  `entryB_load_src` or a nonempty `entryB_load_masked` as execution evidence.
  The corrected `entryB_load_run` computes the guest memory but explicitly
  runs `yieldTail`. It does not establish that the handler selects that branch.
  The mailbox fixture uses A for both channels. Its ordinary guest returns via
  INT 129, which retires the call or fails the trace check, not INT 128 (yield).

See the [standalone boundary](STANDALONE-BOUNDARY.md) for the actual boot-only
image, offline regression and remaining host responsibilities.

## What must pass

Authenticated ingress holds the lane lock while launching. It requires
`--service-wire`; standalone `--wire` is a diagnostic for arbitrary gas.
`ServiceCapstone.check` checks both three-tick budget words, guest B's
sentinel (zero, one decrement, one fuel), the linked shim, service image,
receipt slice, layouts, and both input records. The length must be ≤256,
gas must equal length, and each live payload word must fit in one byte. The
external envelope digest still matters. In particular the formal gate does
not replace loader-envelope verification or authenticate the caller.

| Obligation | Evidence | Scope or assumption |
|---|---|---|
| Reconstruct inputs and enforce exact output | `ServiceCertificate.inputs`, `release_iff`, `ServicePolicy.admission_iff`, `ServiceCapstone.proof` | Status 33, exact 119-byte UART transcript under the modeled terminal order. Successful output only. |
| Error paths | `BootFaultPolicy.checked_host_iff`, `malformed_exit`, `short_or_extra`, `reversed`, `fault_as_invalid` | Completed reporting events. Fault/invalid equivalence is intentional. No delivery guarantee. |
| Memory safety | `ServiceBounds.load`, `Guest.Access.no_store`, `ServiceCertificate.certificate` | Every yielded or ordinary low guest body load: result, translation, all eight bytes in the request. Not every supervisor or loader instruction. |
| Switch and preemption | `BootPauseChain.Chain.refines`, `BootResumeMemory.Rounds.safe`, `ServiceBounds.peer_rounds` | First job: linked timer chain. Both jobs: live-register, flag and payload contract. Supported peer actions, cache policy and translations, not arbitrary cross-core activity. |
| Quota | `ServicePolicy.quotas`, `ServiceBounds.conservation`, `Quota.Low.reserve_dispatch` | Either retirement order; row and saved-word preservation between calls. Protected ABI setup, identity hits, serialized dispatch. |
| Erasure | `Scrub.Low.erase_witness`, `both_cleared`, `ServiceCertificate.erase` | Constructed warm callers in either order, arbitrary dirty pages. 2 × 1024 words. First job cleared across the switch. No physical erasure of unrelated copies. |
| No resurrection and bounded calls | `BootIRQBudget.Trace.no_retry`, `retirement`, `ServiceCapstone.progress` | Preserved budget ledger, normalized incoming frames, at most two continuing yields, sufficient dispatch fuel. No assumption that wall time is bounded by guest instructions. |
| Isolation | `ServiceIsolation.same`, `ServiceCapstone.observer` | Same own request implies same returned body result and own instruction count across different peers. The host observer sees only its own successful receipt. No global time or termination equivalence. |

## Linked execution evidence

`ServiceHistory.actual` derives row ownership and silence of continuing calls
from the IRQ budget history and the loaded job metadata. `BootTraceSample`
relates the sampled fields to physical operands after the save and CALL.
`ServiceHistory.accepted_finished` shows that the expected terminal transcript
requires both retirements. A final timer emits no row, so `timer_refused`
rejects it, even when an ordinary invalid opcode would have been accepted.

`ServiceHandoff.reports` derives the accepted wire from two completed, ordered
user paths and an IRQ history. `Published` relates the two physical result
words to the memory after the exit stores, not to assumed correct answers.
`reaches_exit` constructs the path up to INT 129 and proves preservation of
the peer pages. Still required: post-yield entry conditions, uninterrupted
execution to INT on these paths, interrupt construction and preservation of
the two words and metadata. `ServiceExitGate.delivered` discharges the saved
vector and both word equalities through the linked TSS and INT 129 gate for
either tenant when the incoming supervisor projection shares all physical
memory with the state after the two exit stores. The switch must supply the
validated supervisor translation context, metadata and user CS. No theorem
here establishes these premises through every possible boot interruption.

`ServiceRetirement.warm` constructs a post-yield entry and an exit for
either job from the admitted image, an exit-byte check and the supplied
trap inputs. It ties the return to the actual stack bytes and executable
continuation rather than using an independent RET witness. `ordered_iff`
uses two such exit paths at distinct indices of the **same** normalized
IRQ history. Both jobs retire and the stream equals the expected transcript
if and only if A retired first. A timer retiring a job and a reversed pair
are availability failures, not evidence of isolation of completion time.
The two warm witnesses do not by themselves construct a shared history.
`BootSerialAccess.nested` covers 24 bytes of nested diagnostic CALL slots
below the saved frame under stack-preserving intervening operations. It is
not a proof of nested interrupt handling or UART readiness.

`ServiceContinuity.construct` gives a warm-path witness in this order: A's
user call and exit, reset A, B's user call and exit starting from the **entire**
post-reset memory map, then reset B. `after_reset` proves the second entry's
259 input words and four metadata words remain intact. `peer_preserved` and
`cleared` protect A's zeros through B's exit and both private regions at the
end. `result` relates those same two exit samples to the admitted wire.
Each reset projection installs six A/D-marked table words and assumes cached
translations, and the post-yield jobs run uninterrupted. No instruction path
through intervening supervisor glue or firmware has been substituted for
these explicit boundary constructions. This is not a proof of live scheduling.

The audit also covers `Guest.ShimAccess`, `Dispatch.Access` and
`BootIRQAccess`: user header loads, CALL, dispatcher setup, wrapper and
selected timer/control operands, with each theorem's own entry conditions.
The audit includes both `BootPeerPause.admitted_pause` and A's linked timer
chain, normalized stack slot bounds in `BootStackSafety`, and every reached
quota and reset operand in `Quota.Access` and `Scrub.Low.Access`. These
are instruction-level properties under their explicit hot translation and
entry assumptions. They do not certify arbitrary nested interrupts, all
supervisor instructions, or live instruction fetch on real silicon.

## What the language proves about cost

`ServiceCapstone.progress` derives initial dispatcher state from the same
image and gives at most eight dispatcher calls and 47,172 counted x86
instructions **for the listed segments only**: two guest bodies (≤24,535
with the sentinel), two warm reset calls to RET (22,566), and dispatcher
bodies (≤71). `ServiceHistory.envelope` adds up to 1,312 instructions for
eight quota calls (six successful and two stale probes), giving **48,484**
for the expanded set of slices under the same scheduling constraints and
quota ABI premises. Neither bound includes boot, entry/return glue, traps,
serial polling, host work and elapsed time. The runs are separate witnesses,
not one time-stamped or continuously decoded boot. This is not a CPU SLA.

For an expanded bitset of length `n < 256`, `p` set bits:

| Candidate | Modeled x86 instructions, excluding RET | Tradeoff |
|---|---:|---|
| Current general guest, bitset input | `7 + 21n + 17p` | `Guest.Low.bitset_price` and `ServiceIsolation.counted` |
| `BitsetPlan.count` | `4 + 12n` | Only admitted 0/1 words with full gas and zero initial accumulator; not a general VM. |
| Current 1024-word scrub body | 11,270 | 100 bytes with wrapper |
| `KScrub.Plans.paired 512` | 7,174 | 117 bytes with wrapper; staged fixed length |

The bitset improvement saves `3 + 9n + 17p` instructions on represented
inputs. Both read `n` words. `KBitset.Query.lower_bound` proves every correct
deterministic adaptive query tree must inspect at least `n` words in this
representation; it does not cover packed bytes, caches, SIMD or a richer
oracle. The scrub alternative trades 17 bytes for 4096 fewer instructions
per 1024-word body. It is **unsafe as a general replacement**: service setup
also calls the original scrubber for just 14 words. Neither specialization
changes the deployed image, and neither proves global performance optimality.

`ServiceIsolation.count_discloses` is an explicit counterexample to treating
instruction counts as secret-independent. Given public length, subtract
`7 + 21n` and divide by 17 to recover the population. The specialized body
removes this particular dependency. That proves nothing about cache timing,
branch prediction, scheduling, power, or speculative observations.

## Before hardware qualification

- [ ] Derive a single execution from loader and firmware state through every
  fetched entry, fault, timer, resume and terminal path to the actual host
  bytes. Replace warm-entry and separately constructed segment handoffs.
- [ ] Prove both directions of the handler/memory interface for both jobs,
  including live page walks, all stack accesses and arbitrary allowed faults.
- [ ] Relate the actual authenticated wrapper, crash recovery and timeout
  behavior to the formal observation boundary, including rejection and no
  response. Test the trusted implementation independently.
- [ ] Close the timing and shared-resource threat model or explicitly rule
  those observations out of an independently reviewed release policy.
- [ ] Prove code generation, invocation preconditions and whole-artifact
  resource accounting before promoting a specialized candidate; re-pin only
  after review. Apply the broader [completion checklist](COMPLETION.md).
- [ ] Only then qualify whole-service performance, hardware, update/rollback, availability
  and deployment against [the release criteria](RUNTIME-RELEASE.md).
