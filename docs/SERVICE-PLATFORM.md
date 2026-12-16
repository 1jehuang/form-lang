# Paired SERVICE: x86 platform contract and evidence

**Physical deployment is blocked.** `service-xps388h-v1` is a development
check for one [freestanding paired image](STANDALONE-BOUNDARY.md). Even a
successful evidence run returns `ready: false`. There is no approval input,
firmware installer or physical boot path.

## Reproduce

From a trusted, stable checkout with Python 3:

```sh
python3 -B scripts/check-service-platform.py              # offline JSON, always exits 1
python3 -B scripts/check-service-platform.py --self-test  # offline controls, 0 on pass

# Only on the pinned Linux machine, with the Lean toolchain on PATH.
# If the unpatched template is absent, scripts/serverless.sh builds and tests it.
python3 -B scripts/check-service-platform.py --inventory
python3 -B scripts/check-service-platform.py --exercise > evidence.json
```

* The default report lists source digests and eight blockers. Each source
  observation is suppressed if its file is missing or changed. No host probe,
  Lean, generated code, guest or benchmark runs in this mode. The
  [normal proof gate](SERVICE-PROOFS.md) includes the offline self-test, which
  checks all pins, synthetic inventory drift, the original sample medians,
  malformed batches and the exact pass/fail boundary for both bodies.
* `--inventory` additionally compares live system reports and the existing
  `.lake/serverless/paired.elf` to the [reference](../config/service-platform-v1.json).
  It stages both fixed slots in memory and checks the staged hash. A mismatch,
  unavailable report or changed source fails the check. It does not boot a VM.
  `inventory.mismatches` maps each changed field to its expected and observed
  values. A discrepancy at preflight stops before builds, boots or timing.
* `--exercise` requires that match, runs the file-specific proof gate, builds
  `formcheck`, compares all 16 CPUs' cache reports and required flags to
  `Hardware.Xps388H`, boots both guests below, runs three native samples, then
  checks the inventory, source pins, checker and images again. Host drift at
  postflight adds `inventory_after` and fails the exercise. Diagnostics go
  to stderr. Live modes exit 0 only on `evidence_passed: true`. Review the
  output, including raw timings, rather than treating it as a certificate.
  The exercise requires working KVM, QEMU, GNU binutils, GCC, `prlimit`,
  procfs, sysfs, readable EFI variables and a writable private scratch area.
  It does not change CPU policy, firmware, boot variables or IOMMU settings.

## Reference and objective

The objective is correct results, retirement and isolation of a **pair** under
explicit machine preconditions. The linked case is A = increment 41, B =
decrement 0, gas 1 each. B is the ingress sentinel, not a second independent
public client. Only the two-slot dispatcher and fixed staged case are claimed
here. More general [Form lifecycle proofs](ARCHITECTURE-COVERAGE.md#native-service-lifecycle)
do not turn the binary into an arbitrary-tenant scheduler.

The observed reference is a Dell XPS 14 DA14260, board 0W09YJ A01, BIOS 1.8.2,
Intel Core Ultra X9 388H family/model/stepping 6/204/2, microcode `0x11d`.
Linux reported 16 processors, `SecureBoot=0` and `SetupMode=0`, three IOMMU
units and 28 PCI devices in 21 groups. The fingerprint covers PCI addresses,
class, vendor, device, revision and sorted group members, not serial numbers
or ephemeral group IDs. The profile pins the kernel, compiler, QEMU and CPU 0
frequency policy too. **Do not disable protections to reproduce the profile.**
A different profile needs review. These observations are not attestation,
proof of effective DMA permissions, or evidence that other cores are idle.

The contract uses Intel SDM revision 093 volumes 2 and 3A for the selected
instructions and mode transition, GNU Multiboot 0.6.96 sections 3.1 and 3.2
for header and handoff, and TI PC16550D SNLS378C for the modeled LSR/THR
interface. The precise restrictions are the Lean premises below. These
references do not assert implementation fidelity or that the XPS provides
that particular UART, legacy timer routing or a debug exit device.

## Proved, conditional on the models

Start at [ServicePlatformOnline.execute](../FormLang/Architecture/ServicePlatformOnline.lean).
The inputs are a candidate unpatched file, the initial state and device choices,
and a single instruction budget. No handoff equality, successful launch,
intermediate CPU state, poll plan, wire or guest result is assumed. The runner
accepts **exactly** the embedded template with admitted protected-mode entry,
a 782-entry startup schedule and at least 119 ready samples within
`(fuel - 28529) / 3` polls, using natural-number arithmetic. It checks the full
file before filling the two fixed request slots, including bytes it overwrites.
The resulting host check accepts only the actual 119-byte UART output and
status 33, returning 42 and 255. This is one executable chain of the modeled
stages, not a proof of file provenance or physical x86 execution.

[Boot.complete](../FormLang/Architecture/ServicePlatformBoot.lean) uses the same
returned state and device replies. It charges 449 instructions through the
startup CALL, 782 for startup, 114 for four switches, and 162 and 164 for
the two user paths including voluntary handlers and interrupt stubs. Adding
the two paid exit handlers and DONE gives **28,529 + 3 × j** through the
debug OUT, where `j` is the first prefix length reaching 119 ready hits.
The minimum is **28,886**. The evaluator stops on the first matching OUT.
Less fuel refuses and adding fuel changes only the unused count. The proof
relates this evaluator to the [poll-limited specification](../FormLang/Architecture/ServicePlatformTemplateRun.lean).
No progress after the last hit is required. The
charge excludes file loading, DMA, privilege transitions, projection changes
and a possible following HLT. It is not a cycle or deadline bound.

The narrower [ServicePlatformConsole.all_runs](../FormLang/Architecture/ServicePlatformConsole.lean)
starts from a handoff rather than the original template.
Fix a bounded-ready UART stream. For **each** allowed post-DMA handoff and
entry state, startup returns a supervisor state and instruction count. The
theorem constructs a loaded pair and covers **every** completed voluntary
pair linked to that returned state with the same gate flag transform. All
have the same results, private-memory clearing, queue and read count. The
UART read count is chosen before the incoming RAM, scratch state, flag
transform or retirement hook. `execute` remains the single-witness API.

The quantified [pair](../FormLang/Architecture/ServiceRun.lean) includes
linked guest paths, completed bounded serial rows, resets and dispatches.
This is **not** a proof that every physical execution reaches that boundary,
or one continuous instruction trace through reset, firmware and interrupts.

1. [ServiceDma](../FormLang/Hardware/ServiceDma.lean) models a finite sequential
   list of effective requester translations with no bypass, including reads.
   Every accepted operation excludes protected bytes in both directions.
   With the same requests and environments, memories equal outside the
   protected region give identical replies and remain equal outside it.
   `write_exclusion_insufficient` exhibits disclosure despite empty write
   ownership. The handoff covers the interval from ordered loading until
   entry. The startup interleaver below adds specific batch boundaries, not
   arbitrary device interference throughout execution.
2. [ServicePlatform](../FormLang/Architecture/ServicePlatform.lean) starts with
   arbitrary initial RAM, applies the four staged `PT_LOAD` spans, and admits
   that traffic protecting `[0x100000,0x800000)`. Reapplying the loader is
   the identity on surviving memory, without assuming zero-filled holes.
   `isolated` covers either tenant from the specified cold CPL3 state after
   any translation-only history, including cache hits, faults and A/D updates.
   A successful modeled read/write translation below `KBASE` cannot name a
   peer-private byte. This is not a theorem about every physical access.
3. [ServiceModeSwitch](../FormLang/Architecture/ServiceModeSwitch.lean) checks
   the first 57 bytes at `0x100010` through the far jump. Assume flat 32-bit
   protected CPL0 entry with paging off, legal control/MSR operations,
   PAE, long mode and NX support, successful stable fetch and descriptor
   accesses, and no intervening event. The projection computes IF/DF clear,
   CR4 = 32, CR3 = `0x103000`, LME/NXE in the EFER write, PG/WP/TS in CR0,
   and transfer to `8:0x100049`. `ServicePlatform.enter` checks the actual
   descriptor words, target mapping and its first four bytes. Neither the
   identity of the loader nor the legality of every hardware transition is proved.

   [ServicePlatformSnapshot](../FormLang/Architecture/ServicePlatformSnapshot.lean)
   reads the four installed spans back from this post-traffic RAM. The paired
   checks and both job roots hold for **any** padding in the missing file
   headers and holes. [ServicePlatformFetch.coverage](../FormLang/Architecture/ServicePlatformFetch.lean)
   threads the accessed-bit changes of any finite sequence of low (below
   2 MiB) byte walks through either root. At the next low supervisor text or
   serial byte the physical byte still agrees with the decoder input, with
   identity translation and supervisor-only fetch permission. This sequence
   models walks, not intervening stores or instruction execution.

   [ServicePlatformSetup](../FormLang/Architecture/ServicePlatformSetup.lean)
   checks the 15-byte landing, task and gate selection, all 17 UART/PIT/PIC
   output writes, and the forward CALL to `0x10040d`. In the prepared supervisor
   state [the push](../FormLang/Architecture/ServicePlatformCall.lean) saves
   `0x10011b` while retaining both restore frames. For either job the projected
   TSS stack write and readback give the same timer, yield and exit gate
   behavior as the staged image. Both yield gates, all four restores and the
   second shim fetch use the snapshot on the same pair.

   [ServicePlatformLaunch.uniform](../FormLang/Architecture/ServicePlatformLaunch.lean)
   starts from that CALL. It gives one returned state and step count for all
   snapshot padding and logical scratch assignments. The 254-byte startup
   wrapper links five calls. On the same modeled machine the reset clears
   14 ledger words, then each job reserves and dispatches using gas 1 from
   loaded RAM. `continues` proves that both gas checks and all four result
   checks take the success path. Both reservations hold 2, both restore
   frames survive, and the outer return selects `0x10011b` with RSP `0x10cf50`.
   `Run.reset_prefix` and `ServicePlatformInitLane.Decision.attempt` bound
   intermediate execution and data accesses, not just final states.

   [ServicePlatformRun.Started.instructions](../FormLang/Architecture/ServicePlatformRun.lean)
   uses that same launch. At every prefix of reset and the four quota calls,
   including a pending RET, [Covered.at_cut](../FormLang/Architecture/ServicePlatformInitPrefix.lean)
   reads the next instruction from the current machine's memory at its byte
   PC. The decoder gets the same instruction and length for any trailing
   bytes. When there is a successor, its byte PC agrees with the modeled
   step. The remaining steps reach the original pre-RET state.

   [Started.connected](../FormLang/Architecture/ServicePlatformRun.lean)
   executes the wrapper too. From the warmed entry at `0x10040d`, each
   [step](../FormLang/Architecture/ServicePlatformStep.lean) reads the current
   machine at the byte PC. It decodes a 15-byte window, then executes one
   caller or lowered instruction. The path includes both sides of all five
   calls, the six successful checks and the outer RET. For every possible
   trace prefix, [Connected.cut](../FormLang/Architecture/ServicePlatformStepLaunch.lean)
   proves the remaining path to the **same** state at `0x10011b`. That PC
   ends this slice. The first user return below starts at that exact boundary.

   The 254-byte wrapper survives these stores. The saved reservation bytes
   at `0x101000` and `0x101008` [change from 0 to 2](../FormLang/Architecture/ServicePlatformInitSlots.lean),
   so the loaded image as a whole is **not** immutable. Starting at each
   snapshot, [byte walks](../FormLang/Architecture/ServicePlatformInitFetch.lean)
   through either root still read the staged bytes in `[0x100000,0x100db4)`,
   `[0x117000,0x117c39)` and `[0x101010,0x10106b)` after any finite history
   of low walks. These are supervisor-only fetches in the model.

   [StepWalk.follow](../FormLang/Architecture/ServicePlatformStepWalk.lean)
   also carries an auxiliary byte memory across the entire startup. Pick
   either root per instruction. Each decoder window comes from 15 ordered
   byte walks. Each walk updates the memory for the next, then the machine's
   changed data bytes are applied without rolling back the accessed bits.
   `Connected.walk_iff` characterizes every prefix by the same machine trace
   plus the exact page-table marks. `Connected.length_iff` proves success
   exactly up to the return, and `Connected.finish` checks both updated
   reservation bytes on this memory. These choices are not physical CR3
   switches. Data operands still use the word machine, not this byte view.

   [UserWalk.project](../FormLang/Architecture/ServicePlatformUserWalk.lean)
   runs this same interpreter on handoff bytes after the projected
   [IDT stores](../FormLang/Architecture/ServicePlatformIntDescriptor.lean)
   and the CALL store at `0x10cf48`. Setup writes only the low eight bytes
   of each installed gate (vectors 0 through 32, 128 and 129). The upper
   halves come from RAM. No tables are rebuilt at return.
   At every prefix both tenants' [4,096 entries](../FormLang/Architecture/ServicePlatformUserTables.lean)
   in total still match the checked layout modulo accessed and dirty bits.
   The projected word machine uses indexed table cells for data accesses.
   The separate fetch memory keeps its tables at physical byte offsets.

   [ServicePlatformFirst.first](../FormLang/Architecture/ServicePlatformFirst.lean)
   continues on the returned machine and its walked byte memory. Given the
   handoff and the same started pair, `exact_length` rejects both shorter and
   longer schedules. Exactly `k + 49` root choices reach the first job gate.
   The [first return](../FormLang/Architecture/ServicePlatformFirstResume.lean)
   reads four live windows (10, 15, 22 and 39 bytes). Either low root works
   for the first two. The code publishes job A at `0x101128`, loads CR3
   `0x103000` from A's record and uses A for the last two windows. It writes
   `0x10d000` to the unaligned TSS stack slot at `0x1010c4`. Both reservation
   bytes remain 2. The restore consumes 15 registers, skips two slots, and
   checks the five IRET fields against the live GDTR and descriptor bytes.

   [Returned and Joined](../FormLang/Architecture/ServicePlatformFirstEntry.lean)
   give CPL 3, RIP `0x200000` and byte RSP `0x205000`. The [user fetch](../FormLang/Architecture/ServicePlatformUserFetch.lean)
   translates RIP and RIP + 1 using the restored CR3. Both walks check user
   execute permission. Each reads from its post-walk memory and passes that
   memory on. The two bytes decode as INT 128, length 2. `instruction_iff`
   proves that this succeeds exactly at the same schedule length. No cache
   or asynchronous CPU behavior is modeled by these fresh four-level walks.

   [ServicePlatformInt.first](../FormLang/Architecture/ServicePlatformInt.lean)
   delivers that INT using the post-fetch RAM. The stable LIDT operand and
   full descriptor at `0x102800` select `0x100229`. The [gate executable](../FormLang/Architecture/ServicePlatformIntRun.lean)
   reads RSP0 from the TSS, pushes five words including return PC `0x200002`,
   then walks nine stub bytes under A and pushes zero and vector 128. It
   reaches CPL 0 at `0x100239` with byte RSP `0x10cfc8`. Only the 56 bytes
   in `[0x10cfc8,0x10d000)` can change from the post-fetch RAM. Both paid
   admissions and the checked table layout survive.

   At that label, [the comparison](../FormLang/Architecture/ServicePlatformIntObserve.lean)
   with the same projected yield proves equality of GPRs, DF, current job
   and all seven stack words for every snapshot padding. Both decisions
   continue. [ServicePlatformYield.first](../FormLang/Architecture/ServicePlatformYield.lean)
   follows that same event through the synchronous handler. It checks five
   linked blocks in live RAM (364 bytes, including unexecuted instructions),
   not padding beyond the installed text. The model accounts for CLD, checks
   CS, the frame, the current job and its root, and saves 15 registers.
   Vector 128 returns immediately from trace with no PIC output or timer
   debit. The dispatch CALL replaces `0x100295` at `0x10cf48` with `0x100326`.

   [YieldRead.exact_block](../FormLang/Architecture/ServicePlatformYieldRead.lean)
   proves the block reader equals ordered walks under either root for every
   input, including refusals. When the span ends at or below `0x103000` and
   all three low entries match modulo accessed and dirty bits, a nonempty
   read applies the three accessed-bit updates once. The bits need not
   already be set. An empty read leaves RAM alone. Other paths walk each byte.

   [YieldDispatch.dispatch](../FormLang/Architecture/ServicePlatformYieldDispatch.lean)
   uses a warm supervisor projection at the CALL, retaining the live
   registers, flags and data. After 22 dispatcher steps, RET, reload and
   TEST, RSP is `0x10cf50` and the branch to `0x100337` **selects B**
   (`0x113000`) while A's root remains active. Every aligned word reads back from
   the projected bytes. Relative to the common label, only the six spills,
   return address and 15 saves in `[0x10cf18,0x10cfc8)` and the words at
   `0x109000` and `0x101130` can change. Both admissions remain paid.
   [YieldAgreement.agree](../FormLang/Architecture/ServicePlatformYieldAgreement.lean)
   matches all 22 frame words, the published slot, branch, selection and
   aligned ledger to the dispatcher feeding the same projected continuation.
   This is not whole-machine equality or evidence of physical cache hits.

   [ServicePlatformPeer.first](../FormLang/Architecture/ServicePlatformPeer.lean)
   resumes B on those dispatcher bytes, without a second launch. The
   [switch](../FormLang/Architecture/ServicePlatformPeerResume.lean) reads
   15 bytes under A, publishes `0x113000` at `0x101128` and loads CR3
   `0x10d000` from B's record. It reads the next 22 and 39 bytes under B,
   writes and reads back RSP0 `0x117000` at `0x1010c4`, and restores the
   frame at `0x116f50` with live descriptor checks. Two ordered CPL 3 walks
   from RIP `0x200000` decode B's INT 128, length 2. Both admissions, the
   aligned quota words and all 22 words of A's saved frame survive the fetch.

   [PeerEntry.enter](../FormLang/Architecture/ServicePlatformPeerEntry.lean)
   relates B's restored user fields and observed RSP0 to the **same** paired
   continuation for every snapshot padding.
   [ServicePlatformSecond.first](../FormLang/Architecture/ServicePlatformSecond.lean)
   then delivers B's INT 128 from the RAM left by those two user walks.
   It reads the descriptor and TSS from that RAM, writes the five hardware
   words, walks under B for the stub and pushes the remaining two words.
   At the common label (CPL 0, RIP `0x100239`, byte RSP `0x116fc8`) only
   the 56-byte B frame can differ from the post-fetch image. Both paid
   admissions, the aligned quota words and all 22 A words are preserved.
   The comparison uses the B interrupt in the original pair, not a fresh
   supervisor run. The projections assume successful installation and
   delivery of both gates, stable IDTR and TR, no IST, successful segment
   loads, legal flat data accesses and no interference through delivery.

   [ServicePlatformBack.first](../FormLang/Architecture/ServicePlatformBack.lean)
   continues this same B event through the indexed handler and CALL. The
   22-step warm dispatcher, RET, reload and TEST select A (`0x109000`) at
   `0x100337`. The result retains both paid admissions, the aligned ledger
   and all 22 saved words from A. It matches the B dispatch in the same
   paired continuation, without claiming a continuous hardware trace.

   [ServicePlatformRejoin.first](../FormLang/Architecture/ServicePlatformRejoin.lean)
   uses this same selection to republish A, switch to root `0x103000` and set
   RSP0 to `0x10d000`. The saved frame returns to `0x200002`, not the initial
   INT. Four CPL3 walks decode the load into register 7. Both paid admissions,
   the ledger and both 22-word frames survive. The warm guest projection
   agrees with the paired continuation after replacing its memory, not
   necessarily with the old physical memory or caches.

   [ServicePlatformDma.paired](../FormLang/Architecture/ServicePlatformDma.lean)
   permits sequential checked batches before every startup instruction
   and one final batch before the first job gate. At the common label,
   [ServicePlatformIntDma.first](../FormLang/Architecture/ServicePlatformIntDma.lean)
   proves the entire reservation matches the quiet run with the same roots.
   [ServicePlatformYieldDma.first](../FormLang/Architecture/ServicePlatformYieldDma.lean)
   preserves that equality through selection of B.
   [ServicePlatformPeerDma.first](../FormLang/Architecture/ServicePlatformPeerDma.lean)
   proves the same split on B's return and again after both instruction
   bytes. [SecondDma.first](../FormLang/Architecture/ServicePlatformSecondDma.lean)
   consumes this fetch once and preserves the split at B's common entry.
   [BackDma.first](../FormLang/Architecture/ServicePlatformBackDma.lean)
   proves that after B selects A the reservation still matches the quiet
   run, while exterior bytes and replies match the device requests run alone.
   [RejoinDma.first](../FormLang/Architecture/ServicePlatformRejoinDma.lean)
   extends both comparisons through A's return and the four-byte fetch.
   [InvokeDma.first](../FormLang/Architecture/ServicePlatformInvokeDma.lean)
   extends the agreement to A's pending exit interrupt. The witness keeps
   `0xa5` at `0x800000` through a denied write, a denied read, both yields,
   A's retirement and B's delayed four-byte instruction fetch. Quiet and
   device schedules require exactly `k + 49` startup entries. The proof
   requires complete mediation without bypass and no later interference.
   It does not verify a physical IOMMU.

   [ContinueOutcome.execute](../FormLang/Architecture/ServicePlatformContinueOutcome.lean)
   chooses the pair and launch before the device schedule. A's shim uses
   the first four fetched bytes, then 11 more translated instructions.
   [InvokeTrace.cut](../FormLang/Architecture/ServicePlatformInvokeTrace.lean)
   covers all 61 boundaries of the 60-step wrapper, with live byte windows,
   translated loads and stack writes, and a warm register projection.
   RET uses the saved target. The two stores publish `(1,42)` through
   `(1,1)`, so a reader of the first word alone has no atomic pair guarantee.

   [ExitOutcome.first](../FormLang/Architecture/ServicePlatformExitOutcome.lean)
   connects INT 129 to A's row, 1,024-word wipe and B selection. It assumes
   successful modeled gate delivery. [Route.route](../FormLang/Architecture/ServicePlatformRoute.lean)
   executes 11 instructions from the projected handler CALL and passes the
   computed CPU state to the row decoder on the original UART stream. The 11,283 reset steps
   and RET are separate from the 22-step dispatcher and projected retirement
   ledger calls. A's scratch range is mutable. Its fifth reset push saves
   R14 at `0x10cf10`. The interrupt frame is not an immutable A frame.

   [Continue.first](../FormLang/Architecture/ServicePlatformContinue.lean)
   restores the saved B frame, not a boot seed. The user PC is `0x200002`
   with CR3 `0x10d000`. Two B accessed bits outside the supervisor walk
   footprint are allowed to change. [ContinueCall.safe](../FormLang/Architecture/ServicePlatformContinueCall.lean)
   preserves A's wiped bytes and B's paid admission through all cuts of
   the 11 instructions after the initial operand. No preserved A request
   is required. At this CALL the device replies and all exterior bytes
   agree with the device run alone. [ContinueReturn.finish](../FormLang/Architecture/ServicePlatformContinueReturn.lean)
   proves the 62-step warm wrapper path. [Result.execute](../FormLang/Architecture/ServicePlatformResult.lean)
   extends this with the linked instructions, RET and publication through
   `(1,1)` to `(1,255)`. [Final.execute](../FormLang/Architecture/ServicePlatformFinal.lean)
   connects B's modeled INT 129 and receipt, reset and 21-step dispatch.
   The two private arenas are clear and both job slots inactive. This is
   not a full CPU scrub. In this earlier trace the quota ABI proofs use the
   same two reset endpoints without executing the quota hooks.

   [Terminal.execute](../FormLang/Architecture/ServicePlatformTerminal.lean)
   follows the DONE loop to the debug OUT. HLT is a separate fallthrough.
   Its counted subtotal is `k + 24460 + 3*j`. Including the two decoded
   guards, [RouteCharge.price](../FormLang/Architecture/ServicePlatformRouteCharge.lean)
   gives `k + 24482 + 3*j` for `j` actual status reads. At 119 reads this is
   at most 25,668. `RouteCharge.handlers` follows both normalized events
   by PC through reset RET, keeping the original register and ledger witnesses.
   `RouteCharge.setup` also counts both 28-step entries and both 15-step
   call setups, giving `k + 24568 + 3*j`. Neither subtotal bounds continuous
   execution or elapsed time. Delivery, other supervisor transitions and quota hooks remain
   outside this subtotal. The paired reference trace has a different scope.

   The [paid trace](../FormLang/Architecture/ServicePlatformPaidTerminal.lean)
   instead runs the linked quota hooks after each reset, checks all 1,024
   cleared words, and uses each actual dispatch result for the next stage.
   Under the same handoff, [PaidSerial.execute](../FormLang/Architecture/ServicePlatformPaidSerial.lean)
   fixes one launch with `k ≤ 829`. For this image [InstallPrice.price](../FormLang/Architecture/ServicePlatformInstallPrice.lean)
   tightens that to `k = 733`. Acceptance by a finite poll limit requires
   and suffices that the DMA schedule has length `k + 49 = 782` and the stream
   contains at least 119 ready samples within that limit. No later progress
   is required. [PaidSafety.safe](../FormLang/Architecture/ServicePlatformPaidSafety.lean)
   proves the replies, release of 42 and 255, both closed quota rows and the
   exact subtotal `26858 + 3*j` for the two normalized exit handlers and DONE
   through OUT. This subtotal alone is at least 27,215. It excludes boot,
   delivery, yields, switching, guests and HLT. This is still a warm word
   model with linked handler snapshots, not a continuous physical execution.

   [SwitchChain.safe](../FormLang/Architecture/ServicePlatformSwitchChain.lean)
   connects the same accepted run to the initial 30-instruction return and
   three 28-instruction peer returns, each including the 22-step restore.
   The first two peer inputs are the results of the two 80-instruction
   voluntary handlers. The last is A's paid dispatch. Adding these six
   segments gives `27132 + 3*j`, at least 27,489. This still excludes boot
   through the launch RET, delivery, guest instructions and HLT. Instruction
   windows use fresh supervisor gathers, not a hardware fetch-order model.

   [Cache preparation](../FormLang/Architecture/ServicePlatformInitWarm.lean)
   reindexes the supervisor tables in `[0x103000,0x106000)` because the
   model's walker uses entry indices rather than byte offsets. It performs
   two translation-only write requests at `0x600200` and `0x4001e0`, preserving
   memory outside those tables. This is not an unchanged byte view of all
   RAM. The caller projects absolute MOV operands to aligned flat words,
   tracks CF and ZF for its arithmetic, and uses translated return targets.
   Legal operations and stable setup remain assumptions. This does not prove
   instruction-cache behavior, asynchronous events or physical execution.
4. [ServicePlatformCode.linked](../FormLang/Architecture/ServicePlatformCode.lean)
   ties every paired Form action to its generated procedure and exact bytes at
   the loaded physical address. [ServicePlatformRun](../FormLang/Architecture/ServicePlatformRun.lean)
   reconstructs both jobs and three credits per slot. Every modeled native
   execution for those jobs retires with 42 and 255 respectively. The separate
   loaded trace includes restores, voluntary yields, both guest paths, private
   scrub, dispatch and receipts. [ServiceLoaderTrace.Entries.quota](../FormLang/Architecture/ServiceLoaderTrace.lean)
   preserves the selector, reservation words and ledger through both yields.
   [ServiceAccounts.close](../FormLang/Architecture/ServiceAccounts.lean)
   uses that ledger at guest A's entry for both retirements and rejects stale
   replay for both jobs. This separate loader trace still
   uses projected quota ABI entries.

   `staged_result` bounds `p.counted + 44` including both yield dispatches by
   `23019 + 2*rowBound B` (24,855 steps for `B = 1`). `Started.cost` adds
   `k ≤ 829`: 173 reset steps and up to 164 per reserve or dispatch body.
   That bound is `23848 + 2*rowBound B` (25,684 for `B = 1`). Counting the
   44 startup instructions and five callee RETs as well gives `k+49 ≤ 878`
   for startup and `23897 + 2*rowBound B` (25,733 for `B = 1`) overall.
   [ShimOutcome.bound](../FormLang/Architecture/ServicePlatformShimOutcome.lean)
   uses the exact 60 and 62 pre-RET lengths to tighten the same expression
   to `23679 + 2*rowBound B` (**25,515** for `B = 1`). This counts both
   guest RETs, but not the two exit stores per job or either reset RET.
   The separate A-only subtotal includes A's two stores and reset RET:
   `12303 + rowBound B` (13,221 for `B = 1`).
   This second 44 is distinct from the two 22-step yield dispatches, which
   are already counted. The bound excludes the switches, restores and user
   fetches, interrupt and handler wrappers, device batches, retirement quota
   bodies, other trap/restore code, DONE, firmware and host work. It counts
   instructions, not individual walks or cycles.
   Form logical job memory is distinct from x86 byte memory.
5. [ServicePortLog.read_cursor](../FormLang/Architecture/ServicePortLog.lean)
   derives the first-ready cursor from the decoded row instructions. Both
   52-byte rows and the monitored 15-byte DONE suffix share one LSR stream.
   Assuming THRE within every `B` consecutive samples, all matching modeled
   [device attempts](../FormLang/Architecture/ServicePlatformUart.lean) from
   an empty queue produce the exact 119 bytes after 119 to `119*B` status
   reads. A matching attempt sequence exists. `cursor_unique` also compares
   completions with different polling bounds or other status bits: equal
   THRE bits suffice for equal read counts. Without readiness, any timeout
   prefix of this stream is refused at **every** status. A successful release
   requires the exact transcript and status 33. The bounded monitor does not
   implement a timeout in the assembly loop. Queueing is not wire delivery.
   [Serial.execute](../FormLang/Architecture/ServicePlatformSerial.lean)
   proves the finite criterion for the projected runner. The DMA schedule
   must have length `k+49` and at least 119 status samples in the available
   prefix must have THRE set. No readiness after the last read is required.
   Without enough ready samples the live loop can still poll forever.
6. Separately, [ServiceIrq](../FormLang/Hardware/ServiceIrq.lean) requires a
   pending timer in each `P` observations, enabled while pending, no lost latch
   and no `D+1` consecutive eligible bypasses. Without fairness, starvation
   is possible. Given distinct ordered service charges for vector 32 while
   unfinished, [ServicePlatformRun.timer](../FormLang/Architecture/ServicePlatformRun.lean)
   proves both slots retire over a `6*(P+D)` observation window. The
   [six-call witness](../FormLang/Architecture/ServiceTickWitness.lean) uses
   alternating callers and separately supplied normalized frames with
   `P=1, D=0`. These are sampled decisions, not physical edges, CPU cycles
   or elapsed time. Physical routing and charging remain premises.

## Observed, not proved

On December 15, 2026 at 05:58 UTC the integrated check passed the transitive
axiom audit of 741 SERVICE proof roots, the separate pilot audit of 8,310
declarations across 171 modules, file comparisons and mutation tests.
Both template and staged image have 105,836 bytes. The
[guest check](../scripts/service-platform/guest.py) uses fresh disposable
accounts and anchors. It runs real ingress, the SERVICE checker and the
normal guardian with TCG and KVM (userspace IRQ chip, no fallback). Each
launch compares both consumers' sealed image identity and digest. Prelaunch
QMP checks include the accelerator, one vCPU, 32 MiB and device inventory.
Both produced identical canonical 119-byte transcripts, status 33, result 42
and sentinel 255. Both refused a replay without another launch. This tests
neither crash durability nor bare-metal boot. The checker, OS, toolchain,
emulator and the trusted checkout are not independently verified by hashes.

The December 15, 2026 21:25 UTC development check passed 2,233 SERVICE proof
roots, 9,476 pilot declarations across 246 modules and 6,604 resident
declarations across 123 modules. The subsequent 23:26 UTC
[resident account check](RESIDENT.md#charges-from-received-bytes) audited
7,672 declarations across 216 modules. All 41 resident tests passed,
including 23 startup, intake and second-batch refusal cases. Replaying
the captured RX matched all 800 records in the 99-round TCG session.
All 105,928 resident ELF bytes were unchanged.

On December 16, 2026 at 00:18 UTC the [linked cleanup check](RESIDENT.md#linked-terminal-cleanup)
through `d775c37` audited 8,358 declarations across 268 modules. All 41
resident tests passed. The rebuilt ELF matched all 105,928 pinned bytes.
The step bounds and reader faults are for the terminal instruction model,
not physical retirement or machine-fault injection.

At 00:38 UTC on the same date, the [shared cleanup check](RESIDENT.md#checked-traffic-during-cleanup)
through `10c0290` audited 8,547 declarations across 287 modules. Both
placements of four checked requests and two walks during 22 cleanup CPU
steps passed, as did the changed STOS refusal and all 41 resident tests.
The rebuilt ELF was identical. This adds modeled interference during
terminal instructions only, not a hardware DMA qualification.

At 01:10 UTC on December 16, 2026, the resident grant check through
`b5f6496` audited 8,694 declarations across 313 modules and passed 50 tests.
At 01:35 UTC the [checked-grant run](RESIDENT.md#checked-grants-before-transmission)
through `ac70401` audited 8,931 declarations across 335 modules and passed
59 tests, including seven native predictor tests and two more live service
refusals before any batch send. Both runs reproduced every pinned ELF byte.
The new proof derives paid histories from validated evidence. It does not
prove the host supplied authentic evidence or that a physical guest ran.

At 01:59 UTC on December 16, 2026, the [linked scheduler setup](RESIDENT.md#linked-scheduler-setup)
through `b67d8b4` audited 9,402 declarations across 353 modules, passed all
59 tests and reproduced the pinned resident ELF. The projected CALL and
initialization take exactly 1,419 steps up to the first greeting instruction.
The proof passes the resulting memory to both resident continuations. This
is not a physical time bound or a proof of the entire controller.

At 02:19 UTC on December 16, 2026, the [linked greeting](RESIDENT.md#linked-greeting)
through `97e3a41` audited 9,899 declarations across 381 modules. All 59 tests
passed and all 105,928 resident bytes matched. The projected trace now runs
from the same CALL to the first nonce instruction, or through RET and the
refusal debug OUT if the greeting fails. This adds no hardware timing or
whole-controller guarantee.

At 02:42 UTC on December 16, 2026, [linked nonce intake](RESIDENT.md#linked-nonce-intake)
through `289c0bd` audited 10,461 declarations across 412 modules. All 59 tests
passed and all 105,928 resident bytes matched. A checked offer with first-ready
status reaches the next header field after 1,632 projected instructions
from the CALL. Failed reads and zero nonces return through refusal cleanup.
Recognizing this word neither authenticates the sender nor accepts the batch.

At 03:07 UTC on December 16, 2026, [controller prefix isolation](RESIDENT.md#controller-prefix-isolation)
through `f08a912` audited 10,766 declarations across 430 modules. All 59 tests
passed and all 105,928 resident bytes matched. The fixture checked both sides
of all eight nonce stores, including a pending byte and a dirty suffix.
The proof separates exterior replies for traffic starting at any cut, not
physical DMA interleaving or later controller instructions.

At 03:32 UTC on December 16, 2026, [interleaved controller traffic](RESIDENT.md#interleaved-controller-traffic)
through `cf0176a` audited 11,045 declarations across 456 modules. All 59 tests
passed and all 105,928 resident bytes matched. The model preserves ordered
replies and exterior RAM across CPU ticks, checked requests and whole page
walks through nonce intake or refusal OUT. It does not establish physical
arbitration, fairness or execution of the remaining header.

At 04:07 UTC on December 16, 2026, the [checked restart](RESIDENT.md#checked-restarts)
suite through `3741153` audited 11,375 declarations across 482 modules.
All 61 tests passed and the pinned resident ELF stayed byte-identical.
Two guest tests rotated slots after an interrupted commit and a lost
acknowledgement. The proof binds reordered visits to one supplied
principal and exact snapshot history, not to authenticated persistent media.

At 05:05 UTC on December 16, 2026, [linked account enrollment](RESIDENT.md#linked-account-enrollment)
through `316409e` passed all 61 resident tests. The audit covered 13,249
declarations across 566 source modules, and all 105,928 ELF bytes matched.
The fixture used owners 0 and 15 and checked partial fuel, zero mask, TX
failure and four instruction mutations. The proof continues from the
actual post-READY state through projected charged rounds and the final
poll on successful checked offers. It does not verify the remaining C
instructions, physical I/O or the host.

At 05:53 UTC on December 16, 2026, [interleaved enrollment](RESIDENT.md#interleaved-controller-traffic)
through `2ea3a88` passed all 61 resident tests. The audit covered 13,497
declarations across 607 source modules. All 105,928 ELF bytes matched.
The proof permits checked requests and whole page walks up to the first
batch instruction or refusal OUT. It carries the actual marked memory
into the projected loop on checked STOP receipts, not a continuous
interleaving through all guest and controller instructions.

At 06:34 UTC on December 16, 2026, the [exterior and reboot proofs](RESIDENT.md#one-device-history-across-a-boot)
through `1d3477e` passed the audit of 13,799 declarations across 655
modules. The regenerated ELF matched all 105,928 bytes. All 61 development
tests passed across the initial run and a rerun from the service stage
after `65e084c` corrected the fixture's expectation: an abandoned debit
belongs to principal 42, not guest slot 0. For [completed visits](RESIDENT.md#checked-restarts)
the modeled successor starts on the preceding terminal bytes. The separate
checks on captured forecasts do not establish delivery or host durability.

At 07:15 UTC on December 16, 2026, the [linked first batch mask](RESIDENT.md#linked-first-batch-mask)
through `3b6c800` passed all 61 resident development tests in a single run.
The audit covered 14,944 declarations across 712 modules and all 105,928
ELF bytes matched. The checked mask uses the actual post-enrollment state.
IRQ0 delivery and later UART progress remain separate conditions. This
is neither physical qualification nor whole-controller instruction coverage.

At 07:56 UTC on December 16, 2026, [linked STOP and DONE](RESIDENT.md#linked-stop-and-done)
through `225b92db` passed all 61 resident development tests. The audit
covered 15,789 declarations in 771 modules and all 105,928 ELF bytes
matched. The first empty-session STOP now uses live count loads and the
actual return for both cleanup paths. This does not extend the instruction
proof through the nonempty search loop or establish a cycle bound.

At 08:21 UTC on December 16, 2026, [device schedules through STOP](RESIDENT.md#device-schedules-through-stop)
through `76364c77` passed all 61 resident development tests. The audit covered
16,056 declarations across 808 modules and all 105,928 ELF bytes matched.
Checked device actions can now occur during the mask, reply, return and
wipe. The first nonempty search receives the actual marked image. This is
a sequential device model, not physical DMA qualification.

At 09:24 UTC on December 16, 2026, the [first submitted batch](RESIDENT.md#first-submitted-batch)
through `aa5899d7` passed all 61 resident development tests. The audit
covered 17,342 declarations across 879 modules. All 105,928 ELF bytes
matched. The sparse two-owner case reached the first scheduler entry in
212 packet steps. The fixture moved a device write across the payload
store. This is not full controller-loop or physical DMA validation.

At 10:10 UTC on December 16, 2026, [interrupted first batch](RESIDENT.md#interrupted-first-batch)
through `bf524f62` passed all 61 resident development tests. The audit covered
17,615 declarations across 922 modules and the 105,928 ELF bytes matched.
Two controls interrupted the second row after publication of the first.
The projection proves 20,532 CPU steps to refusal OUT from that branch,
including ordered DMA and page-walk observations. It does not verify the
physical device, identity of a caller or later service turns.

At 10:34 UTC on December 16, 2026, [continuous first dispatch](RESIDENT.md#continuous-first-dispatch)
through `59673a8a` passed all 61 resident development tests. The audit
covered 17,885 declarations in 959 source modules. All 105,928 ELF bytes
matched. The same CPU and device runner reached the first scheduler probe
at 2,698 projected ticks and, on an interrupted second payload, returned
at 2,688 ticks before the first wipe store. These are fixture cuts, not
cycle measurements or physical hardware guarantees.

At 11:08 UTC on December 16, 2026, the [live scheduler return](RESIDENT.md#live-scheduler-return)
through `3fa3d840` passed all 61 development tests. The audit covered 18,338
declarations in 992 source modules. The same 105,928 bytes matched. For
prepared return states with owners 0 and 15, the fixture checked the table
before and after the store, all five failing checks and four mutated sites.
The proof connects successful returns to the ordered projected sweeps, not
to unmodeled hardware or elapsed time.

At 11:47 UTC on December 16, 2026, the [live packet checks](RESIDENT.md#live-packet-checks)
through `3c3dbc19` passed all 61 development tests. The audit covered 18,950
declarations in 1,032 source modules. All 105,928 ELF bytes matched. For
owners 0 and 15, the PC-driven fixture started with the packet in memory
before the guard. It distinguished steps 16 and 17, reached a short refusal
at 32 and a valid mode at 44, and rejected a changed first parser opcode.
Separate parser controls checked sequence exhaustion, bad tag, length limits,
mode, and five mutations. This does not establish C or hardware reachability.

The paired witness checked 97 landing, port and CALL mutations, all 254 wrapper byte
mutations, five CALL targets, six branches, 16 boundary PCs and 24 decoder
refusals. With zero initial RAM before loading, the projected startup returned
in **782 steps** with both reservations set to 2. Gas 257 took the refusal
branch and changing the live entry opcode blocked the first step. The
[first-return witness](../scripts/proof-witness/Check.lean) used the proved
byte-table representation with marks on both low chains at the returned state.
It did not replay every walk of the 782 steps. From either warm root it
observed both saved bytes, rejected 18 restore mutations in total and accepted
changes to overwritten or skipped slots. The switch checks covered exact
restore fuel and rejected neighboring lengths and mutated setup instructions.
Both 80-step voluntary handlers fed their executed states into peer restore.
The translated fetch saw INT 128 and
four accessed bits. It failed at CPL 0, with a missing PDE, and with a
supervisor-only or non-executable PTE. Changing the second instruction byte
to 0x81 yielded INT 129, which the first-yield path refused. From both roots
the witness checked the seven words over a poisoned frame, both adjacent
bytes, registers and decision. It refused seven IDTR, gate and TSS changes
and a mutation of each of the nine stub bytes. The yield check continued
from both roots and poisoned frames, checking all 22 words, six spills,
both return addresses, changed GPRs and preserved sentinel and quota words.
It refused changes to handler, trace, CALL and dispatcher bytes, a cleared
root-A present bit, invalid selectors, vector and continuation bounds, and
an inactive peer.

From the dispatch result the witness restored B with both marked and
unmarked low tables. It checked all 15 GPRs, TSS replacement, two skipped
slots, the four user-walk accessed bits, INT 128 and all 22 saved A words.
It refused a wrong job, wrong incoming or selected root, a missing B root
entry, mutations in each of the three code windows, invalid CS and
supervisor-only user text. B's INT reached the common label with the expected
seven words, registers, decision, ledger and A frame. The witness rejected
A's root and changes to B's TSS, gate, supervisor walk, stub opcode and jump.
It also checked complete overwrite of a poisoned 56-byte B frame with both
adjacent bytes preserved. The two B events both reached selection of A
with the expected saved frame, spills, ledger and A frame. A returned with
all 15 saved GPRs and the delayed PC. The witness rejected wrong roots and
job selection, invalid return fields, supervisor-only text and a corrupted
load opcode. Changing the skipped words did not change RIP or RSP.
The staged replay also checked both translated shim calls, A's guest RET
and stores, and the A exit route with 52 and 104 UART reads. It checked
all 1,024 cleared words and the delayed B restore on both warm schedules
and the unmarked B fixture with 52 reads. It observed the R14 scratch
spill and preserved exterior sentinels. B then published (1,255) and its
row took 872 or 1,028 steps. Both receipt guards used the decoded handler
bytes. The staged checks included the interrupt prologue and nested reset
setup. CS, stack, root, timer, vector, opcode, status and value mutations
exercised rejection paths.
The final OUT was observed after 218 or 263 DONE steps with 119 or 238
cumulative reads. On the cold, always-ready pair, the two paid handlers
and DONE took 13,498 + 13,499 + 218 = 27,215 modeled instructions. Both
rows read back as `[257,0,1,0,0,0,0]`. The production Lean build completed
2,262 jobs.

The [metered witness](../scripts/proof-witness/Run.lean) read the original
105,836-byte file, ran both jobs with no DMA traffic and a ready UART, and
observed 28,886 charged steps, 119 polls, 119 output bytes, status 33 and
replies 42 and 255. All 119 status reads alternated with UART writes before
the debug OUT. The [event-order check](SERVICE-OBSERVERS.md#what-the-paired-terminal-log-reveals)
rejected a swapped first pair with identical transmitted bytes and log length.
At 28,885 steps the same file was refused. Other refusals
included a modified byte in the overwritten A input,
781 startup entries, nonzero CPL, one poll too few and a stalled device. The
host check also refused a changed status and truncated or extended output.

For a separate instrumented paired TCG run, the staged digest matched the
pinned image. With `one-insn-per-tb=on`, `-d exec,nochain` and `-dfilter
0x100000..0x2001c1`, the trace contained 28,889 guest PC visits. Each REP
loop showed one extra check (1,025 visits for 1,024 comparisons). Excluding
those two checks and the HLT after OUT gave 28,886, including both 80-step
yields, the 13,498 and 13,499 exit handlers, and 218 steps of DONE. The
[offline checker](../scripts/proof-witness/Trace.py) accepts this log with
or without that HLT: `python3 -B scripts/proof-witness/Trace.py TRACE_FILE`.
These are emulator observations, not a proof of instruction retirement,
I/O delivery or processor fidelity.

The separate TCG pilot
matched four complete and six refused UART captures, including 385 output
mutation controls. This check did not repeat the paired KVM run or qualify
the platform.

The only performance comparator is the [original three runs](../scripts/service-platform/xps388h-v1-samples.json)
of the same two user-mode bodies on this reference. No optimality claim is
made against other binaries or machines. The [harness](../scripts/service-platform/sample.py)
checks linked symbol sizes and bytes against the template before timing
(`form_invoke`: 370 bytes at file offset `0x19050`, `form_reset`: 100 at
`0x1cb0`). It pins only the process to CPU 0 and measures warmed batches with
`CLOCK_MONOTONIC_RAW`. Each process measures 51 batches per body, 4,096 calls
each. The invocation uses 64 repetitions of `[1,0,2,1]` on 224 and checks 32,
unchanged program and guards. The reset dirties 1,024 words once per batch,
then repeatedly scrubs the hot arena and checks zeroes and guards at the end.

| Batch duration in ns | Original median | Maximum accepted | 04:19 UTC | 05:58 UTC |
| --- | ---: | ---: | ---: | ---: |
| invoke256 | 1,790,039 | 2,237,548 | 1,740,116 | 1,792,701 |
| reset1024 | 2,260,427 | 2,825,533 | 2,253,667 | 2,258,532 |

Each figure uses the median of three process medians. Either result more
than 25% above its reference fails, with no fastest-run selection, retries
or automatic baseline updates. This is an empirical drift alarm. Contention,
frequency, temperature and harness overhead can affect it. It measures
neither whole-service latency nor worst-case time. A passing result is not
evidence of a speedup.

Between these runs, a check refused the comparison before launching either
guest: `cpu0.energy_performance_preference` was `performance` instead of the
reference `balance_power`. This is environment drift, **not** a measured
slowdown. The host matched the original profile again at 05:58 UTC. The
checker never changed the power policy or the baseline.

## What remains to establish

The eight physical blockers are deliberately independent of these successes.

| Boundary | Still required |
| --- | --- |
| One CPU | Quiesce secondary cores and siblings through boot, wake and reset, or prove a concurrent model. |
| Boot trust | Authenticate firmware, loader and image. Establish the actual memory map, entry preconditions and continuous fetch, privilege and fault refinement. |
| DMA | Establish all effective read and write domains with no bypass from early boot through teardown, including peer transfers. |
| Interrupts | Validate routing, timer progress, ordered charges, nesting, faults, NMI and firmware intervention. |
| Device ownership | Provide exclusive devices and authenticated request, response and failure handling. Replace the emulator-only port `0xf4` completion. |
| Resets | Establish recovery, durable accounting, rollback prevention and erasure before reuse, including device buffers. |
| Timing and speculation | Review timing, shared resources and transient execution. The bitset work count can disclose population. |
| Review | Review the entire artifact, reference worlds, observers, competitors and unresolved assumptions independently. |

See [proof scope](SERVICE-PROOFS.md) and [release criteria](RUNTIME-RELEASE.md).
No SERVICE entry has been added to the runtime policy registry.
