# Service proofs and test gates

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

Use [SERVERLESS](SERVERLESS.md) to run the service. The [paired image](SERVICE-PLATFORM.md#standalone-boundary)
has one preloaded pair per boot. The [mailbox pilot](#volatile-mailbox-pilot)
tests post-boot intake separately. Neither establishes the [Form Kernel](RESIDENT.md)
contract or authorizes deployment.

## Development gate

Run the native stage from a trusted checkout with Bash, Python 3 and the
pinned Form host:

```sh
bash scripts/check-service-form.sh
```

This checks the ported modules and rejection controls, not a supplied ELF.
The [audit](../scripts/check-form-audit.py) currently maps **40 of 2,233**
legacy service roots to Form. Of those, **17** have reviewed statements.
The other 23 are name matches, not claims of equivalence. Each mapped
name must be a theorem in a fresh `--proof-frame` run and pass the
[axiom policy](../scripts/form-axiom-allow.tsv).

A [review pin](../scripts/form-audit-prefixes.tsv) binds the mapping, the
ordered declaration reports and the kernel actions through the last
reviewed theorem in each module. This includes imported definitions and
the proofs themselves. Replacing a theorem with an unrelated proof of
`Truth` cannot retain its review. Appending an unrelated declaration
after the prefix need not invalidate it. Running
`python3 scripts/gen-form-audit-manifest.py` regenerates the mapping only.
Inspect the changed statements, dependencies and proofs before updating
a review pin. Matching a digest does not prove the original review sound.

The broader gate runs this native stage first. It still needs the pinned
legacy toolchain for unported obligations:

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/check-service-proofs.sh
# Alternatively include the file witness (unpatched paired ELF, GNU binutils):
scripts/check-service-proofs.sh .lake/serverless/paired.elf
```

Both modes run the offline [platform controls](SERVICE-PLATFORM.md#offline-checks),
build the witness imports and exercise [two-channel transitions](../scripts/proof-witness/Pump.lean).
They audit transitive axioms for [named service roots](../scripts/proof-witness/Audit.lean)
and every declaration in the [pilot](../scripts/proof-witness/PilotAudit.lean)
and [resident](../scripts/kernel/Audit.lean) source families, including private
helpers. Missing pilot or resident imports fail. Only `propext`, `Quot.sound`
and `Classical.choice` are allowed. This checks proof dependencies, not
whether hardware meets the premises. Neither mode boots a VM or times code.

With a file, [Check.lean](../scripts/proof-witness/Check.lean) compares the
original and in-memory staged bytes to the embedded images. It exercises
startup branches, gates, restores, published words, ledger, wipe and console
with mutations. [Run.lean](../scripts/proof-witness/Run.lean) checks the
metered run, including port order and refusals for one less instruction,
a changed byte that staging overwrites, a short schedule, wrong privilege,
stalled UART, wrong status and short or extended wire. The [inventory](../scripts/kpages/inventory.py)
compares exported symbols and placement with Lean using `readelf` and
`objcopy`. These are observations on a supplied file, not a provenance proof.

For a no-boot packaging rehearsal on Linux with that template, run
`lake build formcheck` then `python3 -B scripts/formservice/offline.py`.
It tests the compiled checker on staged bytes and mutations, reproducible
in-memory packaging and a wrong test pin. It neither approves nor publishes.
`scripts/check-serverless.sh` is a broader suite that builds and boots guests
and runs the file gate. The pilot commands below are separate.

## Original paired template to exact host release

[ServicePlatformOnline.execute](../FormLang/Architecture/ServicePlatformOnline.lean)
characterizes `meter w fuel`. No answer, intermediate CPU, admission verdict,
poll plan or exit length is an input. The runner returns a terminal CPU,
ordered DMA replies and unused instruction fuel **if and only if**:

1. `w.file = shipped`, byte for byte **before** patching, including both
   request slots. Staging fixes A to increment 41 and B to decrement 0,
   one byte and one gas each.
2. `ServiceModeSwitch.Ready w.mode` holds and `w.s.length = 782`.
3. The first `limit = (fuel - 28529) / 3` UART samples include at least
   119 with LSR bit 5 set. Division rounds down and subtraction stops at zero.

[ServicePlatformTemplateRun.Certified](../FormLang/Architecture/ServicePlatformTemplateRun.lean)
connects that run on the staged file to `ServiceCapstone.check` and
`ServiceCertificate.released`. Host release here means **accepting a reply**:
only status `2 × 16 + 1 = 33` and the exact 119 UART bytes release
`(some 42, some 255)`. Even a full banner before debug OUT is insufficient
for the terminal event check. The first matching OUT leaves PC `0x10106a`,
before HLT. The [self-jump counterexample](../FormLang/Architecture/ServicePlatformOnlineDone.lean)
shows why merely matching a final PC cannot identify the first cut.

### Count the executed path

Let `a`, `b`, `d` count reads for A's row, B's row and DONE on **one**
status stream. `j = a + b + d` is the shortest prefix reaching 119 ready
samples. [Boot.complete](../FormLang/Architecture/ServicePlatformBoot.lean)
and [PaidSafety.safe](../FormLang/Architecture/ServicePlatformPaidSafety.lean)
give the following projected software counts for this pair:

| Segment | Instructions through the named endpoint |
| --- | ---: |
| Mode, task, gates and ports through startup CALL | 449 |
| Startup through RET (five bodies, caller, callee RETs) | 733 + 44 + 5 |
| Four switches including restore | 30 + 3 × 28 |
| A and B user paths, including stubs and 80-step voluntary handlers | 162 + 164 |
| Paid A and B handlers through dispatch, including the receipt rows | (12,627 + 715 + 3a) + (12,627 + 716 + 3b) |
| DONE through OUT | 173 + 3d |
| **Total** | **28,529 + 3j** |

`cutoff` refuses a smaller budget. Surplus changes only the remainder.
Always ready means 119 reads and **28,886 steps**. After `D` misses, 119
consecutive hits suffice at `D + 119` reads. Just 118 hits followed by
silence never suffice. `run_eq` equates bounded input to the poll-limited
specification. Model refusal does not stop or clean up a physical machine.
The charge counts each successful REP comparison once and excludes loading,
DMA, architectural interrupt delivery, changes of projection and HLT.

To check an existing single-instruction TCG capture, use
`python3 -B scripts/proof-witness/Trace.py TRACE_FILE`. The [trace checker](../scripts/proof-witness/Trace.py)
expects the pinned PC sequence (`one-insn-per-tb=on`, `-d exec,nochain`,
`-dfilter 0x100000..0x2001c1`). It accepts 28,888 visits through OUT plus
an optional HLT. Removing one extra loop check per REP gives 28,886.
Matching PC visits do not verify retirement, UART values or elapsed time.

## Machine assumptions

* **Entry.** [ServiceModeSwitch.Ready](../FormLang/Architecture/ServiceModeSwitch.lean)
  assumes uninterrupted flat 32-bit protected CPL0 entry at `0x100010`,
  bounded CR0/EFER with PE set and PG/LMA clear, PAE, long mode, NX,
  legal control/MSR operations, valid stable fetch and descriptors. The
  projection sets CR4 to 32, CR3 to `0x103000`, requests LME/NXE and
  PG/WP/TS, clears IF/DF and jumps to `8:0x100049`. No firmware proof.
* **Memory and DMA.** [Handoff](../FormLang/Architecture/ServicePlatform.lean)
  loads four spans over arbitrary RAM, not zeroed holes. Checked sequential
  traffic protects `[0x100000,0x800000)` after load, before each startup
  instruction and in a final batch before the first job gate. No bypass or
  later interference. [ServiceDma.write_exclusion_insufficient](../FormLang/Hardware/ServiceDma.lean)
  shows that even a read-only device can disclose data. `isolated` excludes
  peer-private bytes on successful low CPL3 translations from the specified
  cold state after translation-only histories, not all physical accesses.
* **Instruction and data views.** [StepWalk.follow](../FormLang/Architecture/ServicePlatformStepWalk.lean)
  fetches 15-byte startup windows with either root per step. These choices
  are not physical CR3 switches. Walks carry accessed/dirty bits forward.
  Warm supervisor steps use indexed table cells, aligned words and selected
  code snapshots, not continuous instruction fetch. Assume stable installed
  descriptors, successful gate delivery, legal supervisor accesses and no
  asynchronous interruptions on this path.
* **Progress.** [ServicePlatformConsole.all_runs](../FormLang/Architecture/ServicePlatformConsole.lean)
  covers every completed voluntary pair linked to the returned startup
  state under `Within B lsr` (ready within every B reads). The modeled
  queue takes 119 to `119 × B` reads, not guaranteed wire delivery. The
  assembly may poll forever. Separately, [ServicePlatformRun.timer](../FormLang/Architecture/ServicePlatformRun.lean)
  gives retirement within `6 × (P + D)` **observations** given three credits
  per job, a pending timer every P observations, enabled and retained while
  pending, at most D consecutive eligible bypasses and distinct ordered
  vector-32 charges while unfinished. Without fairness [starvation](../FormLang/Hardware/ServiceIrq.lean)
  is possible. Neither bound is a clock deadline.

### Follow the paired state

1. `ServicePlatformLaunch.uniform` clears 14 ledger words, reserves and
   dispatches both jobs, leaving both reservations at 2. [SwitchChain.safe](../FormLang/Architecture/ServicePlatformSwitchChain.lean)
   follows A, B, A, B. Both jobs yield via `INT 128` before either invokes.
   The saved 22-word frames resume at `0x200002`, not the initial yield.
2. Each shim takes 12 steps through CALL. The [A trace](../FormLang/Architecture/ServicePlatformInvokeTrace.lean)
   and [B trace](../FormLang/Architecture/ServicePlatformResultTrace.lean)
   cover every cut through the pending RET at 60 and 62 steps. RET targets
   `0x200039`. Stores publish `(41,1) → (1,1) → (1,42)` and
   `(0,1) → (1,1) → (1,255)`. The first store is not an atomic reply.
3. Each `INT 129` runs the guard and row before reset. The [paid path](../FormLang/Architecture/ServicePlatformPaid.lean)
   executes the 11,283-step reset plus RET, scans 1,024 words and executes
   finish and stale reserve on the same ledger (140 and 61 steps before
   their RETs). A selects B on the resulting RAM. B selects no job.
   [BootCommit.cuts](../FormLang/Architecture/ServicePlatformBootCommit.lean)
   preserves wiped private bytes, inactive slots, user tables and closed
   non-replayable rows across DONE prefixes even if subsequent polling stalls.
   This does not guarantee cleanup before that boundary.

### Other admitted jobs and costs

[ServiceCapstone](../FormLang/Architecture/ServiceCapstone.lean) checks both
three-tick budgets, full-gas inputs with at most 256 byte-valued live words,
sentinel, linked layout and receipt code. It does not authenticate a caller
or replace envelope verification. `ServiceBounds.load` and `Guest.Access.no_store`
cover guest body operands, not all supervisor instructions. `BootPauseChain`
and `BootResumeMemory` require their stated register, flag, translation and
peer-action contracts. `ServiceRetirement.ordered_iff` needs two exits in the
same normalized history: reversed retirement fails. `BootFaultPolicy` permits
a reported fault to look like invalid code. A retiring timer is silent and
`ServiceHistory.timer_refused` rejects the incomplete report.

* With dispatch fuel ≥ 8, preserved IRQ budgets and at most two continuing
  yields, `progress` bounds eight dispatches and **47,172** instructions for
  two guest bodies, two warm resets to RET and dispatch bodies only.
  [ServiceHistory.envelope](../FormLang/Architecture/ServiceHistory.lean)
  adds eight quota calls including stale probes for **48,484**. These are
  separate witnesses, not totals through boot, traps or serial polling.
* For expanded bitsets of length `n < 256` and population `p`, the general
  body costs `7 + 21n + 17p` excluding RET. [ServiceIsolation.count_discloses](../FormLang/Architecture/ServiceIsolation.lean)
  recovers `p` from count and public length. `BitsetPlan` costs `4 + 12n`
  only for represented 0/1 words, full gas and zero accumulator. The
  `KBitset.Query.lower_bound` of n reads concerns deterministic adaptive
  queries on that representation, not packing, SIMD or caches.
* `KScrub.Plans.paired 512` reduces a 1,024-word body from 11,270 to 7,174
  instructions at 117 rather than 100 wrapped bytes. It cannot replace the
  general scrubber at the **14-word** setup call. Neither specialization is
  deployed or establishes timing privacy.

## Observer policy

`ServiceIsolation.same` compares either tenant's own body result and count
for equal own jobs in accepted runs. `ServiceCapstone.observer` compares
only A's receipt for equal A input/code and **two successful pair releases**.
Neither hides whether or when a pair finishes.

### What the paired terminal log reveals

[ServicePlatformPortObserver.exact](../FormLang/Architecture/ServicePlatformPortObserver.lean)
compares a successful run to another world at the same fuel. The entire
observation (both rows, DONE and debug port events, reads, status, release
and remainder) agrees exactly when the other world passes the three static
checks (file, mode, schedule length) and agrees on readiness bit 5 for the
first `j` reads. The sequence of reads up to each write reveals the consumed
bits. Equal bytes and total polls alone do not. Swapping the first read and
write preserves both totals but fails the order check.

`independent` includes mutual refusal given equal joint truth of the static
checks and bit agreement for all `limit` reads. `none` hides intermediate
effects from this observer. It does not prove silence or rollback. [PortAccounts](../FormLang/Architecture/ServicePlatformPortAccounts.lean)
compares saved quotas and seven ledger words and proves both arenas zero for
any two successes. [PortExterior.same](../FormLang/Architecture/ServicePlatformPortExterior.lean)
also needs equal flattened DMA requests and equal initial exterior bytes to
compare device replies and final exterior RAM.

### Mailbox commits, not offers

The logical [mailbox](../FormLang/Sys/KServiceMailbox.lean) has two trusted
channels, each empty, pending or ready. Serialize events and publish slot
and accounting atomically. A successful poll commits once, debiting one
global and one owner slot **even on rejection**. Overflow counts as empty
bytes, not truncation. `KServicePump.poll = none` means backpressure, not
a rejection. A ready response persists until a matching owner release.
`KServiceMailbox.retained` and `stale` require no reset or replenishment.

[committed_noninterference](../FormLang/Sys/KServiceMailboxPrivacy.lean)
requires the same initial owner account and same ordered committed owner
frames, including bytes and multiplicity. It gives the same decoded owner
responses and final `(epoch, fuel)`. Offers, idle polls, repeated reads and
releases are not commits. Peer interleaving can differ. This logical log is
not a record of physical delivery.

Counterexample: A is pending, B has priority and only one global slot
remains. A commits if B is empty. If B is also pending and eligible, B
consumes the last slot. With two global slots and positive owner credit,
[commits_within_two](../FormLang/Sys/KServiceMailboxProgress.lean) guarantees
publication within two **supplied** polls, not a read or deadline. Keep
raw logs, shared state, tickets and diagnostics private. Authenticate channel
ownership and route only the owner's response. Review readiness, retries,
exhaustion, resets and timing separately before claiming isolation.

## Volatile mailbox pilot

This test-only fixture is not `paired.elf`. [ServicePilotPairedSite.images_distinct](../FormLang/Architecture/ServicePilotPairedSite.lean)
shows incompatible dispatcher and zero-next targets. Both logical channels
reuse arena A sequentially. A completed, bounded restaging theorem such as
`ServiceReuse.no_stale` does not supply a persistent allocator or recovery.

On trusted Linux x86-64 with pinned Lean, Bash, GNU binutils/coreutils,
C11 compiler and Python 3, run from the repository root:

```sh
scripts/check-mailbox-native.sh  # runs generated objects on the host
scripts/check-mailbox-boot.sh    # separate pilot ELF, QEMU microvm/TCG
```

* Native replay compares `KServiceMailbox.act` and `KServiceDeviceImage.encode`
  to the [C controller](../scripts/proof-witness/native/mailbox.h). The
  retained 606 bytes are 64 control bytes (seven counters and priority)
  plus two 271-byte slots, excluding two alignment bytes and the 256-word
  arena. Controls corrupt credits, padding, guest returns and reset. Scripted
  I/O injects line errors at every transfer of the maximum window.
* The boot test checks [linked layout](../scripts/check-pilot-layout.py),
  [embedded ELF equality and mutations](../scripts/proof-witness/Pilot.lean),
  then [serial captures](../scripts/proof-witness/serial_pilot.py), EOF and
  status. Inventory probes a **separate paused VM**. Each launch checks its
  arguments. This trusts QEMU and local files, not same-VM attestation.

### Send one window

After `MAIL\n`, one trusted COM1 peer has six slots, epoch zero and 512 fuel.
No packet chooses its owner. The [transfer loop](../scripts/proof-witness/native/serial_window.inc)
expects little-endian `u16 length` then at most 268 bytes of `KService.Wire`:
`u64 epoch`, cancellation byte, input byte, `u16 code length`, then code.
Read three bytes `(tag, value, remaining credit)` and echo the credit before
sending again. Tags are 0 rejected, 1 cancelled, 2 invalid, 3 result. Only
results may have nonzero value.

[KService.dispatch](../FormLang/Sys/KService.lean) advances the epoch and
charges full length even for invalid bytecode. Empty calls advance without
fuel. Cancellation revokes an unused epoch, not a running call. Malformed,
stale, exhausted-epoch or unaffordable requests leave the account unchanged.
An oversized outer length, missing byte, wrong echo or line error terminates
the window. No refund or resumption. Discard buffered traffic across reset:
[KServiceWindow.fresh_ticket](../FormLang/Sys/KServiceWindow.lean) shows the
first echo is always 5. Tickets are not credentials or restart identifiers.

Four embedded calls precede serial entry. Two full 256-increment programs
then four empty ones yield `000000000000000a FORM BOOT DONE\n`. A seventh
frame stays unread. Without the final echo the same calls and costs can
leave a paid, ready reply at zero credit rather than an empty slot before
cleanup ([AckBoundary.realize](../FormLang/Architecture/ServicePilotAckBoundary.lean)).
After the final matching echo `Window.exhausted` permits pending offers but
no further commits, serial replies or controller-word changes.

### Interpret stops, interruptions and cleanup

[ServicePilotProbeStream.execute](../FormLang/Architecture/ServicePilotProbeStream.lean)
uses arbitrary status and RX streams, not a parsable or ready input.
Status advances on reads, RX only on transfers. A line error overrides
readiness even before a malformed byte. Each transfer allows one million
status reads. The six-frame maximum is **1,626 RX bytes**, **1,649 transfers**
including greeting and replies. Including diagnostics, at most 1,681,000,000
reads overall or 1,664,000,000 on exchange failure. I/O must return. A finite
buffer missing the last echo still needs a byte on a ready port. An actual
failed poll can instead close that same prefix with status 17.

For the six maximum packets in [CutRegression.offsets](../FormLang/Architecture/ServicePilotCutRegression.lean),
after `i < 1649` transfers set `b = max(i - 5, 0)`. With integer division,
`n = (b + 4) / 274` frames have committed but only `b / 274` have released.
Credits are `6 - n`, fuel `max(512 - 256n, 0)` and calls `4 + min(2, n)`.
Line error and silence can give identical charges but different diagnostics.

* [ProbeBoot.execute](../FormLang/Architecture/ServicePilotProbeBoot.lean)
  threads one load and initial reset through the dirty-page UD2 probe
  (vector 6) and spinner (three supplied IRQ0s, final vector 32 expected).
  Neither counts as an ordinary invocation. Normal return requires vector
  129, reset and scan of 8,192 bytes, 176-byte frame erase and token clear.
* At live Invoke boundaries after CALL through pending RET, up to two raised,
  unshadowed IRQ0s can resume a paid call with unchanged reply and guest
  step count. A third exhausts three ticks and fails instead of returning.
  [TickWindow](../FormLang/Architecture/ServicePilotTickWindow.lean) bounds
  guest work, 11,283 steps per reset and 21 per continuing dispatch at
  198,653. Including probes and marker stores gives **221,265 plus spinner
  jumps**. [twenty_two](../FormLang/Architecture/ServicePilotProbeSession.lean)
  reaches 22 continuing dispatches with bounded readiness. Handler overhead,
  controller, I/O and terminal cleanup are excluded. No interrupts are
  promised and a spinner without delivery has no time bound.
* [FaultBoundary.cover](../FormLang/Architecture/ServicePilotFaultBoundary.lean)
  puts actual pending operand bytes in A. Alternative reads, writes and
  fetches in `[0x202000,0x203000)` are denied. Given vector 14 delivery and
  an error word, the handler fails without timer debit or normal reply.
  For equal shared text, status stream and read index, [FaultIsolation.agree](../FormLang/Architecture/ServicePilotFaultIsolation.lean)
  gives equal final tenant-visible bytes, GPRs, diagnostics, reads and status
  17. Denial alone does not prove physical exception delivery.
* [FinalScan.terminal](../FormLang/Architecture/ServicePilotFinalScan.lean)
  wipes and verifies `[0x107000,0x10d000)` and `[0x111000,0x11c600)`
  (71,168 bytes) before exit, also before a failure diagnostic. Success
  prints **before** the final wipe. Only status and fixed RSP survive in
  GPRs. Debug values 16/17/18 correspond to QEMU 33/35/37 for success,
  failure (including diagnostic timeout) and scan error. A receipt alone
  is not evidence of erasure.

**Proof pitfall:** a walk can set accessed bits (`adKeep_false`). Raw byte
addresses are not table-cell indices ([src_not_ready](../FormLang/Architecture/ServicePilotEntryBWitness.lean)).
Do not cite `entryB_load_src` or `entryB_load_masked` for a nonempty guest
trace. [entryB_load_run](../FormLang/Architecture/ServicePilotTrapLink.lean)
translates the view back to raw words but explicitly executes `yieldTail`.
It does not prove B was selected on an ordinary `INT 129` exit.

These projections assume stable installed tables, successful supervisor
accesses, specified deliveries, trusted C returns, uninterrupted forward
string operations on identity-mapped RAM and completing I/O. They do not
verify the C compiler, all assembly, store ordering, physical UART, vector
registers, caches, crash recovery or rollback protection. See the
[physical release blockers](SERVICE-PLATFORM.md#physical-release-blockers).
