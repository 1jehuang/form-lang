# Resident Form kernel

**Development and public test inputs only.** One fixed x86-64 guest takes
new requests after boot, maintains up to 16 logical accounts, and returns to
intake after each batch. The host does not patch the guest or reboot it for
each request. There is one CPU and one reused CPL3 worker arena, not 16
simultaneous address spaces. The workload is the bounded byte accumulator,
not arbitrary native code, a POSIX host or a general-purpose OS.

This is the resident service path. The [paired image](SERVERLESS.md) still
serves two preloaded jobs. Its [standalone boundary](STANDALONE-BOUNDARY.md)
and its release restrictions have not changed. A freestanding resident guest
does **not** make client identity, durable state or launch independent of the
supervisor.

## Reproduce

Run in the checkout as an unprivileged user on a trusted Linux x86-64 host.
Use the repository Lean toolchain, GNU binutils and the matching C toolchain,
Python 3 with SQLite, procfs, pidfds, sealable memory files, `prlimit` and QEMU
system x86-64. The optical tests additionally require GRUB for BIOS and EFI,
xorriso, mtools, SeaBIOS and OVMF. See [media](../scripts/kernel/MEDIA.md)
and [runtime dependencies](../scripts/kernel/PACKAGE.md). Run the shared
builds in order, not concurrently.

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/kernel/build.sh                # enough for the CLI example below
scripts/check-resident.sh              # rebuild + guest, accounts, sockets, package and media
scripts/check-serverless.sh            # wider regression, includes check-resident.sh
scripts/check-kvm.sh                   # separate strict KVM gate, no fallback
python3 -B scripts/kernel/measure.py   # separate TCG calibration with plugin headers
```

The last two commands require their own prerequisites. Neither is needed
for the ordinary CLI example. For proofs without booting, run
`scripts/check-service-proofs.sh`. The resident audit rejects missing sources
in its declared module families, stale modules and axioms other than
`propext`, `Classical.choice` and `Quot.sound`, including in private helpers.

The build links the generated selector, invocation, dispatch and reset with
the boot/trap assembly and freestanding controller. It checks every byte of
the resulting 105,928-byte `.lake/serverless/resident.elf` against the Lean
witness, SHA-256 `17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657`.
It also builds the independent streaming Lean checker at
`.lake/build/bin/residentCheck`. An image mismatch is a failed build. Do not
regenerate a witness to silence a failure. The optical test packages the
same ELF into `.lake/serverless/resident.iso`. No step installs a service,
changes firmware or authorizes a release.

## Try two disposable accounts

This runs four batches in one guest, then starts a new guest against
one account to demonstrate recovery. It creates a private scratch directory
and prints its path. Both databases and anchors here are disposable and
share a filesystem. **This example cannot prevent rollback of both stores.**

```bash
(
set -euo pipefail
umask 077
private=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/resident.XXXXXXXX")
export FORM_ANCHOR_ROOT="$private/anchors"
mkdir -m 700 "$FORM_ANCHOR_ROOT" "$private/accounts"
for slot in 0 1; do
  python3 -B scripts/serverless/ingress.py "$private/accounts/$slot.db" --init-fuel 32
done
python3 -B scripts/kernel/service.py "$private/accounts/0.db" "$private/accounts/1.db" <<'JSON'
[{"epoch":0,"input":41,"program":"01"},{"epoch":0,"input":0,"program":"02"}]
[{"epoch":0,"input":41,"program":"01"},{"epoch":1,"cancel":true}]
[{"epoch":1,"input":7,"program":"ff0102"},null]
[{"epoch":2,"bitset":"101001"},{"epoch":2,"hamming":["ab55","a0ff"]}]
JSON
python3 -B scripts/kernel/service.py "$private/accounts/0.db" <<'JSON'
[{"epoch":1,"input":7,"program":"ff0102"}]
[{"epoch":3,"input":255,"program":"01"}]
JSON
printf 'Demo state only: %s\n' "$private"
)
```

Expected statuses in slot order:

| Boot and line | Slot 0 | Slot 1 |
| --- | --- | --- |
| First, 1 | result 42 | result 255 |
| First, 2 | rejected (spent epoch) | cancelled |
| First, 3 | invalid (all three bytes charged) | no submission |
| First, 4 | result 3 (six bits) | result 7 (16 bits) |
| Restart, 1 | rejected (spent epoch) | not opened |
| Restart, 2 | result 0 | not opened |

The final epoch/fuel pairs are `4/21` and `3/15`. Use only fresh scratch
accounts in this example. Never reinitialize real state to resolve a mismatch.

## Interfaces and failed submissions

- **Trusted driver:** `service.py DB [DB ...]` takes one newline-terminated
  JSON array per line (16,384 bytes including newline), one item per path in
  command-line order. A missing submission is `null`. The supervisor, never
  the client, chooses the paths. EOF requests a drain. A new process opens
  fresh guest memory from the durable balances, not from a VM checkpoint.
- **Client ingress:** `serve.py PRIVATE_ROOT UID [UID ...]` expects a trusted
  supervisor to pass a prebound Linux `AF_UNIX/SOCK_SEQPACKET` listener on fd 0
  with a bounded backlog and access controls. It does not bind a public port.
  The connection credential selects a pre-provisioned `PRIVATE_ROOT/UID.db`.
  Require distinct stable UIDs, no delegation of connected sockets, protected
  service paths and one writer. The peer sends one ASCII JSON record of at
  most 1,024 bytes and keeps its write side open for one best-effort reply.
- **Commands:** `{"epoch":0,"input":41,"program":"01"}` takes an unsigned byte
  and 0 to 256 hex-encoded bytes: `00` no-op, `01` increment, `02` decrement,
  wrapping modulo 256. Other opcodes stop with `invalid`, not a refund.
  `{"epoch":1,"cancel":true}` spends that unused epoch without spending fuel,
  not an interrupt of a running job. Epochs start at 0, must match exactly,
  and cannot advance past 2^64 − 1. Both interfaces accept `bitset`
  (0 to 255 bits) and `hamming` (two equal-length hex strings up to 31 bytes
  each). The shared translator emits one guest opcode per bit, never a host
  count. Each bit costs one unit of fuel, even for identical strings.
- **Backpressure:** up to 32 accepted clients, at most floor(32 / account
  count) per UID and one ready record per slot per turn. The 2 s selection
  deadline is checked between batches. A second record or EOF observed before
  submission rejects the request. Later abandonment can suppress the reply,
  never cancel a shared batch. SIGTERM, SIGINT or 50 minutes stops admission,
  finishes the active batch and drops queued clients. The separate guardian
  lease is one hour. Host transaction timeouts are not guest timing proofs.

### Charge before service

Keep `FORM_ANCHOR_ROOT` on independently protected, durable, nonrollback
storage outside account restores. Keep path names, lock files and the service
identity stable. Permissions alone do not provide this property. Each granted
request consumes one epoch and one rate token, even if cancelled or empty.
Fuel is the full byte length. A malformed envelope, old epoch, insufficient
balance or failed rate check is not a paid job.

The service locks its lanes for the VM lifetime. For each admitted owner it
publishes an old/new anchor, commits SQLite, then settles and syncs the new
anchor. It sends **no** batch to the guest before all accepted reservations
have settled. A batch is not atomic across owners. A crash can leave some
accounts charged and nobody answered. Recovery accepts only a database state
matching an authorized endpoint, including lane identity, balance and rate
state. A mismatch needs offline restoration of the matching database. An
uncertain protocol or storage result poisons the session. Losing a reply does
not mean retrying its epoch is safe or that it can be executed twice.

The real implementation assumes local locking, durable atomic publication,
correct digest comparisons and faithful host time samples. The rate bound is
8 + floor(d / 1,000,000,000) grants per settled owner slice when all later
charged samples stay within d nanoseconds above the first charged sample.
Backward steps do not mint credit. Endpoint samples alone are insufficient.
Rolling back both stores defeats the guarantee. See
[anchor.py](../scripts/serverless/anchor.py) and
[KResidentRate](../FormLang/Sys/KResidentRate.lean).

## What the proof covers

Start with [ServiceResidentProgress](../FormLang/Architecture/ServiceResidentProgress.lean)
(namespace `FormLang.Architecture.ServiceResident`),
[Online](../FormLang/Architecture/ServiceResidentOnline.lean),
[Execution](../FormLang/Architecture/ServiceResident.lean) and the
[axiom gate](../scripts/kernel/Audit.lean). These are proofs for a fixed image
and specified interfaces, not statistical properties of the tests.

| Scope | Result and premises |
| --- | --- |
| Boot and reuse | `Startup.boot` threads one load through the initial reset, disabled peer, invalid-instruction and timer probes into service. `serve` realizes any valid header and finite list of bounded offers with sequence room. `Online.respond` extends the current state without a future transcript or a stop. |
| Fair service | Each valid batch has up to 16 unique owner slots. Each gets a physical publication cut in its own batch, including refusals. The cyclic cursor survives turns. `Execution.at_submission` distinguishes repetitions of an identical packet. No external backlog, duration or unbounded arrival guarantee. |
| Replies and charges | The input-only offers, whole-stream oracle and incremental predictor agree. The slot, nonce, sequence, result and post-account match before a 17-byte ACK. The host checks every 35-byte record and the NEXT/DONE count. A normal stop also requires EOF and the clean guest exit. Nonce generation and transport fidelity are external. |
| Structured jobs | [`Online.workloads`](../FormLang/Architecture/ServiceResidentWorkload.lean) starts with the canonical packet on a valid turn. With the right epoch and enough fuel the live guest returns the set-bit count or number of differing bit positions without wrapping. A refusal preserves that account and invokes no guest. This does not prove the host JSON parser or UID mapping. |
| Before ACK and at NEXT | [`Publication.sanitized`](../FormLang/Architecture/ServiceResidentAt.lean) clears the selected packet, guest arena and staging buffer while retaining unserved packets. [`Online.vacant`](../FormLang/Architecture/ServiceResidentBoundary.lean) gives clean staging, a fresh arena and all 16 rows empty before the next batch. This concerns modeled RAM, not the entire stack, registers or physical remnants. |
| Isolation and failure | `Execution.at_paid` covers the selected job, live guest instruction and attempted operand boundaries, zero, one or two modeled timer interruptions and return. A third delivered tick can instead retire it before publication with its debit intact **until** the terminal wipe. This is not a refund or a continuation after fatal failure. |
| Memory | Checked pages confine permitted user walks. [Controller entry through READY echo](#interleaved-controller-traffic) and [shared cleanup](#checked-traffic-during-cleanup) admit complete sequential effective requests and walks between modeled CPU steps, with no bypass or races and protection of [0x100000, 0x800000). It is not an IOMMU implementation or a claim about arbitrary DMA during every service step. |
| Shutdown | Under the stated serial supply, `Execution.shutdown` links the last sampled status to the last byte, saved frame, return and clean wipe. The terminal plan has 10,243 qword stores and 10,240 readback probes. Three scalar clears are not read back. The erasure lower bounds assume bounded contiguous transfers, all-dirty memory or fresh residue detection, not physical remanence. |

### Linked scheduler setup

[Grant.execute_linked](../FormLang/Architecture/ServiceResidentReview.lean)
returns the checked stream and [Prime.setup](../FormLang/Architecture/ServiceResidentPrime.lean)
from **one** post-probe state. Starting at the CALL at `0x1003d5`, the
[projected path](../FormLang/Architecture/ServiceResidentPrimePath.lean)
fetches the linked instructions from the evolving RAM. It pushes the return
address, clears all 512 scheduler words, sets the cursor to record 15,
links all 16 owners including the wrap to zero, and sets the greeting pointer.
The first greeting instruction at `0x11e1e2` is reached after exactly
**1,419 projected steps**. This is a window endpoint, not a processor halt.

Every [cut](../FormLang/Architecture/ServiceResidentPrimeBound.lean) resumes
from its actual RAM. Writes are confined to the return slot and aligned
scheduler words. For equal fuel, PC and stack pointer agree across arbitrary
starting data. The [page checks](../FormLang/Architecture/ServiceResidentPrimeWalk.lean)
use separate fresh supervisor walks under both roots. They do not assert
a physical TLB state or model intervening DMA. The [handoff](../FormLang/Architecture/ServiceResidentPrimeHandoff.lean)
feeds that same RAM to early header handling or the valid header and callee
spills. Neither branch needs another CALL or ring installation. These are
projected state equalities, not execution of every later C instruction.

### Linked greeting

[Grant.execute_serial](../FormLang/Architecture/ServiceResidentReview.lean)
uses that same boot for every controller input, status stream and receive
tape. It guarantees a receipt for each supported turn horizon. For **every**
receipt, [Hello.linked](../FormLang/Architecture/ServiceResidentHello.lean)
runs the UART greeting from the installed ring and actual return slot.
The status reads start at sample zero. A line error takes priority over a
ready bit. One million consecutive misses on any byte also cause refusal.

* Success writes exactly `FORM16\n`, then reaches nonce intake at `0x11e21d`.
  Counting from the controller CALL, this takes **1,517 to 56,001,461**
  modeled instructions, including scheduler setup.
* Failure accounts for the entire receipt: a strict prefix of the greeting,
  no RX bytes and no later samples. The near RET enters the [refusal cleanup](#linked-terminal-cleanup)
  and reaches its first debug OUT in **21,950 to 56,021,982** instructions
  from the same CALL, including 20,523 cleanup steps.

[Both upper bounds are attained](../FormLang/Architecture/ServiceResidentHello.lean)
with seven million status samples. Every [instruction cut](../FormLang/Architecture/ServiceResidentHelloTimeline.lean)
resumes without reinitializing state, and changing samples not yet read
cannot change that cut. These are fixed-model instruction counts, not
elapsed time, a delivery guarantee or execution of the rest of the controller.

### Linked nonce intake

[Grant.execute_input](../FormLang/Architecture/ServiceResidentReview.lean)
continues from the same CALL, not a fresh UART or memory image. If the
greeting succeeds, the [linked execution](../FormLang/Architecture/ServiceResidentNonceChain.lean)
reads the eight-byte nonce. Status reads advance the status cursor. Only
a data IN advances the RX cursor, and the following MOV commits that byte
to the word at `0x11b408`. The comparison reads the resulting word from RAM.

The [receipt report](../FormLang/Architecture/ServiceResidentNonceReport.lean)
relates only the bytes actually received to the input tape. There are at
most 15 million status samples through the greeting and nonce together.

* A complete nonzero word reaches `0x11e265` in **1,632 to 120,001,512**
  modeled instructions from the CALL. This is before the rest of the
  header frame is allocated. It does not authenticate the sender or
  establish that the rest of the header or any batch is accepted.
* A line error, a million consecutive misses on one byte, or a zero word
  ends the receipt without consuming later input. The actual stores agree
  with the rejected header's memory. RET and the 20,523-step refusal
  cleanup reach the first debug OUT in **22,050 to 120,022,037** instructions
  from the CALL. A failed greeting still consumes no RX bytes.

[Every cut](../FormLang/Architecture/ServiceResidentNonceTimeline.lean)
resumes from its own state. Changes to unread status samples or data cannot
alter that cut. For a checked offer and constant status `0x21`,
[Nonce.approved](../FormLang/Architecture/ServiceResidentNonce.lean)
proves exactly **1,632** steps, 15 status reads and eight data reads, with
any suffix. The [live word](../FormLang/Architecture/ServiceResidentNonceHandoff.lean)
can feed the existing controller continuation without reinstalling the
nonce. These are projected instruction counts, not hardware time bounds.

### Linked account enrollment

[Grant.execute_enrolled](../FormLang/Architecture/ServiceResidentEnroll.lean)
continues from the CALL to the first batch instruction at `0x11e428` or through
refusal cleanup to the debug OUT. The [125 fetch sites](../FormLang/Architecture/ServiceResidentEnrollSites.lean)
after the nonce include both error returns. The projected CPU reads the
mask, rejects zero, receives epoch and fuel for selected accounts, sends
READY and echoes the nonce. It saves the caller registers in live memory.
[Every cut](../FormLang/Architecture/ServiceResidentEnrollTimeline.lean) of
this run resumes in the same state and survives changes to unread status
and input. No readiness premise is needed to reach one of these endpoints.

For `N` selected accounts and `j` status reads from the CALL, success takes
**1,720 + 8j + 106N** projected instructions. The [minimum](../FormLang/Architecture/ServiceResidentEnrollLatency.lean)
is **1,960 + 234N**, attained exactly at `j = 30 + 16N`. Each extra sample
costs eight instructions. The full successful prefix costs at most
2,288,003,416 instructions. The [refusal bound](../FormLang/Architecture/ServiceResidentEnrollOutcome.lean)
is 2,288,023,933 including the 20,523-step cleanup. It also covers greeting
and nonce failures. [A failed prefix](../FormLang/Architecture/ServiceResidentEnrollLast.lean)
ends with cleared modeled RAM and status `0x11` at port `0xf4`, never a live
batch entry on the same tapes. These are not hardware time guarantees.

The [installed state](../FormLang/Architecture/ServiceResidentEnrollExecute.lean)
has the scheduler ring, the bank, all six saved registers, the return slot,
an empty staging area and the cleanup program. It retains the mask scratch
word and actual volatile registers. It is **not** replaced by a fresh
`Controller.start`. A later receipt may still wait for input or reject a
batch. On a [completed checked offer](../FormLang/Architecture/ServiceResidentEnrollDelayed.lean),
the remaining serial walk starts at the exact header cursor. The
[projected controller loop](../FormLang/Architecture/ServiceResidentEnrollComplete.lean)
uses that machine for the charged slices, all 16 final account rows,
last poll, RET and mapped 20,524-step cleanup entry. The same result
applies to [each checked restart](../FormLang/Architecture/ServiceResidentRestartLive.lean),
including delayed successful walks. The loop is still an effects model,
not a proof that all remaining C instructions execute.

### Linked first batch mask

[Grant.execute_masked](../FormLang/Architecture/ServiceResidentMask.lean)
starts the first two-byte batch mask at the actual post-READY machine,
including any page marks and permitted device writes made during enrollment.
The [53 instruction sites](../FormLang/Architecture/ServiceResidentMaskSites.lean)
cover 152 bytes starting at `0x11e428`. The two INs and their subsequent
stores are distinct cuts. [Every reached cut](../FormLang/Architecture/ServiceResidentMaskContract.lean)
keeps the controller frame outside the scratch word and idle stack.

A quiet low byte calls the idle routine. The model uses the pushed return
address, the interrupt entry and the restored register file, not a fresh
controller. It [distinguishes](../FormLang/Architecture/ServiceResidentMaskTotal.lean)
an indefinitely quiet UART with repeated wakes from a parked CPU missing
an enabled IRQ0. [Timer supply](../FormLang/Architecture/ServiceResidentMaskTime.lean)
requires separate input and fairness conditions. It does not imply a byte
will arrive. A line error, a high-byte timeout after 1,000,000 samples or
a disabled lane returns to the refusal path with a certificate for the
20,523-step cleanup on that memory.

For a stopped checked receipt, [one pair of poll boundaries](../FormLang/Architecture/ServiceResidentMaskChecked.lean)
works across every enrollment schedule at the header clock. With IRQ0 at
each low-byte miss, the selected mask is the requested mask. Zero starts
DONE at `0x11e989` and a nonempty subset starts lane selection at `0x11e4c0`.
The price for L low and H high samples is `36 + 8*(L-1) + 8*(H-1)` plus
4 when L exceeds one and 3 when H exceeds one. A whole idle excursion
counts as one projected tick. This is not a cycle bound. The nonempty
loop uses projected effects from that state. Device interleaving in this
proof ends at READY.

### Linked STOP and DONE

[Grant.execute_done](../FormLang/Architecture/ServiceResidentDone.lean)
connects the original CALL, READY, first mask and both transmit loops to
the shared return and mapped cleanup. In this fixed 64-bit projection, a
zero first mask sends `DONE` and the eight little-endian bytes of the live
accepted count at `0x11b400`. The count is zero before any batch. The
[response proof](../FormLang/Architecture/ServiceResidentDoneReply.lean)
retains the exact prefix sent on a line error or timeout. Success restores
the saved registers before the 20,524-step cleanup. A mask refusal or
short reply takes the 20,523-step failure cleanup. Both use the returned
RAM and prove the [final registers, memory and OUT](../FormLang/Architecture/ServiceResidentDoneEnd.lean).

For a stopped checked receipt with no batches, [termination is equivalent](../FormLang/Architecture/ServiceResidentDonePaid.lean)
to supplying each IRQ0 wake needed before the low mask byte. The same poll
positions, transmitted bytes and return cost hold after any permitted
enrollment interleaving. For arbitrary tapes, a missing wake leaves a last
defined cut. A perpetually quiet UART with continued wakes has arbitrarily
long prefixes. Neither is a completed STOP. [Finite exits](../FormLang/Architecture/ServiceResidentDoneClassify.lean)
have a unique clock and [every prefix replays](../FormLang/Architecture/ServiceResidentDoneReplay.lean)
when its consumed inputs are unchanged, including the stated IRQ boundary.

With every sample ready, the first STOP takes 36 ticks to reach DONE,
181 for the reply and return, then 20,524 for cleanup. From CALL this is
[22,701 + 234 × N](../FormLang/Architecture/ServiceResidentDoneFast.lean)
for N enrolled accounts. These are projected steps, not hardware cycles.
The first nonempty mask still ends this instruction proof at `0x11e4c0`.
No external operation is interleaved after READY in this proof.

### Device schedules through STOP

[Grant.execute_interleaved](../FormLang/Architecture/ServiceResidentInterleave.lean)
lets checked requests and page walks occur from CALL through the first
mask and either cleanup path. A pulse advances one CPU step or one
external action. An interrupt excursion, request or walk is indivisible
here. The [factorization](../FormLang/Architecture/ServiceResidentInterleaveFactor.lean)
keeps the actual marked RAM and ordered replies. At equal CPU counts,
[even different requests](../FormLang/Architecture/ServiceResidentInterleaveSeparate.lean)
preserve the reserved bytes, pending byte, serial cursors, output and
partial erase log. This does not assert hardware DMA isolation.

[Every raw tape](../FormLang/Architecture/ServiceResidentInterleavePaths.lean)
allows unlimited nonterminal CPU prefixes, parks at a last defined tick,
or has a unique completion tick. Only external actions can continue past
completion. For a [checked empty session](../FormLang/Architecture/ServiceResidentInterleaveStopped.lean),
a terminating schedule exists exactly when the required IRQ wakes are
supplied. At the exact cost every schedule gives the full reply and the
wipe of its own device image. A [nonempty first mask](../FormLang/Architecture/ServiceResidentInterleaveSearch.lean)
has the same wake condition. Its selected owner mask, remaining polls and
prepared controller use the marked state at `0x11e4c0`, without a reset.
The later batch body still uses projected controller effects.

### First submitted batch

[Grant.execute_submitted](../FormLang/Architecture/ServiceResidentSubmit.lean)
extends a checked, stopped receipt with a nonempty first batch. It uses the
same input suffix, status samples and interrupt supply as the mask proof.
When the required wakes are available, [delivery](../FormLang/Architecture/ServiceResidentSubmitDelivery.lean)
continues at `0x11e4c0` on the mixed image. The executable checks the PC at
the split. It does not reload the ELF or reset the UART cursors.

The [77 fetch sites](../FormLang/Architecture/ServiceResidentSubmitSites.lean)
cover the scan of 16 slots, the two length bytes, payload, tag and pending
flag, and the scheduler CALL. For each selected owner the payload has at
most 268 bytes. The [loaded state](../FormLang/Architecture/ServiceResidentSubmitLoaded.lean)
agrees with projected intake in **memory**, not by equality of machines.
It has both the pre-argument cut and the live push of `0x11e550` at
`0x11af88`, with PC `0x11ec40`. The [first pick](../FormLang/Architecture/ServiceResidentSubmitServed.lean)
uses the scheduler's explicit warm translation and accounts for both cache
updates made by the push. The first sweep uses the loaded rows once. The
remaining turns use the controller relation, with guest charges, all 16
account readbacks before wiping, and the mapped 20,524-step success cleanup.

[Every mixed cut](../FormLang/Architecture/ServiceResidentSubmitSegment.lean)
retains the ordered replies and the effect of the whole device history.
[Equal CPU time](../FormLang/Architecture/ServiceResidentSubmitCompare.lean)
preserves registers and protected bytes even for different requests. The
pre-argument view used for the sweep is [normalized](../FormLang/Architecture/ServiceResidentSubmitRebase.lean)
with the final device image. This does not move later device writes back in
time. There are no device pulses inside a projected instruction.

The [packet price](../FormLang/Architecture/ServiceResidentSubmitCost.lean)
is 119 plus 34 per selected row, two more per nonempty payload, 15 per
payload byte and eight per extra poll. From the initial CALL through the
probe entry the [minimum](../FormLang/Architecture/ServiceResidentSubmitTotal.lean)
is **2,115 + 234 per enrolled account + row and payload work**. It is
[attained](../FormLang/Architecture/ServiceResidentSubmitAttain.lean) at
status `0x21` for any IRQ supply and device-event order. These are projected
steps, not cycles. The first mask can wait indefinitely. Later turns still
use projected controller effects rather than full instruction coverage.

### Interrupted first batch

[Grant.execute_received](../FormLang/Architecture/ServiceResidentDecline.lean)
adds an [all-input contract](../FormLang/Architecture/ServiceResidentDeclineContract.lean)
to the same machine as the checked stream. At any mixed cut reaching the
nonempty branch it recovers the header and actual mask. It classifies the
packet bytes and status samples without assuming the remaining bytes arrive.
Completing a well-formed batch reaches the scheduler CALL. Packet validity
alone is **not** evidence of authorization or a completed job.

A [failure](../FormLang/Architecture/ServiceResidentDeclineFault.lean)
is a line error or timeout reading either length byte or the payload, or a
length above 268. [Earlier selected rows](../FormLang/Architecture/ServiceResidentDeclineTags.lean)
are already published. The failed row has tag zero. Its observed prefix
of at most 269 bytes is written starting after the tag, with the unread
suffix unchanged. [Replay](../FormLang/Architecture/ServiceResidentDeclineCausal.lean)
only requires the status samples and bytes read through that point and IRQ
agreement through the mask decision.

[Refusal](../FormLang/Architecture/ServiceResidentDeclineRefused.lean)
starts only at the exact intake stop at `0x11e450`. The zero return takes nine
steps and the mapped failure cleanup takes 20,523 more. The first and only
terminal CPU cut is **20,532 steps after the branch**. Each
[intermediate cut](../FormLang/Architecture/ServiceResidentDeclineExposure.lean)
has the exact wipe prefix on its current RAM and the ordered device replies.
The run can continue from that state. At OUT the reserved ranges are cleared
on the final device image. Only external events can continue after OUT.
The [bound](../FormLang/Architecture/ServiceResidentDeclineClock.lean) from
CALL is 34,560,094,060 plus eight times the status count at search entry.
This counts projected steps and does not bound an indefinitely idle mask.

### Continuous first dispatch

[Grant.execute_continuous](../FormLang/Architecture/ServiceResidentRelay.lean)
uses one [pulse list](../FormLang/Architecture/ServiceResidentRelayDefs.lean)
from the initial CALL. The current PC determines when to read the packet or
start returning. The caller supplies neither a schedule split nor an
intermediate machine. There is no extra tick at a handoff.

For arbitrary UART and interrupt tapes the
[trajectory](../FormLang/Architecture/ServiceResidentRelayPaths.lean)
either stays nonterminal for every finite prefix, blocks awaiting a missing
wake, or has an exact final CPU tick. The [last state](../FormLang/Architecture/ServiceResidentRelayContract.lean)
is a cleanup OUT with the reserved RAM wiped on the current device image,
or a loaded first scheduler probe at `0x11ec40`. Neither waiting nor a
successful packet parse implies service. Only device pulses can run past
these endpoints in this projection.

At [each cut](../FormLang/Architecture/ServiceResidentRelayFactor.lean)
the proof tracks pending input, sent bytes, partial erasure and ordered
device replies. With the same CPU count and device event sequence, moving
an event across CPU steps gives the same result. With different events,
[comparison](../FormLang/Architecture/ServiceResidentRelayCompare.lean)
preserves controller observations and reserved bytes, not exterior memory
or replies. A [continuation](../FormLang/Architecture/ServiceResidentRelayLimit.lean)
starts from the actual reached state.

For a reviewed stopped receipt, [empty STOP](../FormLang/Architecture/ServiceResidentRelayStopped.lean)
and [nonempty dispatch](../FormLang/Architecture/ServiceResidentRelayDelivery.lean)
reach their endpoints exactly when the required mask wakes are supplied.
The latter recovers the charge and projected sweep for the observed machine.
This is not instruction coverage of the remaining controller or a model of
concurrent activity within one CPU, interrupt or device step.

### Live scheduler return

[`Grant.execute_guarded`](../FormLang/Architecture/ServiceResidentGate.lean)
uses the observed first scheduler CALL from the same reviewed nonempty
stream. The [first delivery](../FormLang/Architecture/ServiceResidentGateFirst.lean)
starts at the CPU reached after native selection, RET to `0x11e550` and the
linked guard. This includes the cache effects of the stack push, cursor
and ready-flag accesses. From initial cursor 15, the first owner `i` needs
`i+1` probes. The native leaf, RET and guard together take exactly
`56 + 16*i` projected steps, from 56 to 296.

The [17 instructions](../FormLang/Architecture/ServiceResidentGateExact.lean)
test the found result, cursor range, alignment, membership in the outstanding
mask and the selected ready flag. With linked text, representable compared
words and the specified translations, failure reaches `0x11e77c` after 2,
6, 9, 13 or 16 steps. [Every earlier cut](../FormLang/Architecture/ServiceResidentGateSpec.lean)
leaves memory unchanged, including the rejecting cut. Success reaches
`0x11e5ad` by clearing just the ready word at `0x600400 + 32*i` from 1 to
0. The [poststate](../FormLang/Architecture/ServiceResidentGateTrace.lean)
retains the mask and puts the owner in RBP.

[Later hits](../FormLang/Architecture/ServiceResidentGateRounds.lean) use the
same instruction proof and preserve the code through projected delivery,
publication and later intake. The separate idle miss does not take this
guard. This is a refinement of the ordered sweep, **not** a continuous
CPU and device execution of the remaining controller. The warm translations,
projected service and publication steps, and later batch intakes remain
explicit boundaries. The fixture uses prepared return states, not an
observation of scheduler reachability on physical hardware.

### Live packet checks

[`Grant.execute_packets`](../FormLang/Architecture/ServiceResidentPacket.lean)
continues from the same reviewed scheduler return. The [joined runner](../FormLang/Architecture/ServiceResidentPacketChain.lean)
uses the current PC to fetch each instruction. It does not take a transition
tick or reload the packet after the flag clear. Before step 17 memory is
unchanged. [From step 17](../FormLang/Architecture/ServiceResidentPacketCut.lean)
the only change is the selected ready word. Every [defined cut](../FormLang/Architecture/ServiceResidentPacketExact.lean)
can resume for exactly the remaining steps to the first exit. The seven
[operand addresses](../FormLang/Architecture/ServiceResidentPacketIsolation.lean)
are the sequence counter or bytes in the selected 271-byte slot. This is
an address property, not a statement about adjacent words or cache lines.

The [general parser](../FormLang/Architecture/ServiceResidentPacketRoute.lean)
can exit after 2 instructions on an exhausted sequence or after 7 on a bad
tag. A [scheduled frame](../FormLang/Architecture/ServiceResidentPacketChecked.lean)
has room in the sequence and the packet tag. A short packet takes 15
instructions, inconsistent embedded length takes 24 and testing the mode
takes 27, including a bad mode. Malformed input reaches `0x11e805`. The
[corresponding delivery](../FormLang/Architecture/ServiceResidentPacketReject.lean)
rejects it without work or a bank change. On decode success the PC is
`0x11e63a` and the [actual operands](../FormLang/Architecture/ServiceResidentPacketDecoded.lean)
identify the request, not yet a grant to run it.

[Every entry](../FormLang/Architecture/ServiceResidentPacketHistory.lean) is
paired in order with its own post-clear CPU, even for repeated owners.
The parser preserves the live controller invariant and projected decision.
The first selector, RET, guard and parser take `56 + 16*i` plus the frame's
15, 24 or 27 steps. This excludes the selector CALL. The proof does not
execute the rest of admission, service, publication or later intake as one
continuous instruction stream.

### Live account decisions

[`Issue.Execution.run`](../FormLang/Architecture/ServiceResidentIssueExecution.lean)
follows the guard, packet parser and account decision from the same scheduler
return. A malformed frame skips the scratch writes and leaves memory as it
was after the ready flag was cleared. For a decoded request the controller
reconstructs the epoch from eight bytes. A paid request uses two separate
stores: [one instruction before the debit](../FormLang/Architecture/ServiceResidentIssueDebit.lean)
the selected epoch has advanced but fuel is unchanged. Both stores preserve
every other account.

The [projected path](../FormLang/Architecture/ServiceResidentIssueCost.lean)
takes 34 to 127 instructions, reaching 127 exactly when the request runs.
[`Issue.settle`](../FormLang/Architecture/ServiceResidentIssueSettle.lean)
connects that decision to service and the projected reply for the same
delivery. The [fixture](../scripts/kernel/Check.lean) checks owners 0 and 15
with the high bit set in every epoch byte. It covers payment, cancellation,
stale and terminal epochs, insufficient fuel, the cut between stores and four
instruction mutations.

### From first intake to shutdown

[`Grant.execute_issued`](../FormLang/Architecture/ServiceResidentIssue.lean)
starts from the boot image and a reviewed stream. For a nonempty stream
with a stopped receipt, the [dispatch proof](../FormLang/Architecture/ServiceResidentIssueDispatch.lean)
applies to any mixed schedule that reaches the terminal first CALL. The
receipt alone does not guarantee that an idle CPU receives an interrupt.

The [first sweep](../FormLang/Architecture/ServiceResidentIssueComplete.lean)
uses the packets already loaded. Each next selection starts on the CPU
returned by the previous service and publication. [Later batches](../FormLang/Architecture/ServiceResidentIssueDrain.lean)
load on the machine returned by the preceding idle selector. There is no
second first intake or reset between batches. The proof equates the guest
invoice with the earlier projection, not the two final CPUs.

Use [`Result.atIndex`](../FormLang/Architecture/ServiceResidentIssueActual.lean)
to select an occurrence even when an owner repeats. At every [admission
cut](../FormLang/Architecture/ServiceResidentIssueCutSafe.lean) execution
resumes for exactly the remaining steps. Before step 17 no words change.
Relative to the post-clear CPU, later writes are confined to two scratch
words and the selected epoch and fuel. Each completed publication has a
sanitized slot. The [same trace](../FormLang/Architecture/ServiceResidentIssueReport.lean)
supplies the ordered prices, final balances, last poll, RET and the mapped
20,524-step cleanup certificate. Later intake, outgoing I/O and scheduler
continuation still use projected effects, not continuous C execution.

### From a paid decision to the guest CALL

Apply [`Issue.Result.transfers`](../FormLang/Architecture/ServiceResidentTransfer.lean)
to that same dispatch result. Each receipt starts at the guard after the
scheduler RET. The [driver](../FormLang/Architecture/ServiceResidentTransferDrive.lean)
follows PCs through parsing and payment. Rejection and cancellation stop at
`0x11e80a` without staging. On payment, the next instruction is fetched from
the reached RAM at `0x11e6cb`. The callee at `0x10040f` is the input to the
[recorded invocation and reset](../FormLang/Architecture/ServiceResidentTransferGuest.lean),
not a newly initialized CPU.

At every [cut](../FormLang/Architecture/ServiceResidentTransferCuts.lean),
execution resumes for exactly the remaining instructions. During staging,
[loads](../FormLang/Architecture/ServiceResidentTransferReadback.lean) see
only the selected packet's input and declared code bytes. [Between MOVZX
and the word store](../FormLang/Architecture/ServiceResidentTransferBoundary.lean)
the destination still contains its old word. The epoch and fuel
[stay committed](../FormLang/Architecture/ServiceResidentTransferBank.lean).
Writes are confined to the declared staging words, three spill cells and the
return slot. The proof concerns byte operands and qword updates in the fixed
64-bit model, not cache-line reads, interrupt timing or physical erasure.

The guard-to-endpoint count is **34 to 1,420 projected instructions**.
Payment takes 127 through the debit, then 12 for empty code or `13 + 5*n`
for `n > 0`. Only a paid 256-byte program takes 1,420. The
[service invoice](../FormLang/Architecture/ServiceResidentTransferInvoice.lean)
already includes staging. Add only the remaining guest and reset costs to
this longer controller count.

### Live post-guest reset

[`Issue.Dispatch.reclaimed`](../FormLang/Architecture/ServiceResidentReclaim.lean)
uses the boot and terminal relay witnesses of the issued stream. Each paid
entry keeps its own device index, guest return, response and invoice, even
when several entries have the same owner. Rejected and cancelled entries
retain their no-call receipts. No separate reset image is assumed per job.

The [live driver](../FormLang/Architecture/ServiceResidentReclaimDrive.lean)
starts at `0x11e713` after the invocation's explicit cache preparation.
It takes **4,126 projected instructions** to reach the answer test at
`0x11ea01`: five through CALL, 2,835 in the reset body, one translated
RET, five reload and jump instructions, and 1,280 readback instructions.
This is the reset already counted in the service invoice, not an extra cost.
The [path certificate](../FormLang/Architecture/ServiceResidentReclaimWhole.lean)
uses the same CPU and RAM at each boundary. At every [defined cut](../FormLang/Architecture/ServiceResidentReclaimObserve.lean)
the remaining steps resume from that state. The [backend accesses](../FormLang/Architecture/ServiceResidentReclaimBoundary.lean)
before RET stay in six save slots or the staging area. The caller also
writes two spills and the return slot.

At [tick `20 + 11*i`](../FormLang/Architecture/ServiceResidentReclaimErasure.lean)
word `i` of the 256-word staging area becomes zero. Each byte keeps its
entry value before its word's store. All 2,048 bytes are zero by tick
2,825, and not earlier if the last word was dirty. Starting instead at
readback with a first dirty word at `i` [reaches refusal](../FormLang/Architecture/ServiceResidentReclaimFailure.lean)
in `5*i + 4` steps and cannot reach the answer test. This is a separate
input to the readback loop, not a reachable fault on the certified path.
The proof concerns the sequential projection, not physical erasure, arbitrary
interrupts during cleanup, or execution of the following C instructions.

### Live answer and packed slot clearing

[`Issue.Dispatch.answered`](../FormLang/Architecture/ServiceResidentAnswer.lean)
keeps the same ordered admissions, devices, guest returns and service costs.
A rejected or cancelled request enters the clear loop directly. A paid
request [checks the returned pair](../FormLang/Architecture/ServiceResidentAnswerLink.lean)
at `0x11ea01`: `(0,0)` encodes invalid in six instructions, and `(1,v)` with
`v < 256` encodes a result in nine. Starting there instead with a
[malformed pair](../FormLang/Architecture/ServiceResidentAnswerRefusal.lean)
reaches `0x11e77c` in four or six instructions with unchanged RAM. That
negative control does not assert a faulty return from a verified guest.

Count from the first multiply at `0x11e80a`. The [byte stores](../FormLang/Architecture/ServiceResidentAnswerTiming.lean)
clear offset 0 at tick 2, then offsets `1 + 2*i` and `2 + 2*i` at ticks
`6 + 5*i` and `8 + 5*i` for `i < 135`. The entire 271-byte slot is
[clean by tick 678](../FormLang/Architecture/ServiceResidentAnswerEarly.lean),
not earlier if its last byte was dirty. At [every cut](../FormLang/Architecture/ServiceResidentAnswerService.lean)
other slots retain their bytes even across a shared word. Staging stays
zero and the account bank, nonce and guest freshness are preserved.
The [sequence word](../FormLang/Architecture/ServiceResidentAnswerPrefix.lean)
changes only at tick 681, modulo 2^64. The reached CPU at `0x11e848`
contains the [35-byte reply and its 17-byte ticket](../FormLang/Architecture/ServiceResidentAnswerAtWire.lean)
in live registers and memory.

[Answer accounting](../FormLang/Architecture/ServiceResidentAnswerRate.lean)
adds 681, 687 or 690 instructions per entry. The counted scheduler, gate,
packet, admission and answer work totals 1,033–13,975 projected instructions
per batch, plus the existing service bill once. This excludes UART traffic,
startup and shutdown, and does not bound elapsed time.

### Sending the 35-byte reply

Given startup and an approved nonempty dispatch whose relay reached the
scheduler CALL, [Dispatch.transmitted](../FormLang/Architecture/ServiceResidentTransmit.lean)
pairs each issued CPU with its [chronological slot](../FormLang/Architecture/ServiceResidentTransmitIndex.lean),
not just its owner. This works for repeat owners. Both UART ports come from
the preceding trace. From `0x11e848` the code sends nonce, sequence, owner,
tag, value, post-epoch and fuel in order, with little-endian words.

For any status stream, the [first exit](../FormLang/Architecture/ServiceResidentTransmitOutcome.lean)
reaches ACK setup at `0x11ea31` with all 35 bytes, or the failure epilogue
at `0x11e77c` with a strict prefix. [Success costs](../FormLang/Architecture/ServiceResidentTransmitLimits.lean)
`8 × status reads + 209` projected steps (489–280000209); failure costs
8–280000205. A first-poll error beats ready in 8 steps. A million quiet
polls on the first byte take 8000003. Neither needs a fairness assumption.
Every [cut](../FormLang/Architecture/ServiceResidentTransmitReplay.lean) resumes with
exactly the remaining steps. Replay needs only the statuses already read.
[Memory, sanitized slots, accounts and the ticket](../FormLang/Architecture/ServiceResidentTransmitSent.lean)
are preserved throughout. [Controls](../scripts/kernel/Check.lean) cover owners
0 and 15, resumption, port changes and faults.

### Checking the 17-byte ACK

[Dispatch.acknowledged](../FormLang/Architecture/ServiceResidentEcho.lean)
starts each ACK on the CPU reached by the corresponding send. It uses the
same status cursor and the receive tape offered at launch. The
[intervals](../FormLang/Architecture/ServiceResidentEchoSeparate.lean) for
different occurrences do not overlap, even when an owner repeats. The
reader compares the eight-byte nonce, eight-byte sequence and one-byte
owner in order. A short read or the [first mismatched field](../FormLang/Architecture/ServiceResidentEchoCases.lean)
ends the attempt at `0x11e77c` without clearing the owner bit.

On success the [penultimate instruction](../FormLang/Architecture/ServiceResidentEchoVisibility.lean)
clears the bit. The final branch goes to `0x11e541` if another owner remains,
otherwise to `0x11eb05`. [Every prefix](../FormLang/Architecture/ServiceResidentEchoAlternative.lean)
preserves the sanitized slots, accounts and bytes already sent. Replaying
[the reply and an ACK prefix](../FormLang/Architecture/ServiceResidentEchoDuplex.lean)
requires agreement only on the statuses and data already consumed.
These are per-occurrence instruction paths, not proof of physical delivery
or continuous execution of the controller between occurrences.

[Success](../FormLang/Architecture/ServiceResidentEchoClock.lean) costs
`8 × polls + 148 + 3 × delayed helper bytes` (284–136000175 instructions).
At most nine bytes use the helper. [Refusal](../FormLang/Architecture/ServiceResidentEchoReject.lean)
costs 9–136000169. A first-poll line error costs 9; silence on the first
byte costs 8000004. [Both extremes](../FormLang/Architecture/ServiceResidentEchoSharp.lean)
have symbolic execution witnesses, including a wrong last byte after
17 million polls.

### A reply through release or cleanup

[Dispatch.dialogue](../FormLang/Architecture/ServiceResidentRefusal.lean)
uses the same issued schedule. For [each occurrence](../FormLang/Architecture/ServiceResidentRefusalSeries.lean),
start at its published CPU, status and receive cursors, and prior output.
The [runner](../FormLang/Architecture/ServiceResidentRefusalRun.lean) counts
one instruction at a time, with no extra step between TX and ACK.
[Release](../FormLang/Architecture/ServiceResidentRefusalMatch.lean) occurs
exactly when the send completes and the reader consumes a matching ticket
on that same status stream. This is a byte comparison, not authentication.

Either failure takes two instructions starting at `0x11e77c`, nine through RET,
then 20,523 through the [mapped wipe and failure OUT](../FormLang/Architecture/ServiceResidentRefusalEnd.lean).
The return preserves the RAM at the failure, not a reset copy. At
[any cut](../FormLang/Architecture/ServiceResidentRefusalPrefix.lean),
replay needs only the consumed status and receive intervals. The original
suffix resumes on the same state. At most 52 million statuses and 17 input
bytes have been read, and the new output is a prefix of the 35-byte reply.
During cleanup the [frozen RET state](../FormLang/Architecture/ServiceResidentRefusalView.lean)
is the input to the wipe. The store history gives the **current** RAM;
all 10,243 clears precede the first probe.

| From reply entry | Minimum projected instructions | Maximum |
| --- | ---: | ---: |
| ACK and release | 773 | 416,000,384 |
| Refusal through OUT | 20,542 | 416,020,912 |

The [bounds](../FormLang/Architecture/ServiceResidentRefusalClock.lean) need
no fairness assumption. A [first line error](../FormLang/Architecture/ServiceResidentRefusalMinimum.lean)
attains the refusal minimum; first-byte silence costs 8,020,537.
[Both maxima](../FormLang/Architecture/ServiceResidentRefusalSharp.lean)
use one status stream with every byte ready on its millionth poll. A wrong
last owner byte triggers the longer cleanup path. These are local input
choices after publication, not boot reachability or wall-clock bounds.

### Selecting again from the acknowledged CPU

[Dispatch.successors](../FormLang/Architecture/ServiceResidentAdvance.lean)
pairs every issued reply with its next scheduler call **within that batch**.
[Look up by position](../FormLang/Architecture/ServiceResidentAdvanceAligned.lean),
not by owner: the same owner can appear in later batches. The
[clock](../FormLang/Architecture/ServiceResidentAdvanceClock.lean) starts at
publication. The final ACK branch enters selection without an extra tick;
a failed send or ACK instead takes the return and wipe above.

The [caller](../FormLang/Architecture/ServiceResidentAdvanceRun.lean) checks
the 175 linked selector bytes at CALL, applies the scheduler's explicit
cache and translation preparation, and takes the RET address from the
stack. The [leaf proof](../FormLang/Architecture/ServiceResidentAdvanceLeaf.lean)
confines writes to six save cells and the ring cursor.

* With another request pending, [the next owner](../FormLang/Architecture/ServiceResidentAdvancePosition.lean)
  lies 1–15 probes ahead modulo 16. Its flag stays set until the last
  guard instruction. Reaching `0x11e5ad` costs `43 + 16 × probes` steps
  after ACK. [Admission](../FormLang/Architecture/ServiceResidentAdvanceNext.lean)
  can resume from that CPU using the live accounts.
* A [drained batch](../FormLang/Architecture/ServiceResidentAdvanceDrained.lean)
  takes 16 probes and 286 steps, preserving the cursor. At `0x11eb26`
  the payload is `NEXT` followed by the eight-byte little-endian sequence.
  The clock stops before sending it.

[Every cut](../FormLang/Architecture/ServiceResidentAdvancePrefix.lean)
resumes with exactly the remaining steps. Selection preserves the wire
cursors, output, cleared slot and account words. Replay needs only the
input consumed so far. The [bounds](../FormLang/Architecture/ServiceResidentAdvanceBounds.lean)
from publication are 832–416,000,667 steps to another guard or
1,059–416,000,670 to the NEXT writer. These are per-occurrence projected
instructions, not elapsed time or a continuous session trace. The selector
and guard overlap existing control charges; do not add them twice.

### Sending NEXT after the last acknowledgment

[Dispatch.notified](../FormLang/Architecture/ServiceResidentNotify.lean)
uses the same schedule for the reply, ACK and any NEXT. The
[indexed row](../FormLang/Architecture/ServiceResidentNotifySeries.lean)
keeps the original probe, receipt and successor. With work pending, the
[extended clock](../FormLang/Architecture/ServiceResidentNotifyClock.lean)
still ends at the next guard. When the selector finds no work, this clock
continues from its returned CPU without another tick or a fresh tape.

On the [approved path](../FormLang/Architecture/ServiceResidentNotifyScheduled.lean)
the writer loads the four linked marker bytes and the live eight-byte
sequence, then reaches the mask reader at `0x11e428`. It preserves the
receive cursor. A failed write keeps the emitted prefix, jumps directly
to the nine-step epilogue and takes the 20,523-step
[refusal wipe](../FormLang/Architecture/ServiceResidentNotifyErase.lean).
[Every prefix](../FormLang/Architecture/ServiceResidentNotifyAll.lean)
resumes with its exact remaining budget. Replay requires agreement only
on consumed samples. During the wipe the CPU view is the frozen input;
the ordered store history describes the changing RAM.

[From publication](../FormLang/Architecture/ServiceResidentNotifyBounds.lean),
a drained success takes 1,232–512,000,747 projected instructions.
The [longest refusal](../FormLang/Architecture/ServiceResidentNotifyMaximum.lean)
takes 512,021,272, including cleanup: the last NEXT byte times out after
11 were emitted. These local extrema preserve earlier tape history. They
are not hardware timings or a proof of one continuous run across batches.

### Reading the next mask and closing a session

[Dispatch.renewed](../FormLang/Architecture/ServiceResidentRenew.lean)
indexes the replies and their returned CPUs on one approved schedule.
After a complete NEXT, the projection reads the next mask from the same
input cursor. A permitted nonzero mask reaches the
[search loop](../FormLang/Architecture/ServiceResidentRenewSearch.lean)
with the live account bank, scheduler cursor and clean staging area.
Authorization here is relative to the live allowed mask. This result
stops at search, before intake of the next batch.

On the [last indexed reply](../FormLang/Architecture/ServiceResidentRenewSession.lean),
the approved suffix contains STOP and a 12-byte DONE with the total
number of entries, even when owners repeat. The projected terminal state
exists **if and only if** the idle reader gets a wake for each quiet
low-byte poll. At that state the input, output and final status cursor
match the original schedule, and the successful wipe has reached OUT.
From this publication through OUT, [the minimum](../FormLang/Architecture/ServiceResidentRenewCharge.lean)
is 21,973 instructions, exactly when there are 78 status reads. With `p`
reads, successful shutdown costs at most `8p + 21383` instructions.
A projected wake does not bound physical interrupt latency.

[Every defined prefix](../FormLang/Architecture/ServiceResidentRenewPrefix.lean)
on arbitrary tapes has a replayable view, including a missing wake or
indefinite silence. Neither case implies cleanup. A terminal refusal or
success has [erased RAM and registers](../FormLang/Architecture/ServiceResidentRenewErase.lean)
within the cleanup scope below. These are results from each publication,
not a continuous execution from boot across multiple batches.

### Which owners may start another batch?

[Dispatch.permitted](../FormLang/Architecture/ServiceResidentPermit.lean)
tracks the header's enabled mask through every indexed service, including
repeated owners. The same value reaches R15 after ACK and NEXT. This
checks permissions relative to the loaded header; it does not establish
who supplied it.

Starting at a drained publication, [packet search](../FormLang/Architecture/ServiceResidentPermitSearch.lean)
is reachable exactly when the response, ACK and NEXT complete, both mask
bytes are read with the required wakes, and the requested set is a
nonempty subset of the enabled owners. The two bytes come immediately
after that ACK. One unapproved bit excludes search at every clock, even
when other requested bits are allowed. If both bytes arrive, that
[refusal](../FormLang/Architecture/ServiceResidentPermitFail.lean)
costs nine more instructions than the accepting mask path and 20,523
for cleanup. The approved [last row](../FormLang/Architecture/ServiceResidentPermitClosing.lean)
requests zero, so it cannot start another batch.

The [earliest search](../FormLang/Architecture/ServiceResidentPermitPrice.lean)
is 1,268 projected instructions from publication, exactly at 66 status
reads. It retains the [registers](../FormLang/Architecture/ServiceResidentPermitRegisters.lean),
[account bank and cursors](../FormLang/Architecture/ServiceResidentPermitState.lean)
needed for intake. This is not a physical latency bound.

### Refilling the next batch without a reset

For a drained [dispatch occurrence](../FormLang/Architecture/ServiceResidentRefill.lean),
the live publication clock now continues to the next scheduler CALL or
through teardown. [Reaching the CALL](../FormLang/Architecture/ServiceResidentRefillOffer.lean)
is equivalent to finishing NEXT, reading an authorized nonzero mask and
accepting its packet frames at the original tape offsets. STOP cannot
enter the packet reader. The [first selection](../FormLang/Architecture/ServiceResidentRefillPick.lean)
starts after the last served owner and wraps within 16 probes. The bank,
sequence, timer and scheduler position come from the returned CPU, not a
new installation. Framing alone does not guarantee that a request will
be funded or that its successor sequence will fit.

[Every defined cut](../FormLang/Architecture/ServiceResidentRefillPrefix.lean)
can be replayed on tapes that agree only over the consumed intervals.
Intake may overwrite previous packet slots; it keeps the execution stage
clear and the accounts intact. A scrub snapshot denotes its frozen input,
with ordered stores describing the live RAM. On the packet side of the
permission check, at most 4,320 data bytes and 4,320,000,000 status samples
are read. [Within 34,560,090,532 projected instructions](../FormLang/Architecture/ServiceResidentRefillBound.lean)
the reader reaches the CALL or finishes failure cleanup. That bound starts
**after** the mask check, not at publication: the low byte may still wait
forever. From publication, a successful CALL takes at least [1,421 steps](../FormLang/Architecture/ServiceResidentRefillTime.lean).
These are fixed 64-bit projection results, not hardware times or a proof
of continuous execution across arbitrary batches.

### Selecting from a refilled batch

[Repeat.atIndex](../FormLang/Architecture/ServiceResidentRepeat.lean) starts
at the reply publication that drained a scheduled round. On the same clock,
[the next admission decision](../FormLang/Architecture/ServiceResidentRepeatService.lean)
is reachable exactly when the stream completes NEXT, supplies an allowed
nonzero mask and its frames, and the next sequence number fits. This is a
decision, **not** a promise to run the guest: malformed, canceled and
unfunded requests can all end here. The low mask byte can still wait
forever, or stop making progress for lack of a wake.

From the returned CALL state, selection takes `40 + 16 × probes` steps with
1–16 probes. The two argument loads and CALL are already paid for. With
sequence space, [selection and admission](../FormLang/Architecture/ServiceResidentRepeatSpan.lean)
take 73–406 steps in total. At the maximum count the compare refuses
before admission. The extra 20,536 steps after selection include the
compare, failure edge, return and 20,523-step mapped wipe through failure
OUT. [Each defined prefix](../FormLang/Architecture/ServiceResidentRepeatCuts.lean)
protects the other accounts and can be replayed using only consumed input.
After CALL, the remaining projected steps need no further device inputs.
During cleanup the snapshot is the input to the wipe, not its current RAM.

The separate [batch replay](../FormLang/Architecture/ServiceResidentRepeatReplay.lean)
settles [exactly](../FormLang/Architecture/ServiceResidentRepeatVolume.lean)
`min(submitted, 2^64 − 1 − count)` entries in cyclic order. It charges no
service for an unrepresentable entry. This uses the controller's modeled
publication and completion between slots. It does not put all those slots,
subsequent guest runs or replies on the joined clock. The proof is about
the fixed 64-bit projection, not C reachability, hardware timing or
physical cache isolation.

### Publishing after the refill

[Resume.atIndex](../FormLang/Architecture/ServiceResidentResume.lean) uses
the boot and intake that produced the original dispatch. At a round-ending
reply it classifies every subsequent tape: early return and wipe, a new
reply attempt, or an unbounded or blocked first-mask wait. The new attempt
requires exactly the same successful refill and available sequence number
as the decision above. It does **not** require a successful ACK or enough
sequence numbers to finish the new batch.

[Controller execution](../FormLang/Architecture/ServiceResidentResumeDelivery.lean)
continues from the selected CPU. A refusal or cancellation goes straight
to the 681-step writer. A paid call stops at guest entry. Only a matching
[invocation and return](../FormLang/Architecture/ServiceResidentResumeJump.lean)
connect it to the second segment. This uses the projected guest charge
`steps + 3`, the reset entry view and the caller's raw table view after
4126 reset steps. The guest is not a single controller tick. The proof
checks the [first segment](../FormLang/Architecture/ServiceResidentResumePrefix.lean),
[return segment](../FormLang/Architecture/ServiceResidentResumeObserve.lean) and
[wire prefixes](../FormLang/Architecture/ServiceResidentResumeWireCut.lean)
separately, including word-by-word clearing and preservation of other accounts.

From the refill CALL target through [publication](../FormLang/Architecture/ServiceResidentResumePrice.lean)
the reference cost is 754–30913. A bypass costs at most 1086 and a paid
call at least 4994. Including the [wire attempt](../FormLang/Architecture/ServiceResidentResumeAccount.lean)
it is 1527–416051825, at most 416031297 on a good ACK. These bounds exclude
the preceding mask wait and intake. A [good ACK](../FormLang/Architecture/ServiceResidentResumeAck.lean)
requires the actual reply and ACK polls and matching bytes at the retained
cursor. It preserves the timer credit, settled accounts and pending tail.
Otherwise [failure OUT](../FormLang/Architecture/ServiceResidentResumeOutcome.lean)
follows cleanup. The tests use synthetic guest-entry and return inputs;
neither they nor these projected costs establish C reachability, physical
memory isolation or a deadline in seconds.

### Running the rest of a refilled batch

[Circulate.atIndex](../FormLang/Architecture/ServiceResidentCirculate.lean)
starts with the same boot and dispatch evidence as Resume. Once the live
mask and packet reads reach CALL, [batch](../FormLang/Architecture/ServiceResidentCirculateBatch.lean)
covers every scheduled reply until the first refusal, sequence exhaustion
or the entry to the NEXT writer. It needs neither a successful ACK nor
enough sequence numbers for the whole batch. Only a successful ACK
[passes the CPU, bank and cursors](../FormLang/Architecture/ServiceResidentCirculateLink.lean)
to another selection. No register or account table is reinstalled.

[Reaching NEXT](../FormLang/Architecture/ServiceResidentCirculateComplete.lean)
is equivalent to all of the following: the count plus the submitted
length fits in 64 bits, the reply and ACK polls succeed, and the 17 ACK
bytes for each entry match at the actual read cursor. The check says
nothing about unread bytes or who sent them. A failed exchange retains
the [published debit](../FormLang/Architecture/ServiceResidentCirculateDebit.lean);
a failed sequence comparison produces no new reply or debit. Both failures
lead to a scrubbed error OUT. The [per-owner result](../FormLang/Architecture/ServiceResidentCirculateIsolate.lean)
compares responses and balances at arbitrary publication prefixes given
equal starting credit and equal frames for that owner. It does not hide
the global sequence, schedule, timing or traffic.

[Every bill cut](../FormLang/Architecture/ServiceResidentCirculateAll.lean)
identifies the relevant selector, admission, service, response, wire or
terminal interval. Guest units are offsets within a certified reference
invocation. During teardown the view retains the scrub input; the store
trace describes the changing RAM. With `N` published rows, the
[projected charge](../FormLang/Architecture/ServiceResidentCirculatePrice.lean)
from CALL is at most `416031300 * N + 20835`. This counts at most one
terminal allowance. Including packet intake, the [16-slot bound](../FormLang/Architecture/ServiceResidentCirculateBudget.lean)
is 41,216,552,090. Neither bound includes the preceding mask wait or the
NEXT writer. The linked two-owner test continues from slot 15 to slot 0
and checks publication, clearing, matching and mismatched ACKs, a changed
instruction and the final selector miss. These are checks of the fixed
64-bit projection, not a hardware deadline or a C reachability result.

### Reusing the same resident across batches

[Roundtrip.atIndex](../FormLang/Architecture/ServiceResidentRoundtrip.lean)
starts at a drained occurrence of the dispatch above. If its exchange
fails, the machine takes the scrubbed error exit. Otherwise the returned
selector CPU enters NEXT. The continuation may use arbitrary inputs at the
absolute offsets of that publication. Once chosen, the status, data and
interrupt streams are shared across [every turn](../FormLang/Architecture/ServiceResidentRoundtripTurn.lean).
A turn sends NEXT, reads the new mask, and either stops, waits, or reads
packets and runs the next batch. Only another successful drain can start
another turn. No header, account, counter or CPU is reinstalled.

[One history](../FormLang/Architecture/ServiceResidentRoundtripHistory.lean)
covers all published rows, including a final failed exchange. Reconstructing
a bank at a batch boundary requires equality only on the 16 addressable slots.
[Fuel and epochs](../FormLang/Architecture/ServiceResidentRoundtripAccount.lean)
are checked against actual RAM at the two live endpoints. On every publication
prefix, [owner isolation](../FormLang/Architecture/ServiceResidentRoundtripIsolate.lean)
compares responses and balances for equal initial credit and equal frames
of that owner. It does not hide traffic, authenticate the caller, or protect
against rollback of this volatile state. On success the [output](../FormLang/Architecture/ServiceResidentRoundtripTraffic.lean)
ends in DONE with the cumulative serial, not the initial batch length.

The [finite horizon](../FormLang/Architecture/ServiceResidentRoundtripHorizon.lean)
follows from strict serial growth. From count `n`, at most `2^64 - n` turns
are possible including a final attempt. This is not a time bound: permanent
silence and a [missing wake](../FormLang/Architecture/ServiceResidentRoundtripIdle.lean)
are distinct non-exit cases. Each turn charges at most 41,312,552,167
projected units **outside** the variable mask and DONE clock. The
[cut theorem](../FormLang/Architecture/ServiceResidentRoundtripCut.lean)
locates each billed offset; guest units remain reference charges. The
linked regression continues the two-owner trace through NEXT, then checks
both STOP through RET and another packet CALL from the same reader, along
with a changed-opcode control. These are fixed 64-bit projection results,
not hardware timing, real-device erasure or C reachability guarantees.

### From the first byte to the last publication

[Bootstrap.execute](../FormLang/Architecture/ServiceResidentBootstrap.lean)
starts with the armed boot witness instead of an approved dispatch. The
initial pulse machine may wait indefinitely, park on a missing wake, or
reach a first stopping point. At that point it has either issued OUT with
[cleared CPU and RAM](../FormLang/Architecture/ServiceResidentBootstrapRelease.lean)
or reached the first scheduler CALL. The latter supplies the actual CPU,
stack, exterior overlay and absolute I/O cursors to the entire session.
The [consumed bytes](../FormLang/Architecture/ServiceResidentBootstrapInput.lean)
are precisely the header and first batch. Parsing this prefix does not
depend on later data and does not authenticate its sender.

The initial selector starts at cursor 15 with serial zero. For each
[publication position](../FormLang/Architecture/ServiceResidentBootstrapLocated.lean),
the selector input and the selected CPU hold the 16 balances obtained by
replaying **all** preceding entries from the header. A publication with a
failed ACK counts; an exhausted serial check does not. The same history
establishes [per-owner isolation](../FormLang/Architecture/ServiceResidentBootstrapIsolate.lean)
at every publication prefix, not secrecy of timing or wire traffic. On a
successful stop the [transcript](../FormLang/Architecture/ServiceResidentBootstrapTranscript.lean)
includes the banner, nonce, replies, NEXT messages and final cumulative DONE.

[Every billed offset](../FormLang/Architecture/ServiceResidentBootstrapCut.lean)
is covered without paying for the initial CALL twice. The
[bound](../FormLang/Architecture/ServiceResidentBootstrapBudget.lean) is
43,504,555,506 units plus 41,312,552,167 per later turn, **plus** the
initial mask and subsequent mask/stop costs. There are fewer than `2^64`
later turns; this does not bound the wait for a mask byte. Guest work is
charged at reference cost. Interleaved exterior pulses are modeled through
the initial CALL, not throughout later service. The ELF regression follows
a mixed pulse trace through that CALL, an owner-0 bypass, publication and
ACK with unchanged balances and owner 15 still pending. Separate fixtures
exercise subsequent batches and STOP. These are fixed 64-bit projection
checks, not hardware or C reachability claims.

### When does the resident reach OUT?

[Responsive.execute](../FormLang/Architecture/ServiceResidentResponsive.lean)
adds a conditional progress result to the unconditional classification.
It needs two properties of the status and interrupt tapes:

- Starting at every status offset, a sample eventually indicates RX data
  or a line error. There is no fixed limit on this delay.
- At each clean RX miss the interrupt supply offers enabled vector 32.
  No offer is required at other offsets.

A line error counts as a response, **not** a successful request. The
[first boundary](../FormLang/Architecture/ServiceResidentResponsiveStart.lean)
is finite. Every [executed pulse prefix](../FormLang/Architecture/ServiceResidentResponsiveTail.lean)
can continue from its live CPU with the remaining CPU ticks and any ordered
exterior events in that suffix. Both early failure and later service reach
[OUT with cleared RAM, flags and registers](../FormLang/Architecture/ServiceResidentResponsiveExit.lean)
as specified by the fixed projection. This is not a promise that an
external scheduler will provide those ticks.

If at most `C` successive status samples are clean RX misses, put
`P = 8*C + 8,000,035`. With `m` later turns, [the full service charge](../FormLang/Architecture/ServiceResidentResponsiveLedger.lean)
is at most `43,504,555,506 + 41,312,552,167*m + (m+1)*P + 96,000,085`.
Only the last turn can pay for DONE. Substituting `2^64-1` for `m` also
covers early exits. These are projected units, not elapsed hardware time.

[Counterexamples](../FormLang/Architecture/ServiceResidentResponsiveMissing.lean)
show why both conditions matter: even one clean miss can park without a
wake, and IRQ offers cannot fix permanent UART silence. Even responsive
inputs admit [arbitrarily long finite waits](../FormLang/Architecture/ServiceResidentResponsiveNoDeadline.lean).
The linked fixture tests two clean misses, selection at step 56, a line
error returning at 35, and a missing, disabled or wrong-vector second
wake blocking at step 19, all relative to entry into the mask reader.

### Which reviewed job paid for an actual publication?

[Conform.execute](../FormLang/Architecture/ServiceResidentConform.lean)
checks a private starting snapshot and an approved exchange schedule.
The resulting forecast is fixed **before** choosing the device tapes and
controller inputs. For a run that reaches the first scheduler CALL,
[compare](../FormLang/Architecture/ServiceResidentConformCheck.lean)
the forecast input with the actual receive data up to the smaller of the
forecast length and the absolute RX cursor. Status polls do not advance
that cursor. A failed comparison has a [first differing byte](../FormLang/Architecture/ServiceResidentConformMismatch.lean).
A passing comparison makes no assertion about unread bytes.

The [report](../FormLang/Architecture/ServiceResidentConformReport.lean)
recovers the header and the exact issued prefix of the forecast, including
response, serial and post-debit account. This covers a final publication
even if its transmission or ACK fails. It does not count unissued jobs.
[Each row](../FormLang/Architecture/ServiceResidentConformAuthorization.lean)
uses the grant at its owner's occurrence number, so repeated submissions
need no unique owner or unique payload. The same job fixes the selected
account, charged and published RAM values, price, ticket and cancellation
or guest reclaim. All 16 [pre-dispatch balances](../FormLang/Architecture/ServiceResidentConformPrefixes.lean)
reflect just the issued prefix; [other slots](../FormLang/Architecture/ServiceResidentConformForeign.lean)
are unchanged at publication.

A successful exit gives equality of the complete received bytes, sent
bytes and publication history. All 16 reviewed final balances are read
**before** scrub. Both exit statuses retain the CPU and RAM erasure result.
Approval alone neither guarantees successful delivery nor authenticates a
caller, a clock, a counter or durable storage. The proof is for the fixed
64-bit projection, not C or hardware reachability.

The linked mixed-owner fixture checks the stream predictor against actual
publication and ACK cuts, flips header, mask, packet and ACK bytes, and
checks shifted, truncated and unread suffix cases. This exercises byte
comparison; it does not present the synthetic packets as paid approvals.

### When does a reviewed conversation actually finish?

[Fulfill.execute](../FormLang/Architecture/ServiceResidentFulfill.lean)
starts with the same boot witness and private approval as Conform. It
fixes the forecast before the controller inputs. Offer its input bytes
followed by any suffix. On constant clean, ready status (0x21), any IRQ
tape works and the exact status count is the sum of the forecast input
and output lengths. No guest outcome or successful return is a premise.

For a delayed device, the [supply](../FormLang/Architecture/ServiceResidentFulfillSupply.lean)
is one successful poll walk through the scheduled operations, with an
enabled wake at the clean idle misses before each low mask byte. No
global fairness, future wake or uniform latency bound is assumed.
[Replacing unsampled status and later interrupts](../FormLang/Architecture/ServiceResidentFulfillFinite.lean)
preserves delivery. A failed poll, missing wake or changed consumed byte
need not satisfy this contract.

The [relay proof](../FormLang/Architecture/ServiceResidentFulfillExecute.lean)
handles every exterior pulse list at the exact handoff tick. An empty
schedule of batches sends DONE and exits directly. Otherwise the actual
first CALL continues through all batches, ACKs and NEXT markers without
reinstalling the CPU or resetting either tape. Every final run has a
[receipt](../FormLang/Architecture/ServiceResidentFulfillResult.lean):
exact publications, output and input length, per-occurrence review
evidence, the 16 final accounts at return, and a separate successful
scrubbed OUT. The accounts are not read back from cleared RAM.

The executable control checks one paid review, rejects altered initial
credit, a forged row and a changed retained copy, and checks predicted
ACK, STOP, DONE and unread-suffix boundaries. This is a development
check, not a hardware guest trace. Exterior traffic is joined through
the first handoff only. Later service uses the fixed 64-bit projection;
this is not an authentication, physical timing or C reachability claim.

### What can a checked device observe after the scheduler CALL?

[Fence.execute](../FormLang/Architecture/ServiceResidentFence.lean)
uses the same boot, input and service witnesses as Fulfill. Take the
ordered list of checked requests from the original pulse stream. Run
just those requests on the **incoming RAM**, without loading the ELF.
This is the reference for every exterior byte (outside the half-open
range [0x100000, 0x800000)) and every device reply. Page operations and
CPU ticks need not be present in that reference.

Through the first CALL or an early exit the device pulses are live.
After that handoff, [the cut relation](../FormLang/Architecture/ServiceResidentFenceCut.lean)
exposes the selector, admission, staging, reset, publication, reply,
NEXT, mask reader, resubmission and final selector paths. It uses the
actual acknowledged CPU for the next selection. A refused reply still
counts as a publication but cannot start another selection. During a
wipe the byte image includes the stores already issued, not just the
frozen input. A silent or parked reader is not a scrubbed exit.

At any of these cuts append a finite burst of checked reads and
writes. [Probes](../FormLang/Architecture/ServiceResidentFenceDeviceRun.lean)
proves that every reply and exterior byte matches the reference with
that burst appended, and every reserved byte keeps its value at the
cut. This permits comparing different service runs with the same
external requests and initial exterior, without equating private RAM.
On a successful or failed OUT the burst preserves all 13 fields of
[Cleared](../FormLang/Architecture/ServiceResidentWipeMemory.lean).

The executable control follows the 0x5a handoff byte through selection,
publication and ACK. It checks a denied straddling write, a denied read,
and a permitted exterior write whose 0x39 readback changes the comparison.
These are observations of the fixed model. They do not resume later CPU
work on the mutated snapshot, assign a machine state to each unit of a
guest reference charge, or establish physical device isolation.

### Which CPU executes each guest charge?

[Interrupt.execute](../FormLang/Architecture/ServiceResidentInterrupt.lean)
indexes the publications of that same boot by position, not owner. Even
a refused final reply has a position. A bypass has exactly zero service
charge. For a paid request [Charge](../FormLang/Architecture/ServiceResidentInterruptCharge.lean)
has a PC and CPU at offset k **iff** k is strictly below the billed
service. This covers staging, CALL, the live Invoke instructions, RET,
INT 129 and the 4,126-step reset. The total is between 4,163 and 16,960
reference units and at most 4,164 + 50 times the code length. It does
not count interrupt handlers, device latency or wall time.

[Visit](../FormLang/Architecture/ServiceResidentInterruptVisit.lean)
retains the selected device's actual zero, one or two continuing ticks.
A cut after k Invoke instructions includes all ticks at k, even two at
the same offset or at the pending RET. The token's remaining credit
plus the number already taken is three. The resumed CPU has live text,
private operand checks and inactive translation protections. On both
sides of each switch, at every charge and at the return,
[Observed](../FormLang/Architecture/ServiceResidentInterruptObservation.lean)
compares checked device bursts to the same incoming exterior as Fence.
This is a snapshot comparison, not continued execution after a device
write. A quiet continuation is possible, not a promise of future ticks.

The linked-byte control starts with synthetic post-shim registers and a
warm stack translation. Six steps, a zero cut and sixteen more agree with
22 direct steps on registers, stack slots, PC and an exterior sentinel.
It rejects continuing Invoke past the pending RET and catches a changed
second opcode. This checks the fixed 64-bit projection, not a physical
interrupt handler, C reachability or a guarantee of timer delivery.

### What if a timer expires before the next guest instruction?

[Expiration.execute](../FormLang/Architecture/ServiceResidentExpiration.lean)
keeps the actual paid row and both earlier switches. At a charged guest
cut, a raised timer retires instead of dispatching **iff** the plan has
already taken two deliveries. The first such cut is the second delivery's
offset, including coincident deliveries and the pending RET. This is an
alternative to the recorded suffix. The proof does not assert that a
timed-out invocation also returns, publishes or gets an ACK.

With a matching review, [Terms](../FormLang/Architecture/ServiceResidentExpirationTerms.lean)
identifies the reservation by its owner's position in the log. A cancel
skips the guest and uses 107 decision and 681 local answer steps. It
advances the epoch without spending fuel. Before erasure, a timeout
retains the paid debit, unrelated balances and the **previous** serial.
The 110 decision steps are separate from the bound of 33,353 for staging,
CALL, the interrupted guest prefix and failure cleanup. These are
reference counts, excluding handler cycles, scheduling and I/O latency.

Only the restored page-table view carries the mapped cleanup proof.
[Snapshot](../FormLang/Architecture/ServiceResidentExpirationSnapshot.lean)
compares live partial RAM and checked device replies with the same
incoming memory. The clearing stores finish after 10,254 CPU steps.
With faithful readback [cleanup can resume](../FormLang/Architecture/ServiceResidentExpirationResumption.lean)
from any defined prefix and reaches failure OUT at step 20,521. Arbitrary
readback may block after clearing or signal a scan fault instead. Any
OUT on this path has status 0x11 or 0x12 and a sanitized register file.

The linked-byte control supplies synthetic supervisor entries at credits
3, 2 and 1. It checks dispatch, retirement, remaining credit and interrupt
acknowledgement, and rejects wrong saved CS, a wrong root or a changed
opcode. This does not establish physical IRQ delivery or reachability of
the entry from C or the IDT.

### Can the guest keep executing after a device write?

[Burst.execute](../FormLang/Architecture/ServiceResidentBurst.lean)
starts at a live Invoke mark of the same paid visit, including either
side of a recorded timer return. [The runner](../FormLang/Architecture/ServiceResidentBurstRun.lean)
interleaves individual Invoke instructions with checked reads and writes.
It decodes and translates from the changed machine. At a split, the next
step uses the RAM left by the prefix, not a fresh copy of the ELF.

[Each prefix](../FormLang/Architecture/ServiceResidentBurstRegion.lean)
through the next recorded switch has the same PC, registers, flags,
caches and reserved bytes as the corresponding device-free span. This
includes the accessed and dirty bits written during translation. Live
instruction fetch, private operands and remaining timer credit still
check. Only CPU steps spend the remaining Invoke budget. A continuation
with no further switches blocks exactly when asked to go past the pending
RET. At the final RET the translated stack word still selects 0x200005,
and the live bytes there decode as INT 129.

[Two runs](../FormLang/Architecture/ServiceResidentBurstCompare.lean)
with the same initial exterior and same ordered checked requests have
identical device replies and exterior bytes, even if the guests or the
placements of the requests differ. This compares completed prefixes,
not timing or the existence of a reply from an arbitrary device.

The linked-byte control interleaves four requests with 22 Invoke steps.
It reads 0xa5, writes 0x5a at 0xfffff, rejects a straddling write and
reads back 0x5a. It also rejects an extra step at RET and a changed opcode.
The proof is for the fixed sequential projection. A burst does not carry
changed RAM through a later interrupt handler or controller loop. It
assumes checked device access, not physical filtering or C reachability.

### What if a timer fires after a device write?

[Weave.execute](../FormLang/Architecture/ServiceResidentWeave.lean)
uses the staged CPU of each paid publication, even when its later reply
is refused. A script can mix individual Invoke instructions, checked
device requests and timer deliveries. The first two deliveries can save
and resume the live machine. Each switch uses the current RAM and the
last restored user state. Devices cannot interleave *inside* a switch.

[Paid.resolve](../FormLang/Architecture/ServiceResidentWeaveResolve.lean)
proves that a pure scan of the script gives exactly the maximal continuing
prefix. It stops before stepping past the pending RET or delivering a
third timer, whichever comes first. Devices spend neither budget. Even a
denied access contributes its reply. Moving device actions without changing
the control sequence cannot change which control action stops first.

* [Normal exit](../FormLang/Architecture/ServiceResidentWeaveSuccess.lean):
  at RET the same CPU can return through INT 129 and the 11,283-step
  caller reset. The return address, reply registers and charged account
  agree with the original visit. Exterior writes survive. The adjusted
  comparison frame is a proof witness, not a memory rollback.
* [Expiration](../FormLang/Architecture/ServiceResidentWeaveClearing.lean):
  the third timer, even at RET, can instead retire that CPU. On the
  restored table path, faithful readback and 20,521 scrub CPU steps give
  status 0x11, clean registers and cleared memory. Further checked device
  requests preserve clearing. [Observation comparison](../FormLang/Architecture/ServiceResidentWeaveOutcomes.lean)
  also covers a partial scrub: the same initial exterior and ordered
  requests give the same device replies, not necessarily the same timing.

The linked-byte test starts with synthetic supervisor frames at credits
3, 2 and 1. It checks a write of 0x5a at 0xfffff, a denied crossing,
readback, EOI and dispatch versus retirement. Bad CS, root and opcode
are rejected. This fixed sequential projection does not show physical
interrupt delivery, DMA enforcement, C reachability or the later outer
reset and publication on changed RAM.

### Can the scheduler reuse the actual machine after that return?

[Rejoin.execute](../FormLang/Architecture/ServiceResidentRejoin.lean)
starts at a paid publication in the booted run. A replacement script
reaches the ordinary return and finishes the wire exchange exactly when
it executes the guest's instruction count and delivers fewer than three
timers. Device requests consume neither budget. Finishing the exchange
does **not** imply that its ACK succeeded.

* [Reset and publication](../FormLang/Architecture/ServiceResidentRejoinArrival.lean)
  take 4,813 or 4,816 modeled steps from the software return. Only the
  caller's page-table representation is restored, not a stale RAM image.
  [Every cut](../FormLang/Architecture/ServiceResidentRejoinObserved.lean)
  preserves the exterior writes and ordered device replies. All 271 bytes
  of the selected slot are cleared before the serial advances.
* [The exchange](../FormLang/Architecture/ServiceResidentRejoinReceipt.lean)
  starts from the new publication. On the original tapes its ACK decision
  agrees with the recorded one. The success branch retains both absolute
  cursors and the sent bytes. A short send or rejected ACK runs through
  the error OUT, including the actual scrub stores.
* [The remaining batch](../FormLang/Architecture/ServiceResidentRejoinResult.lean)
  runs from that ACK without supplying another schedule or bank. There
  are at most 15 more publications. No later selection or publication in
  **this batch** charges that owner again. The endpoint is ready for NEXT
  with a ledger history, or is a scrubbed error OUT, including on serial
  exhaustion. The 5,586–416,025,728 step bound covers reset through the
  current exchange only, not later work, waiting or hardware time.

The linked-byte regression starts at a synthetic post-call state, not
a proved hardware entry. It checks an exterior write and denied crossing,
distinguishes a stale snapshot, and follows owner 15 through restoration,
slot clearing and publication. These results cover a single substituted
visit in the fixed 64-bit projection, not reboot replay protection,
caller authentication, C execution or physical device enforcement.

### What happens to a charge if the ACK is lost or the VM reboots?

A publication counts **before** the first ACK byte. For a boot whose
consumed input agrees with a checked forecast on their common prefix,
[Live.at_row](../FormLang/Architecture/ServiceResidentCustodyRead.lean)
decodes the actual receive window up to that publication's absolute
cursor. Its ledger is exactly the published prefix, including the current
row. Neither successful transmission nor a future ACK is assumed.
[Live.account](../FormLang/Architecture/ServiceResidentCustodyAccount.lean)
reads the corresponding epoch and fuel in the projected publication RAM.
[Live.service](../FormLang/Architecture/ServiceResidentCustodyGate.lean)
ties that occurrence to its approved cancellation or guest work.

[Custody.execute](../FormLang/Architecture/ServiceResidentCustody.lean)
starts from a successful replay check for one principal. It supplies a
complete publication history, realizable with immediate UART readiness
on independently initialized projected boots. For arbitrary observed
prefixes, the debit is the sum of three amounts:

1. the principal's observed charges, in order across slot changes;
2. approved boot publications absent from those prefixes;
3. jobs debited on abandoned paths, including settlement before guest issue.

The same partition counts epoch advances, even for zero-fuel jobs.
At a restart boundary the preceding endpoint and the following starting
snapshot must agree. With that snapshot, [the next review rejects a
copied packet](../FormLang/Architecture/ServiceResidentCustodyStale.lean)
even if the principal moves to another slot.

**The guest alone cannot enforce this across reboots.** Two fresh
[volatile runs](../FormLang/Architecture/ServiceResidentCustodyRepeat.lean)
can repeat the same paid transcript. The separate replay checker rejects
the duplicate visit when that principal has a charge.

The [restart test](../scripts/kernel/test_service.py) stops a disposable
service after its first paid reply, before sending any ACK. Feeding only
that public header and batch to a fresh sealed TCG guest reproduced all
55 output bytes, including result 42, epoch 1 and fuel 7. Without an ACK
that guest issued no second reply and exited with status 35. In contrast,
the service reopened the two settled accounts in reverse order and
rejected both stale requests **before** sending a batch. At epoch 1 it
accepted new requests, one returning 42 and one charged as invalid.
[The Lean fixture](../scripts/kernel/Restart.lean) compares the captured
UART with both private visits and checks the issued records from RX
alone: one before the lost ACK and two on recovery through DONE.

This is not authentication, durable storage or a proof that the host
supplied the latest checkpoint. The supervisor and protected anchor
remain trusted.

### Can a restart record tell us who owns a slot?

**No, not in general.** On the first captured boot, principals 42 and 93
start with identical checkpoints. Interchanging their labels passes the
same checks but moves the one-unit debit to the other principal. On the
second boot their checkpoints differ, and retaining the old slot order
fails. [Roster.ambiguous](../FormLang/Architecture/ServiceResidentRosterAmbiguity.lean)
proves the general limitation: even given the starting directory, slot,
turn count, private bytes and a common publication prefix, a deterministic
choice of principal can be wrong when two checkpoints agree. Conversely,
[distinct checkpoints](../FormLang/Architecture/ServiceResidentRosterDistinct.lean)
force a unique assignment for the same header and initial book. This is
not a way to authenticate either input.

[Boot.apply?](../FormLang/Architecture/ServiceResidentRosterDefs.lean)
checks all enabled slots together against an externally supplied assignment
in slot order. A duplicate principal, absent or extra slot, unknown account,
wrong checkpoint or failed batch review rejects the whole boot. `Roster.run`
also accepts checked reservations abandoned between boots. It preserves
accounts outside the history and carries a single directory through each
[restart boundary](../FormLang/Architecture/ServiceResidentRoster.lean).

[Roster.execute](../FormLang/Architecture/ServiceResidentRosterJoint.lean)
fixes one complete forecast per checked boot. A cut chooses **one prefix
per boot for everyone**, not a different history for each account. For a
[projected publication](../FormLang/Architecture/ServiceResidentRosterPublication.lean)
the consumed bytes and RAM balance refer to the same checked payer.
`Joint.conserve` counts each participating principal once across all slot
changes. Starting fuel equals final fuel plus observed charges, omitted
forecast charges and debits on abandoned paths. Epoch growth counts the
same three kinds of work, including zero-fuel cancellations.

The [restart fixture](../scripts/kernel/Restart.lean) checks both accounts
against the same two UART captures. It separately tests a synthetic
abandoned debit for a third account not seated in either boot. These are
development checks of the fixed 64-bit projection. No directory, clock,
external identity or rollback protection is established by this checker.

Including [reply TX](../FormLang/Architecture/ServiceResidentTransmitInvoice.lean),
the same components for `R` successful batches cost between `1522R` and
`min(4480017319R, 17319R + 8j)` plus service once, where `j` is the final
status cursor. Including [ACK execution](../FormLang/Architecture/ServiceResidentEchoInvoice.lean)
raises these bounds to `1806R` and `min(6656020119R, 20119R + 8j)` plus
service once. TX and ACK share the same `8j` allowance. Other UART work,
startup and shutdown are excluded.

### Controller prefix isolation

[Grant.execute_prefix](../FormLang/Architecture/ServiceResidentReview.lean)
uses the same boot state for every pair of status and data streams. Without
assuming readiness, the first stop is the next header field or refusal OUT,
after **1,632 to 120,022,037** projected instructions from the CALL.

At any [intermediate instruction](../FormLang/Architecture/ServiceResidentFrontFrame.lean),
each byte is zero if the cleanup so far erased it. Otherwise a committed
nonce byte comes from the RX stream and all other bytes retain their value
from the current CALL and scheduler setup. During [intake](../FormLang/Architecture/ServiceResidentFront.lean),
the ring and saved return word stay intact. The cursor counts stored bytes
plus at most [one pending byte](../FormLang/Architecture/ServiceResidentFrontPending.lean)
in AL. After IN but before MOV the destination still holds its old byte,
even if it was nonzero.

[Checked traffic starting at any such cut](../FormLang/Architecture/ServiceResidentFrontObserver.lean)
preserves the controller write regions. Two cuts with equal **pre-load** RAM
outside the reserved region and the same ordered device requests produce
equal exterior RAM and replies, even with different page walks. Fresh walks
under either root still give writable supervisor identity mappings below
2 MiB and in the scheduler page. This comparison starts traffic at the cut.
It does not by itself move events across CPU steps or model a physical TLB.

### Interleaved controller traffic

[Grant.execute_fabric](../FormLang/Architecture/ServiceResidentFabric.lean)
uses one boot for all UART tapes and schedules. From the controller CALL
until the first batch instruction or refusal OUT, the
[interpreter](../FormLang/Architecture/ServiceResidentFabricDefs.lean)
executes one CPU tick, one complete checked device request or a whole page
walk on the current RAM. Each REP iteration costs one tick. Walks can set
accessed bits even on a fault. Device requests cannot access any byte in
the reserved interval, including holes. Events cannot race an access,
bypass the check or interrupt a walk.

[Every reachable header step](../FormLang/Architecture/ServiceResidentFabricReached.lean)
satisfies its instruction and operand bounds. These are proved invariants,
not checks added to the interpreter. [Factoring the run](../FormLang/Architecture/ServiceResidentFabricFactor.lean)
preserves failure as well as success. At [every cut](../FormLang/Architecture/ServiceResidentFabricCut.lean),
the actual RAM and ordered replies agree with running the events on the
CPU result. Equal pre-load exterior RAM and ordered device requests imply
[equal exterior RAM and replies](../FormLang/Architecture/ServiceResidentFabricObserve.lean)
even if the guests, tapes and walks differ. Conversely, fixing only the
CPU tick count and already read samples for the same launch preserves the
[protected bytes, pending byte and UART observations](../FormLang/Architecture/ServiceResidentFabricCleanHeader.lean)
even with different external requests.

The [first stop](../FormLang/Architecture/ServiceResidentFabricLimit.lean)
depends on the tapes, not the schedule. A prefix runs exactly when its
tick count does not exceed the bound. At equality, [only external events](../FormLang/Architecture/ServiceResidentFabricSuffixIO.lean)
can continue in this interpreter. Starvation is possible. The
[success cost](../FormLang/Architecture/ServiceResidentFabricPrice.lean)
counts CPU ticks only, not elapsed time or competing traffic.

[Refusal](../FormLang/Architecture/ServiceResidentFabricOutcome.lean) leaves
exactly the wipe of the external history, not a reset of the exterior.
A successful opening preserves the [live bank, ring and return frame](../FormLang/Architecture/ServiceResidentFabricInstall.lean)
with the walker-updated tables. When a checked receipt reaches STOP,
[the projected rounds](../FormLang/Architecture/ServiceResidentFabricPaid.lean)
start from that same device-modified machine at `0x11e428`. This applies to
every checked restart. It does not interleave external events through the
rounds, prove the remaining C code, authenticate inputs or implement
physical DMA isolation.

### One device history across a boot

[Outer.execute](../FormLang/Architecture/ServiceResidentOuter.lean)
compares the bytes outside `[0x100000, 0x800000)` and the ordered device
replies with a device-only run starting from the original RAM. For a
checked STOP receipt the [opening](../FormLang/Architecture/ServiceResidentOuterWindows.lean)
passes the marked tables and external writes into the projected loop.
[The terminal window](../FormLang/Architecture/ServiceResidentOuterPost.lean)
continues from the actual return state. Its prefixes extend the opening
history, including on the alternative timer refusal for a selected call.
[Two such histories](../FormLang/Architecture/ServiceResidentOuterPair.lean)
with the same ordered device requests and equal initial exterior bytes
agree on the final exterior and replies. The page walks can differ.

For [arbitrary receive receipts](../FormLang/Architecture/ServiceResidentOuterReceipt.lean),
with no concurrent opening traffic, the exterior also survives a failed
ACK after publication, partial input and an early rejection. A live wait
is not a return and does not imply cleanup. These arguments frame the
projected loop between the two mixed windows. They do not model device
events inside that loop or prove a physical DMA filter.

### Arbitrary received bytes

[`Raw.execute`](../FormLang/Architecture/ServiceResidentRaw.lean) (commit
`235c9e3`) chooses a single boot state before the controller inputs, line
status and data. It does **not** assume that received bytes match a valid
request. The status index advances for each completed line-status read.
The data index advances only when an input byte transfers. A command
horizon `n` counts attempts after READY and requires `16 × n < 2^64` for
sequence room. It is not an instruction budget.

For fixed streams and horizon, all [receipts](../FormLang/Architecture/ServiceResidentRawUnique.lean)
agree on the sample count, chronological transfers and outcome. This holds
across different initial states and controller inputs. A larger in-range
horizon can only extend the observed prefix. It cannot change a stop,
refusal or permanent wait. Except for permanent waiting, changing unread
status samples or untransferred data cannot change the result.

- **Online:** the observation ends at READY or a complete NEXT. The
  [same cursor](../FormLang/Architecture/ServiceResidentRawContinue.lean)
  can resume without another boot.
- **Waiting:** the first mask byte stays quiet forever at a clean cursor.
  The sample count ends *before* this unbounded wait.
- **Rejected:** a poll fails, or a completed invalid field makes every
  extension fail to parse. The [failure result](../FormLang/Architecture/ServiceResidentRawObserver.lean)
  gives the projected failure return and wipe. A failed output poll does
  not imply a malformed input.
- **Stopped:** [exactly](../FormLang/Architecture/ServiceResidentRawAccepted.lean)
  a valid session, including the stop mask and a completed DONE drain.
  The oracle on the consumed input recovers the transmitted bytes. The
  proof does not require that the external sender has no unread bytes.

The [meter](../FormLang/Architecture/ServiceResidentRawClock.lean) bounds
non-idle status samples by `(286 + 5165 × n) × 1000000` and counts actual
first-mask samples separately. Linked [guard bytes](../FormLang/Architecture/ServiceResidentRawSites.lean)
are checked, not a claim that every C path executes those guards. Neither
stream authenticates a client or makes the host ledger trustworthy.

### Charges from received bytes

[`Charge.execute`](../FormLang/Architecture/ServiceResidentCharge.lean)
(commit `e73f7dd`) gives a [readback](../FormLang/Architecture/ServiceResidentChargeReceipt.lean)
for each of those outcomes. The [ledger](../FormLang/Architecture/ServiceResidentChargeRead.lean)
uses **only the bytes transferred into the guest**. An incomplete batch
adds no entries. A complete batch issues its first decision. Each correct
ACK admits the next decision in service order. If even the first reply
byte fails, the current decision still counts, but later unserved rows do
not. A missing NEXT does not undo the batch. Failure before READY leaves
an empty decision list, not a claim about an initialized account bank.

After READY, the [same cut](../FormLang/Architecture/ServiceResidentChargeState.lean)
identifies the sequence, nonce, paid invocation count, and all 16 epoch
and fuel balances. The [failure proof](../FormLang/Architecture/ServiceResidentChargeLoss.lean)
preserves them through the modeled return **before** erasure. Cancellation
spends an epoch, not fuel. A [stale request](../FormLang/Architecture/ServiceResidentChargeTicket.lean)
cannot reuse the epoch by changing its payload. Increasing the horizon
[only extends](../FormLang/Architecture/ServiceResidentChargeHorizon.lean)
the issued prefix. For equal initial owner balances and equal issued
frames for that owner, [interleaving](../FormLang/Architecture/ServiceResidentChargeRows.lean)
does not change their responses, balances or [counted service work](../FormLang/Architecture/ServiceResidentChargePrice.lean).
This does not cover timing, global ticket numbers or reply delivery.

These are **guest** decisions. The supervisor can have prepaid a row that
was never served. The guest ledger is neither a refund instruction nor
an authenticated or durable record.

### Checked grants before transmission

The guest does not receive a database snapshot, a host clock or a new
command. On the normal path [Session](../scripts/kernel/service.py) keeps
an immutable copy of each granted request. Before sending the **first**
batch byte, it compares the proposed bytes with those requests, checks the
predicted owners, epochs, balances and cancellation flags, then rereads each
locked database and its settled anchor. This includes checking the token
charge at the stored high-water timestamp, not sampling the clock again.
An uncertain result closes the session. It does not refund a settled debit.

[The private Lean predictor](../scripts/kernel/Predict.lean) independently
checks the supplied evidence. Its input messages have little-endian u16
lengths. The [start check](../FormLang/Sys/KResidentReview.lean) takes the
ordinary header (up to 266 bytes) and a book matching its account rows.
[A book](../FormLang/Sys/KResidentReviewRows.lean) lists the owners selected
by the mask in ascending order. Each row has u64 epoch and fuel, then a
zero byte for no bucket, or one and two u64s for the signed timestamp
biased by 2^63 and remaining credit. The maximum is 528 bytes. The checker
requires exact consumption of each body.

For each nonzero batch (up to 4,322 bytes), the predictor emits **provisional**
replies. It next requires the retained body and settled rows for exactly the
selected owners. A verdict of one means the bodies match and each
[account and rate debit](../FormLang/Sys/KResidentReviewDebit.lean) checks
against the previous book. Zero is for a diagnostic batch containing an
ineligible request with unchanged state. The service rejects those requests
before transmission. Invalid evidence produces no verdict. The
[driver](../scripts/kernel/machine.py) checks the verdict before transmitting
and still checks each actual reply before ACK. The private messages and
verdict never go on the guest wire. The zero stop mask needs no debit.

[Grant.execute](../FormLang/Architecture/ServiceResidentGrant.lean) relates
completed guest reads to a plan when their common bytes agree. It needs
separate payment histories to bound those reads. For a prefix of true
verdicts, [Grant.verify](../FormLang/Architecture/ServiceResidentReviewPlan.lean)
**derives** those histories, including exact frame order per owner.
[Grant.execute_checked](../FormLang/Architecture/ServiceResidentReview.lean)
uses one projected boot and the resulting input plan followed by any suffix.
For any status stream and turn limit with `16 × limit < 2^64`, issued work
is a prefix of paid work per owner. A completed stop gives equality of all
16 guest epoch and fuel rows with the checked book before erasure. With
constant status 0x21 and a limit larger than the approved batch count, the
same run reaches that stop after one poll per input and output byte.
The appended stop is a forecast, **not** a promise that the driver sent it.

The [framing proof](../FormLang/Sys/KResidentReviewFramed.lean) permits an
arbitrary remaining stream. These proofs check relations between supplied
bytes. They do not establish the origin of the retained bytes, authenticate
the snapshots or clock, or verify the host processes or storage.

### Checked restarts

Suppose a debit was committed but the machine stopped before its first
reply was acknowledged. Restarting in a different slot must not restore
the spent ticket, fuel or rate credit. [Restart.execute](../FormLang/Architecture/ServiceResidentRestart.lean)
checks a sequence for one principal, identified by a **supplied** slot
on each boot. [Each visit](../FormLang/Architecture/ServiceResidentRestartWire.lean)
uses the private header and initial book followed by exactly the stated
number of batch, retained-copy and settlement triples, without STOP.
A later visit must start with the complete preceding snapshot. A missing
slot is not an empty account. A [gap](../FormLang/Architecture/ServiceResidentRestartGap.lean)
models a reservation without a checked guest batch. Before settlement,
recovery may return the original row or the committed successor. After
settlement only the successor is accepted.

[The record sequence](../FormLang/Architecture/ServiceResidentRestartIssued.lean)
is fixed before choosing any guest input cuts. A change of slot rewrites
only the owner tag. [Each boot](../FormLang/Architecture/ServiceResidentRestartLive.lean)
may start with unrelated RAM, CPU inputs and status samples. Paid epochs
are consecutive, including silent debits. Guest charges form an ordered
subsequence. The difference in fuel is exactly the cost of skipped paid
jobs. A [stale packet](../FormLang/Architecture/ServiceResidentRestartBridge.lean)
prevents a true verdict for the entire next batch, even with a changed
payload. [A recovery run](../FormLang/Architecture/ServiceResidentRestartSelected.lean)
can finish exactly the selected jobs with their compiled responses, even
when no replies are delivered.

[Reuse.execute](../FormLang/Architecture/ServiceResidentReuse.lean) treats
the case where every checked visit completes. The projected serial status
is always `0x21` and cleanup reads are faithful. The first image is
arbitrary. Each later boot takes the **actual byte map** left by the
preceding wipe. A gap consumes no boot index, changes no RAM and produces
no device reply. [Each boundary](../FormLang/Architecture/ServiceResidentReuseBoundary.lean)
uses the same recovered snapshot for both the record and machine histories.
[Every opening and cleanup prefix](../FormLang/Architecture/ServiceResidentReuseWindows.lean)
inside any visit extends the original exterior trace. Equal initial
exteriors and the same device requests give [equal exterior bytes and
replies](../FormLang/Architecture/ServiceResidentReuseSeparate.lean) across
reboots, even with different schedules.

The [complete ledger](../FormLang/Architecture/ServiceResidentReuseLedger.lean)
is fixed by the forecast before choosing any RAM or CPU inputs. A forecast
alone does not approve a visit. [Full execution](../FormLang/Architecture/ServiceResidentReuseComplete.lean)
requires the replay check as well. The epoch increase counts guest entries
plus paid reservations abandoned in gaps. The fuel decrease is the sum of
their prices, including committed debits that were never published. This
is a statement about the model, not a claim that a guest actually ran.

This is a consistency check on supplied evidence, not authentication.
An operator must still ensure that the slot assignments are genuine,
that the serialized history starts at the right snapshot and is not
truncated or forked, and that storage and clock samples are trustworthy.
The model does not certify the host crash protocol or provide exactly-once
delivery.

### First failed port or indefinite wait

[`ResidentPoll.execute`](../FormLang/Architecture/ServiceResidentPoll.lean)
chooses one boot state **before** the valid header, finite offers, controller
inputs and line-status stream. The [cursor](../FormLang/Architecture/ServiceResidentPollCursor.lean)
threads the same online state and sample index through READY and each whole
NEXT. No successful supply is required. Successful RX transfers carry the
scheduled bytes. The [three outcomes](../FormLang/Architecture/ServiceResidentPollPath.lean)
are exact for that interface:

- Completion gives the whole ordered schedule, final DONE poll, return,
  service execution and clean wipe.
- Refusal fixes the completed prefix and includes the failing poll, **not**
  a transfer of the failing byte. Changing later samples or extending the
  schedule cannot change that cut. [Before READY](../FormLang/Architecture/ServiceResidentAbortHeader.lean),
  the proof uses the actual projected stack stage, including returns before
  any register spill and paths with only RBP saved. [During a batch](../FormLang/Architecture/ServiceResidentAbortTurn.lean),
  it distinguishes partial intake, an interrupted reply or ACK, and failed
  NEXT. A partial NEXT does not establish a new online boundary. A stop
  can also fail on its mask or DONE. In each case the projected caller is
  restored and the wipe reports failure, never clean success.
- Indefinite waiting means a clean online boundary with a permanently
  quiet first mask byte, including the stop mask. It is not termination.

[Constructive controls](../FormLang/Architecture/ServiceResidentPollControls.lean)
reach every operation after a first-ready prefix. An error wins even when
ready. Silence at any non-idle byte fails on sample 1,000,000. Across a
finite walk, even a refusal, [the split meter](../FormLang/Architecture/ServiceResidentAbortWork.lean)
charges at most `(299 + 5165 × batches) × 1000000` non-idle samples.
First-mask samples are charged separately, not bounded by that expression.
These are completed port accesses, not instruction counts or elapsed time.
This scheduled-byte lemma is used by the arbitrary-input result above.

### A failed ACK after a published reply

[`Online.refused_ack`](../FormLang/Architecture/ServiceResidentAbort.lean)
starts at READY or any completed NEXT. Once the batch parser succeeds,
turn rejection is equivalent to a first wrong or incomplete 17-byte echo.
[`Wire.unique`](../FormLang/Architecture/ServiceResidentAbortWire.lean)
fixes the occurrence, including when packets repeat. The wire contains
exactly the earlier replies and the current one, not the remaining replies,
NEXT or DONE. A short input models refusal once a missing read times out or
errors. It does not prove the device will return.

At that same publication, [`Cut.rows`](../FormLang/Architecture/ServiceResidentAbortCut.lean)
accounts for every guest row from the original header through this reply.
The pending rows have not run. The guest does not reverse the current debit,
and its terminal wipe is **not** a refund of any host reservation. The
accepted owner mask gives a zero failure value. [The register proof](../FormLang/Architecture/ServiceResidentAbortFlag.lean)
carries it through the preceding probes and service calls to the linked
`MOV ECX,R14D` at `0x11e77c`. The common RET restores the saved caller.
The ordinary wiped-memory observer gives `0x11` and no readback can give
clean status `0x10`. Wiping also clears pending slots. This holds even if
the reader changes local words in `[0x11af60,0x11afe8)` while preserving RSP,
R14 and memory outside that range. [This frame](../FormLang/Architecture/ServiceResidentAbortLocals.lean)
is a projection of the reader, not a proof of arbitrary controller failures.

### Linked terminal cleanup

[`Cleanup.execute`](../FormLang/Architecture/ServiceResidentScrub.lean)
starts with one resident load and both boot probes. It retains the unique
receipt for arbitrary input and status streams at a count-safe horizon
(`16 * limit < 2^64`). For a return it uses the **same CPU and RAM** as
the [account readback](#charges-from-received-bytes), not a second boot or
an assumed intact copy of the cleanup program. An early header failure
has no ledger. Online and waiting cuts have not returned and do not imply
terminal erasure.

| Entry to cleanup | Steps through the last store | Steps through debug OUT on ordinary RAM | Byte |
| --- | ---: | ---: | ---: |
| Successful return at `0x1003da` | 10,257 | 20,524 | `0x10` |
| Refused return at `0x1003da` | 10,256 | 20,523 | `0x11` |
| Third-tick failure at `0x100629` | 10,254 | 20,521 | `0x11` |

The [history proof](../FormLang/Architecture/ServiceResidentScrubChain.lean)
preserves the linked instruction bytes through full sweeps and through a
publication without a completed ACK. For each paid occurrence the
[third-tick path](../FormLang/Architecture/ServiceResidentScrubTimer.lean)
branches from its own staged call **instead of** a successful completion.
It retains the debit until cleanup. This requires modeled IRQ delivery at
an eligible boundary. The mapping result uses the restored byte-table
view, not an equality between indexed and byte-addressed page tables.

Each repeated qword operation costs one projected step. The 10,243 zero
stores finish before any of the 10,240 comparisons. The [footprint](../FormLang/Architecture/ServiceResidentWipeMemory.lean)
includes three scalar stores not read back. [`Mapped.every`](../FormLang/Architecture/ServiceResidentScrubLinked.lean)
frames each executed prefix, including faulted scans. The stores and reads
are exact prefixes of their schedules, the code and page-table observations
are retained, and the writes do not change bytes outside the footprint.
Page walks are fresh queries, not modeled CPU fetch or cache ordering.

For the [first failed probe](../FormLang/Architecture/ServiceResidentScrubReport.lean)
with zero-based index `j`, the number of steps after the last store and
before that probe is `j + 2`, `j + 5` or `j + 8`, changing at 512 and 3,584.
A missing word ends the projection there without an OUT. It does not imply
register clearing. A nonzero word takes 20 further steps including the
comparison and emits `0x12`. These paths never exceed the ordinary bound.
[`Linked.clean_iff`](../FormLang/Architecture/ServiceResidentScrubLinked.lean)
requires both a successful return and every scheduled answer equal to zero.
This is a condition on observations, not a guarantee that a reader is honest.

At OUT to port `0xf4` the projected RAX is the status, RSP is `0x11b020`,
the other 14 GPRs are zero, ZF is set, and DF and IF are clear.
`Linked.agree` proves equality of these observations, PC and final RAM for
runs with equal output and equal incoming bytes outside the wipe. It does
not identify their read histories, costs, other CPU state or physical
residue. The [instruction model](../FormLang/Architecture/ServiceResidentScrubStep.lean)
stops at OUT. It assumes coherent RAM and uninterrupted cleanup, not
execution of every instruction in the controller or a physical halt.

### Checked traffic during cleanup

[ServiceResidentBus.execute](../FormLang/Architecture/ServiceResidentBus.lean)
strengthens the same boot receipt at every mapped cleanup entry above.
The [runner](../FormLang/Architecture/ServiceResidentBusRun.lean) uses one
byte memory. Each pulse executes a CPU instruction (one qword per REP
iteration), a complete page walk from either job root, or a checked device
request. Fetch and SCAS read the current RAM. The CPU commits only that
instruction’s stores. Faulting walks keep their actual table updates.

[factor](../FormLang/Architecture/ServiceResidentBusProgress.lean) proves
that the CPU result, including refusal, equals the original run at the
number of CPU pulses. On success, applying just the logged stores to the
traffic-only result gives the **exact joint RAM**. Moving external events
between CPU steps without changing their order or the number of CPU
pulses preserves the whole result. This is true even for a deterministic
sensor that returns an incorrect value or no value for a given address
and current qword. The [first blocked CPU pulse](../FormLang/Architecture/ServiceResidentBusFirst.lean)
has a successful preceding cut. A failed schedule does not roll back the
observations at earlier cuts. With [faithful reads](../FormLang/Architecture/ServiceResidentBusFaithful.lean),
the table above gives the exact CPU counts for OUT. Extra device pulses
may follow OUT, but another CPU pulse is refused.

At [every successful cut](../FormLang/Architecture/ServiceResidentBusFrame.lean)
the mappings and code survive. All protected bytes match the CPU stores
and walks alone. All other bytes and the ordered device replies match the
device requests alone. [Two runs](../FormLang/Architecture/ServiceResidentBusSeparate.lean)
with equal starting exterior bytes and the same requests agree on that
exterior and on replies even if the walks and CPU progress differ.
[Final RAM and register agreement](../FormLang/Architecture/ServiceResidentBusAgree.lean)
requires the same external event list, equal emitted status and equal
starting bytes outside the wipe.

This covers only the enumerated sequential actors during cleanup. The
[device model](../FormLang/Hardware/ServiceDma.lean) requires effective
read and write exclusion for every reserved byte. This does not establish
physical enforcement, race freedom, interrupt or cache behavior, progress,
timing privacy, or independence of how a device chooses its requests.

### Costs and calibration

A full turn needs at most 17 selector invocations including the miss, 32 flag
probes and 886 native selector instructions before RET. Including all
selector RETs and every successful 17-instruction guard gives a
[sharp upper bound of 1,175](../FormLang/Architecture/ServiceResidentGateTotal.lean)
per batch and a lower bound of 335. This replaces the selector-only slice,
not an extra charge on top of 886. Adding the [packet checks](#live-packet-checks)
for the same hits gives [350 to 1,607 per batch](../FormLang/Architecture/ServiceResidentPacketAggregate.lean).
Including [account decisions](../FormLang/Architecture/ServiceResidentIssueAggregate.lean)
brings the combined bound to 352 to 2,935 instructions per batch.
These bounds exclude other caller instructions, serial waits, application
work and wall time. Per paid program the
other counted slices are staging, guest invocation including CALL/RET/INT and
staging reset with readback. Their exact sum is 4,163 to 16,960. Skips cost
zero **in these service slices**. `Execution.price_exact` and `turn_price`
charge each actual program, not its worst-case replacement.

[`Publication.partition`](../FormLang/Architecture/ServiceResidentOwner.lean)
attributes the service work through the current receipt to the 16 owners
before the ACK, even if the ACK never arrives. `Online.separate` says that
holding one owner’s starting balance and submissions fixed holds its paid
jobs, service costs, responses and final account fixed across runs. This
excludes shared scheduling work, response times and physical side channels.
Fuel is charged in bytes, not instructions. For a count or distance over
`n` bits with answer `v`, the pre-RET invocation uses exactly
[`22 + 21n + 17v`](../FormLang/Architecture/ServiceResidentBitPrice.lean)
modeled instructions. The count depends on the answer.

`joint_peak` exhibits a single batch attaining all 16 paid maxima and the
selector bound together: input 255, 255 decrement bytes and an invalid final
byte in every slot. That is **272,246 selected instructions**, 4,594 bytes
received by the guest and 572 sent in the batch, or 5,466 bytes for the
session including startup and stop. With R batches the wire bound is
300 + 5,166R. For clean status within B observations per bounded transfer
(B ≤ 1,000,000) and D for the first mask byte, the poll bound is
(299 + 5,165R)B + (R + 1)D. Idle wait is otherwise unbounded.

The [TCG calibration](../scripts/kernel/MEASURE.md) checks five independent
counts from the running guest against a [proved executable invoice](../FormLang/Architecture/ServiceResidentInvoice.lean)
computed from both socket streams. Altering an ACK or the DONE count gives
no invoice. The measured slices exclude the 11,283-step retirement reset,
interrupt handling, other controller work, cache setup, waiting, host work
and boot. It is **not** a whole-kernel instruction count, a cycle guarantee
or an optimum over architectures. Optimality results for dispatch, independent
flag queries and fresh single-byte port observations restrict competitors to
their stated information and access models.

### Test evidence and remaining boundary

The normal checks exercise native selection for 1,048,602 ring inputs,
99 rounds and 800 predicted replies in one boot, the joint peak, refusal
cases, account and queue limits, partial commits and process death before
the first ACK. A [second-batch test](../scripts/kernel/test_machine.py)
completes owner 1, receives NEXT, then acknowledges owner 2 and corrupts
the session, sequence or owner field for owner 0 in separate runs. Five
more runs stop sending after 0, 7, 8, 15 or 16 correct ACK bytes. Another
11 runs leave the input open and silent during header, mask, length or
payload intake. Four more runs after NEXT send a second length of 269 or
65,535 after a valid packet, select a disabled owner, or withhold the high
mask byte. All 23 TCG cases ended with EOF and status 35 before another
reply or marker. The [RX ledger checker](../scripts/kernel/Charges.lean)
matched all 800 live records and the three records in each of the eight
second-batch ACK failures. Two additional cuts of a capture distinguish
complete intake from one byte short. Flipping a balance byte was rejected.

The [private checker tests](../scripts/kernel/test_review.py) cover maximum
rows, both signed timestamp limits, replay, owner order, retained bytes and
partial frames. Eleven [service controls](../scripts/kernel/test_service.py)
check refusal before any guest batch send, including corruption of settled
credit **after** the Python review and reversal of a valid checker verdict.
Both leave the debit in place and prevent session reuse. These are local
development tests, not evidence of authenticated storage.

Two [recovery cases](../scripts/kernel/test_service.py) rotate the slot
assignment. One interrupts the second commit of three before any guest
submission. Only the untouched principal can spend epoch zero again. The
other interrupts the first matched reply before ACK. After reboot, the
[Lean fixture](../scripts/kernel/Restart.lean) reads both captured private
predictor streams. With the clock fixed at 123, both accounts reach epoch
two with six tokens, and their fuel balances are five and seven. The fixture
also checks wrong-slot, replay, framing, retained-data and bucket controls.
The fixture checks that the forecast charges follow the new slots, while
an abandoned job remains tagged with the durable principal. Its settled
and unpublished gap examples are synthetic, not delivery observations.

The [startup fixture](../scripts/kernel/Check.lean) seeds dirty words and
checks every scheduler word after clearing and linking, the saved return
address, four sentinels and the cuts at 1,418, 1,419 and 1,420. Separate
mutations of the CALL, clear-loop branch and link store block the expected
execution. The greeting starts from that fixture's actual endpoint. It
checks 97, 98 and 99 steps with an always-ready port, 106 with one miss,
and a line error on sample three that returns after sending only `FO`.
Changing the IN opcode blocks the run. Changing the first data byte changes
the transmitted greeting. These are tests of the pinned ELF projection.

The nonce fixture continues from the successful greeting. At step 12 the
first byte has been read but not stored. At 13 the MOV has committed it.
It checks the 114, 115 and 116 cuts around success, zero rejection at 117,
one missed poll at 123, and an error overriding readiness after three
bytes at 52 with the remaining bytes intact. Independent store-displacement
and comparison-opcode mutations block the expected run. At all 16 IN and
MOV cuts it also checks the cursor, pending byte, dirty suffix, ring and
return-slot samples, and the effect of changing unread input.

The enrollment fixture continues from this nonce with only lanes 0 and 15
enabled. It checks the one-short and exact cuts, both selected rows, the
untouched cells, six saved registers and READY echo. It checks a zero mask,
a line error after three fuel bytes, a TX error and four independent opcode
mutations. These are modeled executions on the pinned ELF.

The first batch fixture checks the low and high IN and store cuts, the
idle CALL and return slot, delayed input, error priority, empty, disabled
and selected masks and four opcode mutations on post-enrollment RAM.
The DONE fixture checks the cut before RET, six restored registers, a
delayed poll and error prefixes of zero, four and five bytes. It replaces
the count with eight distinct bytes and tests eight instruction mutations
across both transmit loops and the common return. The mixed STOP control writes
between mask IN and MOV and walks between the last count load and OUT.
At scrub entry it checks ordered replies, exterior bytes and page marks.
A second run refuses the first TX poll without output. A mutated MOV
blocks its CPU step even after the intervening device write.

The shared fixture interleaves a page walk with CALL and a device write
with the greeting handoff. It checks accessed bits and two orderings of
traffic around the pending RX byte and MOV, including ordered replies.
At the first epoch store it also checks the pending byte and dirty bank,
four accessed bits, and equal replies with the device write before or
after the MOV. A mutated MOV fails the scheduled tick. After the READY
echo, an external write and read still succeed but another CPU tick fails.

The same [fixture](../scripts/kernel/Check.lean) checks the bytes at
`0xfffff` and `0x800000` and four marked page-table entries through
projected intake, publication, slot clearing, return and wipe for slots
0 and 15. It tests these RAM updates, not dispatch of the controller loop.

The [packet fixture](../scripts/kernel/Check.lean) submits an empty payload
for owner 0 and byte `0x73` for owner 15. With a single miss it takes 212
projected steps, checking the pending byte, MOV, tag before flag, all skipped
rows and pushed return address. Moving a device write across the MOV keeps
the reply order and four page marks. A busy tag, line error and length 269
reach refusal. Five opcode mutations block their respective steps.
Two more cases interrupt the second row before its high length byte or last
payload byte. Both check the published first row and unchanged tail across
RET. The latter continues through the mapped failure wipe.

The [reset fixture](../scripts/kernel/Check.lean) checks both sides of the
first and last staging stores, the translated RET and a changed return
slot, reloaded registers, neighboring sentinel words and all 256 cleared
words. It mutates the CALL, a store, RET and the comparison. It also injects
a dirty word at scan indices 0, 127 and 255 and checks the refusal cuts.
The successful reset feeds the answer guard directly; the reloaded result
byte must replace the stale scratch byte. Separate [answer controls](../scripts/kernel/Check.lean)
exercise all four responses and three malformed pairs for each of owners 0
and 15, including sequence wrap, shared boundary bytes, all 4,336 slot bytes
and six instruction mutations.

The [linked terminal fixture](../scripts/kernel/Check.lean) ran all three
routes on dirty data with poisoned registers. It checked both sides of the
OUT cut, missing and nonzero samples at indices 0, 5,120 and 10,239, and a
mutated OUT opcode. Two schedules placed four device requests and two walks
at different points within the first 22 CPU steps of the failure entry.
Both gave the expected success and fault replies, all 15 stores, the same
registers and the untouched next qword. Replacing the REP STOS prefix with
HLT blocked that cut. These are Lean executions, not injected hardware faults.

The [offline export](../scripts/kernel/PACKAGE.md) runs the
same service from a read-only tree. Virtual BIOS and UEFI boots test load
compatibility, not the admitted microvm profile. KVM runs a separate gate.

The Lean proof uses fixed-form controller effects and cuts, projected intake,
cache preparation, device operations and interrupt contracts. It does **not**
prove every C/assembly instruction from firmware to the last OUT, hardware
interrupt delivery, timing noninterference, storage hardware, or the Python,
SQLite, Linux and QEMU implementations. Authentication and settlement remain
host responsibilities. A sealed ELF and successful VM runs do not remove
these assumptions. The [kernel milestones](COMPLETION.md), [platform
requirements](SERVICE-PLATFORM.md) and [release contract](RUNTIME-RELEASE.md)
remain open wherever they require those stronger guarantees, full Sys
lowering, general tenant workloads or independent approval.
