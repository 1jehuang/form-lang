# Retire the XG10 translation after a mediated close

[The retirement procedure](XgRetire.form) removes only the XG10 path
from the installed [joint scalable root](DualRoot.md), publishes a second
queued invalidation batch, and checks its fenced completion. SC stays
stopped. **Private guest RAM only.** The register windows, PCI headers,
queue and walker are synthetic. There is no live adapter, configuration
write, new NVMe command, radio service, reset, translation disable, grant
or reclamation path. The sole SysV x86-64 entry takes six unsigned words:

```
xgRetire(d, u, m, epoch, serial, now)
```

This is a procedure in a separate owner profile, not the queue completion
law named `xgRetire` in [XgQueuePlan](XgQueuePlan.form).

## Handoff and lifetime

Require the **actual** successful [dualUnit](DualUnit.md) result 10 and
then [xgMediate](XgMediation.md) result 9 after normal shutdown, confirmed
BME clear and independent endpoint quiescence and drain. Neither return
issues a retirement capability. A separate trusted owner decision is
required for each call. A bare lease, an observed bit, a ticket copied
from a previous call or a repaired failure is not a substitute. Transfer
exclusively after success. Never mix owner calls or invoke helpers.

Keep all joint restrictions. In particular:

* One owner on one serialized CPU protects all backing, history, seals,
  publication and clock against aliases, concurrent access, interruption
  into competing code, rollback, re-entry, reset or reassignment. This is
  not a lock or an authentication mechanism. Every pointer needs the exact
  original pinned backing even on refusal. No PA is used as a CPU address.
* Both functions stay stopped, commands `0x402`, interrupts independently
  contained. No foreign user of this unit, active or pending endpoint
  traffic, spoofing, bypass, peer path, HPT, tagged PASID, page requests,
  ATS, translated requests or Device-TLB state past or present. Require
  unambiguous ownership of the entire affected bus and unit. If any
  affected Device-TLB needs invalidation, **this profile does not apply**.
* Preserve the original reservation, installed RTADDR, TE, QIE, stopped SC
  phase 1, source pages, cold snapshots, DMAR, original four descriptors
  and activation status. No A/D writers. Newly allowed updates are exactly
  the stores below, fresh tickets and headers between calls, ordered IQH
  progress and the new coherent wait write. The owner must ensure reliable
  ordered little-endian register semantics, atomic aligned root update,
  noncoherent clean, CPU publication and completion acquisition, observation
  stability and fault monitoring. No Form load, store or matching evidence
  word establishes those physical properties.
* Keep each sample and permission current through the whole transaction,
  including readbacks and commit, strictly before the absolute deadline.
  Never infer hardware latency or progress from the number of polls.

## Private ABI

Use the same `d,u,m,epoch` and exact backing as [the lease](XgLease.md).
Byte offsets are explicit below. Indexed fields are little-endian u64s.
Preserve `u[16]=10`, `u[20]=9`, `u[23]=13` and `u[36]=9`. Transfer the
protected **next serial and last tick** at `u[21..22]` to this procedure.
Only the procedure updates them. `u[37..39]` start at zero and become
private retirement phase, sealed new wait tag and last IQH. Phase 254
marks a call in progress, 255 is permanent quarantine, 10 is terminal
success. Neither the lease nor its mirror is reopened. Keep the command
image at `u+0x200` stopped. Require all 520 bytes of the old command
capability at `u+0x600` to be zero on **every** call.

Supply a fresh independent **63-word** ticket at `t = u+0x400`. Retain
the [lease ticket format](XgLease.md#independent-ticket) except as follows:

| Words | Required evidence |
| --- | --- |
| 0..15 | Same complete sealed joint tuple, including both RIDs, IQ and DMAR, original expiry and **original** activation tag. |
| 16..19 | `16 + retirement phase`, exact `serial`, exact `now`, exact retirement class below. |
| 20..31 | Both current commands `0x402`, maintained releases for all three table spans and activation IQ/status. After disconnect the joint release covers the **changed** page. |
| 32..35 | Transport rights 0, actual stopped phase 13, preceding successful transaction serial `serial-1`, no data receipt. |
| 36..55 | Original sealed READ and prefix, CAP/VS, control address and current SC header. No renewal or data access. |
| 56 | Fresh independently allocated nonzero DWORD wait tag, distinct from the original and never reused on this backing. Retain the same value throughout this retirement. |
| 57..62 | Six zeros at phase 0. Thereafter completed **new** publications `(joint PA, 4096, IQ PA + 128, 128, IQ PA + 4224, 4)`. |

Refresh the original 256-byte control header at `c = u+4096` as for the
lease, including both independent command samples and current unchanged
source leaves. Leave the transport tail untouched. A matching source leaf
after disconnect is not a reachable mapping. The checks include both
original seals, all 14 extents, both routes, all 9,216 table words, the
empty capability, controller CAP/VS and retained normal shutdown
`CC=0x464001`, `CSTS=9`. No SC BAR is accessed.

Low class bits 0..7 reattest, respectively: exclusive unbroken history,
authentic topology and samples, exact disjoint pinned backing, retained
joint unit and visibility appropriate to this phase, continuous quiescence
and independent endpoint/interrupt containment, authorized ordered reads
and coherent wait acquisition, fresh clock and deadline validity, and
exclusive IQ slots/status unused before this retirement with no conflicting
authority. These are
retirement-only declarations, **not** transport or command rights. Add
exactly one class bit:

| Phase | Exact class | Action and result |
| --- | --- | --- |
| 0 | `0x100ff` | Prepare the unused batch. Verify old joint slot, clear it once and read back. **1** requires external publication. No IQT store. |
| 1 | `0x200ff` | Only after the new clean and publication, issue **one** aligned IQT store and require its readback. **2** is posted, not completed. |
| 2..9 | `0x400ff` | One observation. Zero SW advances to the next phase **3..9** or fails at phase 9. Exact completion gives **10**. No further unit store. |

Each success consumes the serial and saves the tick, including pending
observations. Require the exact next serial `<=4095` and strict clock
`last < now < expiry` with no renewal. Entry additionally requires `serial <= 4086` and
`expiry-now > 9` to leave room for ten calls at one tick each. Ticks may
jump, so this does not guarantee enough elapsed time. A lost call or
stalled access needs external containment, not an extra poll.

## Invalidation and readback

Primary reference: Intel [Virtualization Technology for Directed I/O
Architecture Specification, rev. 5.20, April 2026, D51397-019](https://cdrdv2-public.intel.com/919688/D51397-019-vt-directed-io-spec.pdf),
SHA-256 `44179074934b5d28f49e0302805d69e74bd4e7ad323525ef127d6e99e0c0a2fa`.
Keep the existing [fixed unit profile](WlanUnit.md) and [NVMe shutdown
contract](../../docs/XPS-XG10.md). No new device capability is inferred.

* **Root change** (§§6.2.2.1, 6.5.3.3 Table 28, 9.2): changing a present
  scalable root entry calls for **global** context, PASID and IOTLB
  invalidations in order, not just a DID 2 IOTLB operation. The whole
  lower half for bus 1 (`joint+0x10`) is exclusively XG RID `0x100`.
  Require `XGrootPA+0x1001`, store one aligned zero qword and read it back.
  Only `joint+8 = SCrootPA+0x1001` remains nonzero. The global cache scope
  does not remove SC's table path. `ECAP.DT=0` and the no-Device-TLB
  precondition exclude any endpoint invalidation obligation.
* **Batch** (§§6.5.2.1..3, 6.5.2.9, 6.5.2.12, 11.4.3, 11.4.9): use the
  checked `scUnitBuild` and `scUnitImage` at `q+128, qPA+128`. Slots 4..7
  are 32 bytes each: `0x11`, `0x37`, `0xd2` and `(tag << 32) | 0x65`.
  The wait's second qword is `qPA+4224`, all other unused words zero.
  SW and FN are set, IF and PD clear. Clear and check the separate DWORD
  at `q+4224`. No wrap or reuse. ECAP.C is clear: the owner must make the
  changed root visible to the walker **after** return 1 and before phase 1.
  IQ and wait status are snooped but still require ordered publication.
* **Issue and status** (§§6.5.2, 11.2, 11.4): before prepare and post,
  require the old IQT/IQH 128, original wait, fixed profile and healthy
  enabled unit. Check the new slots and zero status before writing IQT
  `256` at `m+0x88`. Read back IQT immediately. Repeat after each status
  DWORD then IQH sample. Require exact VER/CAP/ECAP, retained original
  slots/tag, IQA `qPA|0x800`, joint RTADDR, GSTS `0xc4000000`, idle ECRSP,
  masked nonpending FECTL and IECTL, zero ICS and FSTS. IQH must be
  nondecreasing and 32-byte aligned in `[128,256]`. **Only** the exact new
  tag and IQH 256 can complete. IQH 256 with zero status still owes a wait.
* **Scope** (§§6.5.2.3, 6.5.2.9, 6.5.2.12, 6.5.4): the wait orders prior
  descriptor completion. FN additionally constrains later execution.
  Relevant DMA read/write drains are automatic for major version >=2
  (fixed VER `0x71`), with DR/DW encoded as well. This covers applicable
  untranslated memory requests already processed by the remapper and
  queued within the root complex. It does **not** establish endpoint
  quiescence, peer, translated or interrupt drain, persistence or reuse.

**Zero always means stop and quarantine all backing and prior authority.**
After a valid outer tuple and activation phase, live failures latch 255,
including stale tickets, observed busy, ambiguous post, bad or early tag,
fault and exhausted polls. Invalid outer arguments, nonterminal activation,
or already terminal 10/255 return zero without stores. Prior effects may
already have occurred, including removal or an IQT post. No correction,
re-entry, retry, regrant or recovery store. Treat lost control, deadline
failure or uncertainty the same way regardless of visible state. **Even 10
leaves TES, QIE and every reservation pinned**, with both endpoints stopped.

## Evidence

[Form plans and laws](XgRetirePlan.form) cover the actual entries and
cuts, not an independently executed state machine. In particular `Fence`
selects the pending cut only for a zero receipt. `Bound` composes that
actual cut eight times from phase 2 using `Iterate`: under the stated
branch rules, zero equality and `8 < 2+7`, every postcondition of refusal
holds independently of a ninth continuation. `Dispatch` checks issue and
readback order. `Quarantine` allows only the immediate successor or a
poll-only completion to publish after the busy check. These are conditional
software trace results, not physical timing or hardware proofs.

[RAM vectors](XgRetire.inc) drive the real mediated call sequence, compare
whole images and independently walk all RIDs. They challenge publication,
headers, stale tickets, status, head and fault evidence, test both earliest
and latest completion and verify that a late tag cannot revive a failed
session. Fault branches are distinct synthetic worlds, not live retries.
No fixture injects a concurrent hardware fault during a single call.
