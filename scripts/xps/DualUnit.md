# One joint SC + XG cold start on dmar2

**Guest qualification only.** [DualUnit](DualUnit.form) performs one checked
transaction per call on the single scalable root built by
[DualRoot](DualRoot.form). The two offline source roots are never installed.
A terminal success observes TES with SC and XG **still stopped and BME off**.
There is no live adapter, PCI or endpoint access, interrupt setup, DMA grant,
BAR service, storage request, radio command, teardown or reclamation here.

The sole public entry, SysV x86-64, takes and returns unsigned 64-bit words:

```
dualUnit(d, u, m, epoch, serial, now)
```

## Required environment

One independent trusted owner must have obtained a genuine cold unit, both
segment-zero functions `00:14.3` (SC, DID 1) and `01:00.0` (XG, DID 2), and
all of the [joint reservation](DualRoot.md). The owner serializes on one
CPU, prevents re-entry, rollback, reset, epoch reuse, aliasing and concurrent
writers, and keeps every span pinned. No competing OS, firmware, boot
service, device or other CPU may need or change the unit. No active or
in-flight requests, cached endpoint translations, peer or bypass paths,
ATS, PRI, tagged PASID traffic, requester spoofing or required RMRR. Nothing
here discovers these conditions or takes over an existing configuration.

First complete `dualRoot(d, epoch)`. The trusted owner must independently
finish the clean and release to the noncoherent walker for **all 18 pages**,
including both private source root pages, then supply the tuple `(epoch,
joint RTADDR, 0x12000)` at `d+0x500`. Release here means visibility, never
freeing memory. Keep original cold snapshots, seals, tables, payload state,
firmware and DMAR unchanged. No A/D writes. Supply actual backing with the
exact CPU and physical spans, no hidden aliases or hardware access to
private metadata. The only allowed updates are the entry's own private
state and queue preparation, fresh owner tickets between calls, the unit's
ordered command/status transitions and its coherent wait write. External
payload coherence, ordering and interrupt isolation are separate obligations.
Never install either single-device image, pass its record as a joint ticket,
or treat two independent owners as one by matching epochs.

`d`, `u` and `m` are independent, trusted, page-aligned **CPU addresses**
with sizes 4096, 8192 and 4096, respectively. `u` and `m` must also match
the u64s at `d+0x188` and `d+0x158`. A physical DRHD address from DMAR is
never used as a pointer. Require a correctly routed, independently authorized,
strongly ordered little-endian UC mapping with reliable register readback.
The guest supplies private RAM instead. Every pointer must actually have
its claimed backing, including on refusal. Numeric checks do not grant it.

## State and independent certificate

The first page of `u` is initially zero and private to `dualUnit`. The owner
issues a fresh immutable certificate `c = u + 4096` **for each call**, not
an unchecked assertion from a device or driver. The following are indices
of little-endian u64s. All `d` offsets below are byte offsets.

| `c` indices | Required contents |
| --- | --- |
| 0..5 | Nonzero common `epoch`, `d`, `u`, `m`, common DRHD PA, joint RTADDR = PA at `d+0xa0` OR `0x400` |
| 6..8 | Queue VA, corresponding contiguous RAM PA, `0x2000` including the completion page |
| 9..10 | Same immutable DMAR VA and exact length as `d+0x1a0` and `d+0x1b0` |
| 11..13 | RIDs `0xa3`, `0x100`, completed aggregate table release `0x12000` |
| 14..15 | Fixed absolute expiry, fresh nonzero DWORD wait tag never reused on this backing |
| 16..19 | Phase, `serial`, `now`, exact rights mask below |
| 20..21 | Current SC and XG PCI commands, independently sampled, both exactly `0x402` |
| 22..27 | Three completed `(PA, bytes)` releases: joint `d+0xa0, 0x1000`, SC `d+0xb8, 0x9000`, XG `d+0xd0, 0x8000`. The addresses are raw PAs, not RTADDRs. |
| 28..31 | All zero at phase 0. Thereafter `(queue PA, 128, queue PA + 4096, 4)` for descriptor and status publication. |

Bits 0..7 reattest, respectively: exclusive cold ownership and quiescence,
correct routing of **both** functions to this authorized aperture, exclusive
IQ/status backing, completed and maintained table visibility, reliable
monotone clock valid through this call and deadline, both current commands
and continuing BME-off enforcement, ordered register reads and coherent
completion acquisition, and no reset, pending foreign operation or change of
ownership or backing. Bit 10 requires the **joint-only** reservation. Exact
masks are `0x4ff` at phase 0, `0x5ff` at 1..7 (bit 8 also attests publication
of the four slots and initially cleared status after construction, with
ordering maintained), and `0x7ff` at 8..9 (bit 9 also grants fresh authority
to enable translation on this joint root and observe TES, **not BME**).
These are external obligations, not cache instructions or a clock source.

On first acceptance `u[0..15]` seals `c[0..15]`. `u[16..19]` record phase,
next serial, last tick and last IQH. Start with phase and serial zero. On
results 1..9 use that phase and increment serial even on holds. Require
`phase <= serial <= 4095` and `last tick < now < expiry` without wrap.
Credits limit calls, not elapsed time. No timeout recovery is implied.

## Transaction and evidence

Every admitted call, including a poll and the final TES observation, calls
`dualRootCheck(d, epoch)` **before MMIO**. This revalidates all 14 spans,
seals, both source images and the joint page (9,216 table words). The
independent certificate must bind the same queue, mapping, DMAR, joint
RTADDR and exact release ranges. `dmSelect` checks each RID against the same
nonzero DRHD PA from this certificate. Only the checked joint result is passed
to register readback and issue. A genuine table outside the supported DMAR
subset may be refused. Never substitute a synthetic table for real hardware.

The implementation uses only the grant-independent primitives of
[WlanUnit](WlanUnit.form): its exact 16-word compare/seal, descriptor builder
and verifier, profile, readback, reply, health and scalar register issue.
These are internal calls within the checked library, not independent public
entries. They take no SC domain authority. The same fixed register profile,
queue format, status, phase numbering and output layout satisfy their
preconditions. No call to `scUnit`, `scUnitRun` or either standalone installer.

| Phase | Required observation and maximum action |
| --- | --- |
| 0 | Cold. Clear the isolated status DWORD, construct the four slots and seal. No MMIO write. |
| 1 | Cold. IQT = 0. |
| 2 | Cold. IQA = queue PA OR `0x800` (DW=1, QS=0). |
| 3 | Cold and IQA echoed. GCMD = QIE. |
| 4 | Hold on zero. On QIES write only the joint RTADDR. |
| 5 | QIES and RTADDR echoed. GCMD = QIE + SRTP. |
| 6 | Hold on QIES. On QIES + RTPS publish IQT = 128. |
| 7 | QIES + RTPS. Wait for the exact tag **and** IQH = 128. No write. |
| 8 | Retain completion and status. With fresh TE authority write GCMD = QIE + TE, not SRTP. |
| 9 | Retain completion. Hold on QIES + RTPS. Finish only with TES added. |

Holds never replay commands. Check exact GSTS, the fixed VER/CAP/ECAP,
phase-appropriate IQA, RTADDR and IQT, monotone 32-byte-stride IQH through
128, idle ECRSP, masked nonpending FECTL/IECTL and zero ICS/FSTS. Before
QIE, reject busy CCMD.ICC or IOTLB.IVT. Check all slot words after phase 0.
The queue uses global context, PASID and IOTLB invalidations in that order,
then a fenced coherent DWORD wait to the second page. Fetch is not execution:
zero remains pending at the tail. Wrong, early or lost completion is fatal.

* `0`: stop and quarantine all reservations, never retry or fall back.
  Invalid top-level arguments, stale serial/epoch, terminal calls and cold
  failures do not write. A current active failure latches private phase 11.
  Previously posted commands may still complete.
* `10`: terminal TES observation only. Retain all backing and keep both
  functions stopped. No right to service, drive a device or release anything.

Intel *VT-d Architecture Specification*, rev. 4.1, D51397-016, §§3.10,
6.5.2, 6.6, 11.2, 11.4.1..9 and 11.4.14. See [the shared profile](WlanUnit.md)
for the fixed capability bits, snooping distinction and descriptor encoding.
[Form plans and laws](DualUnitPlan.form) constrain the actual registered
procedures and cuts for arbitrary operation interpretations satisfying the
stated effect rules. They cover bounds, freshness, both commands, rights,
releases, dual routing, checked root identity, profile/image checks,
readback and issue order, entry and quarantine. Shared register behavior is
constrained by [the checked helper plans](WlanUnitPlan.form). The
[guest vectors](DualUnit.inc) compare private memory, including refusal,
holds and terminal re-entry. Neither these tests nor the laws prove the
owner's statements, physical visibility, isolation, timing or progress.
