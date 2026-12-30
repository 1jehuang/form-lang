# SC VT-d cold start

**Guest qualification only.** [WlanUnit](WlanUnit.form) performs one
checked transaction per call. The only public entry is
`scUnit(u, c, m, epoch, serial, now)` (six unsigned 64-bit arguments).
It follows `scWake` and successful [scDomain](WlanDomain.form), before
any service. Never call a component procedure directly. A complete run
observes translation enabled for the isolated SC domain. It does not
issue PCI writes, authorize bus mastering, issue radio commands, grant
BAR service, install interrupts, or provide a live platform adapter.

## Caller contract

An independent trusted owner must issue each certificate, not the device
or a driver filling in unchecked constants. Until all obligations are
available, **do not start**. Never assume the installed OS has relinquished
its unit. Require one fresh exclusive unit lifetime, one issuing CPU,
no competing software or firmware operations, and no active requester,
in-flight DMA, stale device translations, ATS, PRI, endpoint PASID, RMRR
or bypass. On the XPS this also excludes concurrent storage on the same
unit, including `01:00.0`. This is not a scheme for installing separate
roots concurrently. Do not reset, disable, take over or reuse a live unit.

Supply trusted bounded backing for all pointers. Hold it pinned, stable
and inaccessible to other writers, without virtual or physical aliases.
Only the unit's coherent status write may update the second queue page.
`u` is 20 writable private aligned u64s, initially all zero, owned by
this entry until quarantine. `c` is a fresh immutable snapshot of 24
aligned u64s per call. `m` is an independently authorized page-aligned
4 KiB CPU mapping, never a PA extracted from firmware. For a real unit
this would require strongly ordered little-endian UC access and reliable
posted-write readback. The guest supplies private RAM instead.

| `c` u64 indices | Contents |
| --- | --- |
| 0..5 | Nonzero epoch, arena VA `a`, 16 KiB BAR VA, 160-byte domain grant `g`, nine-page table VA `out`, held `rootPA \| 0x400` |
| 6..8 | Page-aligned queue VA, matching contiguous RAM PA, size `0x2000` including the separate completion page |
| 9..11 | `m`, allocator-certified DRHD physical base, mapping size `0x1000` |
| 12..13 | Stable trusted DMAR snapshot VA and exact size (64..65536) |
| 14..15 | Fixed absolute expiry, fresh nonzero 32-bit completion tag never reused on this backing |
| 16..19 | Current phase, serial, `now`, exact rights mask below |
| 20..23 | Current PCI command `0x402` (MEM and INTx disable, BME off), segment-zero RID `0xa3`, `u`, completed table release length `0x9000` |

On first success `u[0..15]` seals `c[0..15]`. The immutable backing
and contents named by this grant, including `g`, DMAR, the tables and
private SC state, must remain identical. The driver does not grant an
allocation by comparing numbers. It checks CPU extents against one
another, the domain, firmware, BAR and arena. `scDomainCheck` rechecks
all 4,608 table words. `dmSelect` must independently route the RID to
the exact certified base. Its narrow DRHD-only subset may refuse the
real table. No synthetic replacement is valid on a live system. Both
queue pages must fit in `[1 MiB, 2 GiB)` and avoid all nine domain pages
and the 3 MiB arena. The physical base of the unit is outside this RAM
range under the `dmSelect` policy.

Every certificate reattests all preceding obligations. The low eight bits
mean, respectively, exclusive fresh ownership and quiescence, correct
DRHD assignment and authorized UC mapping, exclusive queue and status
backing, completed clean and release of **all nine** table pages to the
noncoherent walker with visibility maintained, authoritative monotone
clock valid through this call and its deadline, current PCI command and
continued bus-off enforcement, ordered register reads and coherent
completion acquisition, and no reset, pending foreign command, or change
of owner or backing since the cold snapshot. In addition:

* Phase 0: exact `0xff`. Do not attest a queue not yet constructed.
* Phases 1..7: exact `0x1ff`. Bit 8 attests an external publication
  barrier after the four descriptors and cleared status, with visibility
  and ordering maintained through the doorbell and following reads.
* Phases 8..9: exact `0x3ff`. Bit 9 additionally attests fresh independent
  authority to enable translation and observe TES, **not** BME.

These are checked inputs, not cache operations, a trusted clock, a PCI
reader or a capability issuer. The owner has to establish the facts and
bind them to this exact step, not infer them from a previous success.

## Protocol and refusal

Start with `phase=serial=0` and positive `now`. On every result 1..9,
use the returned phase and increment the serial, including unchanged
poll phases. `u[16..19]` hold phase, next serial, last tick and last IQH.
Each fresh call requires `last < now < expiry` with no wrap, and serial
at most 4095. Poll credits bound work, not elapsed time. Do not continue
without a fresh certificate or after a timeout.

| Phase | Required status and action on this call |
| --- | --- |
| 0 | Cold. Construct descriptors, clear completion, seal grant. No MMIO write. |
| 1 | Cold. Initialize IQT to zero. |
| 2 | Cold, IQT zero. Write IQA = queue PA with DW set, QS zero. |
| 3 | Cold, IQA read back. GCMD = QIE. |
| 4 | Hold on zero. On QIES write exact scalable RTADDR. |
| 5 | QIES and root read back. GCMD = QIE + SRTP. |
| 6 | Hold on QIES. On QIES + RTPS publish IQT = 128. |
| 7 | QIES + RTPS. Wait for both SW tag and IQH = 128. No write. |
| 8 | Same evidence plus explicit TE permit. GCMD = QIE + TE. |
| 9 | Same completion. Hold on QIES + RTPS. Finish only with TES added. |

A hold emits no register write. GSTS values are exact. Every accepted step checks
VER/CAP/ECAP and the corresponding IQA, RTADDR, IQT and IQH, ECRSP zero,
masked nonpending FECTL/IECTL, ICS and FSTS zero. This intentionally
refuses even nonzero undefined FRI when PPF is clear. Before QIE, check
CCMD.ICC and IOTLB.IVT clear at `0x28` and `0xef8`. No GCMD read, W1C
acknowledgment, implicit error recovery or one-shot SRTP replay at TE.

* `0`: stop. Bad top-level record spans, stale serial/epoch, terminal
  calls and cold failures do not write. On a current active failure the
  driver latches phase 11 in private state. Never retry a failed activation
  by editing the state. Keep the unit, tables, arena, status and IQ pinned
  and quarantined. Prior posted commands might still complete.
* `10`: terminal observation only. Keep all backing pinned and BME off.
  Service, independent DMA authorization, fault monitoring, disable, drain,
  invalidation on teardown and reclamation remain separate obligations.
  There is no automatic handoff to `scService`.

## Specification and evidence boundary

Intel VT-d rev 4.1, order D51397-016, §§3.10, 6.5.2, 6.6, 11.2 and
11.4.1..9, 11.4.14. The fixed `WlanDma` profile has C and SMPWCS clear,
RWBF clear, ECMDS and ESRTPS set. Root, context, PASID and second-stage
pages need external noncoherent publication. IQ and wait status are
always snooped. The queue is one 4 KiB page of 128 slots. Four 32-byte
slots use global context (`0x11`), global PASID (`0x37`), global IOTLB
(`0xd2`, drains implicit on this version), then fenced coherent DWORD
wait (`tag << 32 | 0x65`, target `queuePA + 4096`). All reserved bytes
in those slots are zero. No wrap, reuse or interrupt request. Explicit
invalidations are conservative even with enhanced SRTP. Head denotes
fetch, not completion. Zero status can still be pending at tail.

[Form plans and laws](WlanUnitPlan.form) constrain the actual XpsIo flows
and cuts, not just a separate model. They cover the admission, clock,
phase rights, physical extents, route, ordered slot writes, register
readbacks, fault observations, completion, dispatch and issue cases for
arbitrary interpretations satisfying the listed effect rules. They do
not prove the caller's attestations or physical hardware behavior. The
[guest vectors](WlanUnit.inc) check observable memory, including rejected
replays, malformed waits, queue padding, time, authority and fault controls.
RAM is not evidence of physical DMA isolation, ordering or progress.
