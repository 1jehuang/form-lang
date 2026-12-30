# One private SC scalable VT-d domain

[WlanDomain](WlanDomain.form) stages **one cold root**, not an installer or
an allocator. It binds the prepared [SC/WH](../../docs/XPS-WIFI.md) arena
of `0000:00:14.3` only. Neither public procedure touches MMIO, changes PCI
state, enables translation, configures interrupts or grants bus mastering.
The [legacy NVMe profile](Vtd.form) is unchanged and is not a fallback.

**Unit-wide exclusion is essential.** This is not a per-device root switch.
The XPS dmar2 unit also covers Kioxia `0000:01:00.0`. This image gives it
no context. Do not use this image while storage or any other requester
requires DMA on the unit, including boot or firmware services. Do not
replace, merge with or patch a live root. An isolated PCI group alone is
insufficient. There is no claim the running XPS meets the cold preconditions.

## Contract

On one serialized CPU, after successful `scPrepare` and terminal `scWake`,
call `scDomain(a, epoch, bar, g, out, 0x9000)` **instead of** `scBind`.
`a` and `bar` are the same CPU mappings retained through the SC lifecycle.
`out` is a fresh unpublished contiguous nine-page CPU mapping. `g` is an
aligned, backed, **fixed 160-byte** private allocator record (20 little-endian
`u64`s). This fixed-size ABI does not receive a separate record length.
Neither a device nor an untrusted caller may supply the record or pointers.

| Words | Required values |
| --- | --- |
| 0..4 | RID `0xa3`, nonzero `epoch`, VER `0x71`, CAP `0xe9de008cee690402`, ECAP `0x12c89804f0efda` |
| 5..9 | Second-stage PML4 PA `root+0x4000`, arena PA, `a`, `0x300000`, prepared IOVA. Together with 0..4 this is precisely the [scDma](WlanDma.form) grant. |
| 10..14 | Allocator's table VA `out`, root PA, `0x9000`, reserved arena PA equal to word 6, allocator epoch equal to `epoch` |
| 15 | Exactly `31`, the five attestations below |
| 16..17 | Cold snapshot RTADDR and packed `(FSTS << 32) \| GSTS`, both zero. Keep the original snapshot unchanged during activation. |
| 18..19 | Persistent high-water mark strictly below `epoch`, held RTADDR zero. Success consumes `epoch` and stores `root \| 0x400`, respectively. |

Before staging the trusted owner has already reserved both complete PA
intervals exclusively. The software checks consistency, alignment and
non-overlap, then records the hold. It does not derive PAs from VAs. Both
extents must be in `[1 MiB, 2 GiB)` and page-aligned. The table prefix is
included, not just the five second-stage pages. The IOVA is 2 MiB-aligned
in `[0x200000, 0x3fc00000]`. The arena, 16 KiB BAR, owner record and tables
must be pairwise disjoint in the low canonical half, also separate from the
stable firmware span. Pointers must actually remain backed. The owner must
prevent rollback, epoch reuse, hidden aliases, concurrent writers and races
with free/reassignment. Do not wrap the epoch after `UINT64_MAX`.

Word 15 attests, from bit zero upwards:

1. Exclusive ownership of the exact SC function, its real segment-zero
   requester route and the corresponding remapping unit and DID 1. Verify
   topology, full unit identity, register range and authoritative scope
   separately. Matching capabilities alone cannot identify a DRHD.
2. No other DMA consumer on this unit, no required reserved-region mapping,
   requester alias, spoofed source, translated traffic or bypass. All other
   requesters remain quiescent. Interrupt isolation is independent.
3. Pinned, exclusive RAM for the complete extents with exact contiguous
   VA-to-PA backing, no device access to the control record, firmware, tables
   or CPU-only pages and no overlap with any other reservation or aperture.
4. Genuine cold start, no active or pending prior root, competing command,
   live device access, stale device translation or outstanding traffic.
   The cold register fields are evidence supplied by the owner, not probes.
5. A valid noncoherent publication mechanism and the separate payload
   coherency and ordering guarantees required by the SC driver.

Return is the **RTADDR value**, not just a physical pointer, or zero without
writes on rejection. Success calls [scBind](WlanBind.form) on `out+0x4000`,
sets the SC phase to 1 and `s+128` to the PML4 PA, writes the four prefix
pages and consumes words 18 and 19. A successful bind is not permission to
start SC. `scDomainCheck(a, epoch, bar, g, out, 0x9000)` is read-only. It
revalidates the reservation, phase 1, untouched service cursor, bound PML4,
held RTADDR and **all 4,608 table words**, using bounded CPU addresses, not
pointers from the tables. It returns the same RTADDR or zero. It can be
repeated across publication and TE only with immutable tables, no hardware
A/D updates and SC still quiescent, before service. A zero result never
authorizes reuse of a previous result. Quarantine on failure. No release
is implemented, even on successful shutdown.

## Translation and visibility

Reference: Intel *Virtualization Technology for Directed I/O Architecture
Specification*, rev. 4.1, D51397-016, sections 3.4.3, 3.10, 6.5, 9.2,
9.4 through 9.6, 9.8, 11.4.2, 11.4.3 and 11.4.5. This exact profile has
SMTS, SSTS, RPS and QI set. CAP.SAGAW selects 48-bit adjusted width,
MGAW is 42 and ZLR permits write-only pages. ECAP.PASID is clear: tagged
requests are not supported. Scalable translation still uses a PASID table
for **untagged** requests. The only present path is:

| Offset from root | Entry |
| --- | --- |
| `0x0008` | Bus 0 upper root, context at `root+0x1000`, UP=1 |
| `0x1460` | Upper context `(0xa3 & 127) * 32`, directory at `root+0x2000`, P=1. PDTS=0 (128 entries), RID_PASID=0, RID_PRIV=0, PASIDE/DTE/PRE=0. |
| `0x2000` | Directory entry 0 points to the 4 KiB PASID table at `root+0x3000`, P=1 |
| `0x3000, 0x3008` | PASID entry 0: PML4 PA OR `0x89` (PGTT=2 second stage only, AW=2, P=1), DID=1. No first stage, pass-through, fault suppression, snoop overrides or A/D. |
| `0x4000..0x8fff` | Original SC PML4, PDPT, PD and two PTs. Parent RW, 4 KiB leaves only. |

All other prefix words are zero. Device permissions in 4 KiB pages relative
to the IOVA are read-only `[0,2)`, `[3,13)`, `[16,48)`, `[128,146)`,
`[160,768)`, read-write `[2,3)`, write-only `[48,57)` and `[64,128)`.
All other pages, including control, holes and padding, are absent. No
execute permission. The checker reuses `scDmaLeaf` rather than accepting
permissions supplied by the device.

Use scalable TTM=01 only. ECAP.C=0 and SMPWCS=0 mean neither the prefix
nor second-stage walks can rely on CPU cache snooping. PWSNP and SSADE
are clear. CPU readback is **not** proof of visibility to the IOMMU. Before
any publication, independently ensure ordered visibility of all nine pages,
for example by a suitable unaliased memory type or completed cache writeback
and ordering. Independently enforce payload coherence (PGSNP=0), authority,
fresh unit state, correct root selection, necessary invalidations, completion,
drain and fault handling. Section 6.5.2 calls for a 256-bit queued interface
before scalable mode. IQ and completion snooping is distinct from table
walk coherency. No hardware timing or actual activation is proved here.

[Form laws](WlanDomainPlan.form) constrain the actual flow and cut plans,
including typed success continuations, the one-word wipe and scan steps,
the only permitted hierarchy stores and exact readback paths. They rely on
the specified operation semantics, trusted owner and cut continuations.
[Guest vectors](WlanDomain.inc) independently check images and corruptions
in private RAM. Neither proof nor replay substitutes for hardware ownership.
