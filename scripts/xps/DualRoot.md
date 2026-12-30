# One unpublished SC + XG10 scalable root

[DualRoot.form](DualRoot.form) prepares a **new private root page** for
`0000:00:14.3` (SC, DID 1) and `0000:01:00.0` (XG10, DID 2) on one
cold remapping unit. No other requester has a present path. This is a
separate joint-only policy, not a composition of two live authorizations.
It does not read or write PCI, a BAR, or the unit. It cannot install a
root, grant bus mastering, start service, or release memory.

## Authority and lifetime

One trusted owner chooses this policy **before** any staging. It owns the
whole unit, both functions, both DIDs and all backing from cold start
through quarantine. Run serialized on one CPU. Both devices are stopped,
BME off, with no outstanding or competing DMA, firmware or boot service.
No inherited, installed, pending or previously published root, competing
command, stale translation or other authority is allowed. Do not invoke
this on a running system or infer these facts from PCI groups, a matching
capability word or a zero snapshot.

The [SC](WlanDomain.md) and [XG10](XgDomain.md) records embedded below are
**offline subreservations of that same owner**. Both must satisfy all the
original checks, including the five attestations in each word 15. At this
point no function is an active DMA consumer. The owner can truthfully
attest whole-unit exclusion for each private construction because it has
never surrendered that exclusion and neither result may be used alone.
These are not two independently installable leases. If the allocator treats
either subrecord as an independent activation right, or cannot attest the
original five conditions for both, **refuse the joint profile**. Do not
submit a standalone hold to an installer, merge an existing image, switch
roots or use a legacy fallback. Nothing here changes either original policy.

## Fixed ABI

Two public SysV x86-64 calls take unsigned 64-bit `(d, epoch)` arguments.
All helpers are internal. `d` is a backed, page-aligned private 4096-byte
allocator record. It is never device input. `epoch` is nonzero, unique,
protected against rollback and never wrapped. Return is the **joint
RTADDR** (`jointPA | 0x400`) or zero. On zero discard prior answers and
quarantine the complete reservation. Do not retry or free the backing.

* `dualRoot(d, epoch)` is called once after a completed `scPrepare` and
  `scWake`, **instead of** calling `scBind` or either standalone domain
  builder. Supply the XG preflight state, not active evidence. The call
  validates both original grants and all spans before invoking either
  constructor. It runs `scDomain`, then `xgDomain`, in private RAM only.
  Each consumes its original high-water and hold words. SC transitions to
  phase 1 with the bound PML4 at `a+0xd080`. The procedure independently
  calls `scDomainCheck` and `xgDomainCheck`, constructs the third page,
  checks every word of that page, commits the joint hold and copies the
  private seals. This is **not** proof of visibility to the walker.
* After success, an independent owner completes the noncoherent release
  below and populates only its three evidence words. `dualRootCheck(d,
  epoch)` is read-only. It verifies the sealed descriptor before indirect
  reads, the hold and release, original admission including both routes,
  sealed XG control prefix, both full original images and the joint page.
  It can be repeated through a separately authorized activation, while
  both devices are still quiescent with BME off and before any service.
  Preserve the original cold snapshot. Current authority, commands,
  health and visibility need independent reattestation on every step.

Admission failures before staging cause no writes. Staging is not an
atomic transaction. If a subsequent check fails or execution is interrupted,
one or more images and holds can already have changed. Keep every page
pinned on either success or failure. There is no rollback, reclamation or
automatic handoff.

The following **byte offsets** from `d` contain little-endian `u64`s except
for the PCI header. Start with zeroed spare bytes and seal area.

| Offset | Required contents |
| --- | --- |
| `0x00`, `0x08` | Common `epoch`, exact joint rights `0xff` below |
| `0x10`, `0x18` | Segment-zero RIDs `0xa3`, `0x100` |
| `0x20`, `0x28` | Both commands exactly `0x402` (memory and INTx disable, not BME) |
| `0x30`, `0x38` | Original cold RTADDR and packed `(FSTS << 32) \| GSTS`, both zero |
| `0x40`, `0x48` | Persistent joint high-water `< epoch`, held RTADDR zero. Success stores `epoch`, then joint RTADDR. |
| `0x80..0x1cf` | Fourteen extent triples below |
| `0x200`, `0x300` | Original fixed 160-byte SC and XG offline records, word 15 exactly 31, high-water below this same epoch and hold zero in each |
| `0x400..0x43f` | Exact 64-byte SC PCI header snapshot. XG's is in the control page at byte 192. Both raw command fields must equal `0x402`. |
| `0x500`, `0x508`, `0x510` | All zero before construction. Only after external release: `epoch`, joint RTADDR, `0x12000` total bytes. |
| `0x800..0xd3f` | Private initially zero. Sealed copies of `d[0..0x43f]` and the first 256 bytes of XG control, not caller-editable. |

Each triple is `(VA, PA, bytes)` at `offset`, `offset+8`, `offset+16`.
All bases, even for snapshots, are page-aligned. CPU spans fit in
`[4096, 2^47)`. RAM spans fit in `[1 MiB, 2 GiB)`. Apertures fit in
`[1 MiB, 2^42)` and must additionally pass the PCI or DMAR checks. Every
one of the 91 unordered pairs is checked independently in each address
space, using nonwrapping half-open spans. Touching ends are allowed.

| Offset | Reservation | Bytes |
| --- | --- | --- |
| `0x80` | `d` itself, including both grants and seals | `0x1000` |
| `0x98` | Fresh joint page, PA at `0xa0` | `0x1000` |
| `0xb0` | Private SC tables, including original root | `0x9000` |
| `0xc8` | Private XG tables, including original root | `0x8000` |
| `0xe0` | Prepared SC arena `a`, including CPU state | `0x300000` |
| `0xf8` | XG DMA arena | `0x7000` |
| `0x110` | XG control page `s` | `0x1000` |
| `0x128`, `0x140` | SC BAR0 and XG BAR0 | `0x4000` each |
| `0x158` | Reserved unit register mapping, PA selected for both RIDs | `0x1000` |
| `0x170` | IQ followed by separate completion page | `0x2000` |
| `0x188` | Reserved activation state `u` then ticket `c=u+4096` | `0x2000` |
| `0x1a0` | Trusted exact immutable DMAR snapshot | 64..65536 |
| `0x1b8` | SC firmware span, VA and size matching `a+0xd018` and `a+0xd020` | 88..8388608 |

Joint rights bits 0 through 7 attest, respectively:

1. A single exclusive cold unit lifetime including both functions and DIDs.
2. Authentic common dmar2 identity, current topology, PCI headers and DRHD
   mapping. [dmSelect](Dmar.form) must resolve **both** RIDs to its PA from
   the same authoritative snapshot. The DRHD-only subset can refuse the
   real table. Never substitute a synthetic table for hardware evidence.
3. No other consumer, traffic, reserved-region need, source spoofing, alias,
   peer path, translated traffic, ATS, PRI, tagged PASID or bypass.
4. Both functions remain stopped and continuously BME off.
5. Owned contiguous backing for each exact mapping, pinned and disjoint
   from all other allocations, with no hidden aliases or device access to
   private metadata. VAs and PAs are compared as data, not derived from
   each other. Trusted backing is needed even for reads used to reject.
6. All three reservations are fresh and unpublished, with no competing
   authority or outstanding prior state.
7. An effective noncoherent publication mechanism, independent payload
   coherency and ordering. This is ability, not yet evidence of completion.
8. Serialized stable observations, immutable snapshots and protected
   owner state, no rollback, races, reset or concurrent reassignment.

The seals detect substitution of covered bytes, not forgery. The owner
must preserve all backing, including the firmware and entire DMAR contents,
not just the fields read by the checkers. Other than the prescribed staging
stores, release certificate, and later separately authorized activation
state, queue and status changes, no writer is allowed. Neither this record
nor a successful check can create the authority that it describes.

## Translation and release boundary

Reference: Intel *Virtualization Technology for Directed I/O Architecture
Specification*, rev. 4.1, D51397-016, §§3.4.3, 3.10, 6.5.2, 6.6, 9.2,
9.4 through 9.6, 9.8 and 11.4.2 through 11.4.5. Both source checks require
VER `0x71`, CAP `0xe9de008cee690402`, ECAP `0x12c89804f0efda`. For ordinary
untagged, untranslated memory requests with source IDs as attested, use
scalable TTM=01 only. Of the 512 joint root qwords, exactly two are nonzero:

| Byte | Value | Unique path |
| --- | --- | --- |
| `0x08` | `SCrootPA + 0x1001` | Bus 0 upper, DevFn `0xa3`, context at `SCrootPA+0x1460`, DID 1 |
| `0x10` | `XGrootPA + 0x1001` | Bus 1 lower, DevFn zero, context at `XGrootPA+0x1000`, DID 2 |

Each path retains its own private context page, directory, PASID table and
second-stage hierarchy. No hardware pointer selects either isolated root
page. RID_PASID is zero. PASID entry 0 is `PML4PA | 0x89` with the specified
DID, second stage only, adjusted width 48, no A/D or pass-through. The
original [SC leaf policy](WlanDma.form) and [seven XG pages](XgDomain.md)
are unchanged. IOVAs may coincide because their translation paths and
physical backing are distinct. This is not interrupt or peer isolation.

ECAP.C and SMPWCS are clear. Before **any** root selection independently
clean and order all **18 pages** (9 + 8 + 1, including both private roots)
to the noncoherent walker, for example by appropriate unaliased memory
types or completed writeback and fences. Bind evidence to these exact
spans and preserve visibility. A total byte count is not proof of what was
cleaned. CPU readback checks all 9,216 qwords but does not issue a barrier.
Independently require a 256-bit queued interface, publication ordering,
root selection, invalidations, completion, status and fault handling,
interrupt isolation and eventual drain. None is performed by these calls.
No hardware availability, timing, active device access or release is claimed.

[Form plans and laws](DualRootPlan.form) check the actual flows and cuts,
including the matrix origin and pair step, typed branch and call order,
source binding, exact stores and readback, matched copy/compare entries,
commit and release. The laws quantify over operation and continuation
handlers, with explicit step or observation hypotheses where needed. They
are not a proof of the allocator, physical walks, hardware ordering or
termination. [Guest vectors](DualRoot.inc) independently check exact RAM
images, both overlapping and separate IOVAs, all 65,536 RIDs, permissions,
all span pairs, split routes, substituted grants and corrupted words. The
guests supply synthetic bytes only. No device behavior is inferred from them.
