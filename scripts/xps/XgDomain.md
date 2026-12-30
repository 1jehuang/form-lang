# One cold XG10 VT-d image

[XgDomain](XgDomain.form) builds and checks one **private RAM image** for
untagged, untranslated memory requests by `0000:01:00.0` only. It is not a
hardware installer, DMA allocator, namespace validator or BME grant. It
never reads a BAR, live table pointer, PCI register, controller or disk.

**No other owner is allowed.** The remapping unit (XPS dmar2) is shared
with SC/WH. [WlanDomain](WlanDomain.md) and this profile are mutually
exclusive cold starts, not two devices on the same root. The entire unit,
not merely the PCI function, must be available. No requester including
firmware or a boot service may need the prior configuration. Do not merge,
switch or patch live roots. DID separation does not provide this exclusion.

## Call contract

Both public SysV x86-64 procedures take six unsigned words:

```
xgDomain     (s, epoch, bar, g, out, 0x8000)
xgDomainCheck(s, epoch, bar, g, out, 0x8000)
```

`s` is a backed private 4 KiB [XgGrant](XgGrant.form) control page. Both
calls run `xgPreflight(s, epoch)`, the **BME-off** path through the same
`xgCheck` that gates `xgGrant`. The PCI header snapshot must match the
Kioxia endpoint (`1e0f:0031`, rev 1, class `010802`, subsystem `1e0f:017f`)
below `00:06.0`, with command masked by `0x407` equal to `0x402`. The
64-bit non-prefetchable BAR0 must decode to `s+88`'s physical value.
`bar` is the matching CPU address in `s+96`, not necessarily the physical
address. The aperture and mapping lengths at `s+104` and `s+112` must both
be `0x4000`. The observed `0x9c200000` is not hard-coded. These numbers do
not prove the underlying mapping or authorize access. The IOMMU CAP/ECAP
below are **not** NVMe CAP/VS. No raw controller Identify, namespace
Identify, CAP or VS is inferred from passive model or geometry information.

`g` has the same fixed 160-byte allocator layout as WlanDomain. It is a
trusted owner record of 20 little-endian `u64`s, never device input. Words
0 through 9 must match the first 80 bytes of `s` exactly:

| Words | Meaning and requirement |
| --- | --- |
| 0, 1 | RID `0x100`, nonzero `epoch` |
| 2..4 | VER `0x71`, CAP `0xe9de008cee690402`, ECAP `0x12c89804f0efda` |
| 5 | Second-stage PML4 PA = `root + 0x4000` |
| 6..9 | DMA arena PA, arena CPU address, exact `0x7000`, IOVA base |
| 10..12 | `out` CPU address, `root` PA, exact `0x8000` |
| 13, 14 | Reserved arena PA matching word 6, allocator epoch matching word 1 |
| 15 | Exactly `31`, all five external obligations below |
| 16, 17 | Cold snapshot RTADDR and packed `(FSTS << 32) \| GSTS`, both zero |
| 18, 19 | Persistent high-water mark and held RTADDR |

`out` must be a fresh unpublished mapping of eight consecutive pages.
The control, BAR, arena and table mappings are 4 KiB-aligned. `g` is
8-byte aligned. All five CPU spans must be pairwise disjoint, nonzero and
wholly below `2^47`. The control page PA (`s+120`), arena PA and **full**
table PA span must be aligned, disjoint, inside `[1 MiB, 2 GiB)` and outside
the decoded BAR. Even an overlap confined to the four-page prefix rejects.
The owner must supply real backing for the exact spans and prevent hidden
aliases, including physical aliases of `g`, which has no PA field.

Word 15 is an attestation by the trusted owner, not a discovery mechanism:

1. Exclusive ownership of this function, actual route, authoritative DRHD
   identity and entire remapping unit, including DID 2. Verify segment,
   topology, scopes and register aperture independently. Matching VER/CAP/
   ECAP cannot identify a unit or disambiguate aliases.
2. No other consumer, required reserved-region mapping, spoofing, alternate
   requester, ATS, PASID traffic, peer path or bypass. Other devices remain
   quiescent. Interrupt isolation is separate from ordinary DMA remapping.
3. Pinned and owned contiguous RAM with correct CPU-to-physical mappings.
   No access by a device to the allocator, control, table or CPU-only data.
   No overlap with other reservations, snapshots or apertures.
4. Genuine cold start: no active or pending previous root, traffic, stale
   translations, outstanding commands or competing CPU, firmware or device
   writer. The controller remains quiescent with BME off. Serialize calls on
   one CPU, protect the high-water mark from rollback, and never reuse epochs.
5. A valid noncoherent publication and ordering mechanism for the entire
   image, plus independent payload coherence and device ordering guarantees.

`xgDomain` requires `g[18] < epoch` and `g[19] == 0`. It returns zero
without stores on refusal. Success wipes all 4,096 qwords, writes the seven
leaves and the only hierarchy path, writes root presence last among table
stores, records `epoch` and `root | 0x400` in words 18 and 19, and returns
that **RTADDR value**. There is no release. Even a newer epoch cannot
replace a held root. Never wrap after `UINT64_MAX`.

`xgDomainCheck` is read-only. Require the same immutable control and grant
inputs including the original cold observations, the consumed epoch and
exact hold. It compares all 4,096 qwords, including unreachable padding,
against an independent hierarchy calculation and the seven proposals at
`s+128..176` validated by `xgPreflight`. It never chases table pointers.
It returns the same RTADDR only on a complete match. On any failure discard
prior results and quarantine outstanding reservations, never fall back to
legacy, identity or SC translation.

## Image and authority

Reference: Intel *Virtualization Technology for Directed I/O Architecture
Specification*, rev. 4.1, D51397-016, §§3.4.3, 3.7, 3.10, 3.14, 3.15,
6.5.2, 7.1.3, 9.2, 9.4 through 9.6, 9.8, 11.4.2, 11.4.3 and 11.4.5.
Scalable TTM=01, second-stage only, 48-bit adjusted width (MGAW 42).
Only the following qwords are nonzero, indexed by byte offset from `root`:

| Offset | Value | Interpretation |
| --- | --- | --- |
| `0x10` | `root + 0x1001` | Bus 1 lower half present, no bus 0 or upper context |
| `0x1000` | `root + 0x2001` | DevFn 0 context, PDTS=0, RID_PASID=0, PASIDE/DTE/PRE/FPD clear |
| `0x2000` | `root + 0x3001` | PASID directory slot 0 |
| `0x3000`, `0x3008` | `root + 0x4089`, `2` | PASID slot 0: P=1, PGTT=2, AW=2, DID=2, SSADE/PWSNP/PGSNP clear |
| `0x4000`, `0x5000` | `root + 0x5003`, `root + 0x6003` | PML4[0], PDPT[0], both RW |
| `0x6000 + (IOVA >> 18)` | `root + 0x7003` | One RW PDE, no superpage |
| `0x7000 + 8*j`, `j=0..6` | `(arenaPA + 4096*j) \| flags[j]` | 4 KiB payload only |

The IOVA base is 2 MiB-aligned in `[0x200000, 0x3fe00000]`. Thus the
PDE index is 1..511, and the seven pages fit in one PT starting at slot 0.
For ASQ, ACQ, I/O SQ, I/O CQ, Identify, Read PRP1 and Read PRP2 the flags
are respectively **1, 2, 1, 2, 2, 2, 2**. Only submission queues permit
device data reads. All other mapped pages permit writes only. CAP.ZLR=1
allows no-byte-enabled zero-length flush reads on write-only mappings
without exposing payload data. The interrupt address range has separate
rules. The image is not an interrupt or peer-to-peer isolation policy.

## Activation boundary and evidence

A future activation mediator must pin **one** profile for the whole unit
before staging. For the XG10 variant, bind `s` and all of its spans, use
`g[10]`, `g[11]`, `g[12] == 0x8000` and `xgDomainCheck`, not SC lifecycle
state or a nine-page length. Keep any queued-invalidation and completion
memory separate, including from the CPU control page. Check the held root
and exact image before and after the independent publication sequence,
while the endpoint remains quiescent. ECAP.C=0 and SMPWCS=0 mean CPU
readback cannot establish visibility to the remapper. Make all eight pages
visible in order, with a suitable unaliased memory type or completed cache
writeback and fences. Hardware mediation must separately establish a
256-bit queued interface before scalable mode, root selection, required
invalidations and completion, status and fault checks, interrupt isolation,
draining and eventual teardown. No such operation is performed here.

A later active `xgGrant(s, epoch, 255)` requires independently refreshed
PCI and actual leaf evidence and its own external rights. Neither call
here establishes those rights or enables BME. The proposed leaf words
must never be promoted to evidence merely because they were staged.

[Form](XgDomainPlan.form) checks the actual five entries, eight cuts and
thirteen laws. The laws restrict the ordered checks, admitted transitions,
exact writes, branch outcomes and per-word loop steps under the stated
handler semantics, samples and continuation hypotheses. They are not a
proof of allocator trust, hardware walks, device behavior, visibility,
termination or general memory safety. The [guest vectors](XgDomain.inc)
check synthetic images and corruptions, an independent bounded walk over
all requester IDs, permissions and single-fault classes from Table 26.
They are not hardware observations or a prediction of multi-fault priority.
