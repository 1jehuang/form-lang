# Staging a VT-d domain for one NVMe reader

[Dmar](../scripts/xps/Dmar.form) and [Vtd](../scripts/xps/Vtd.form) are
part of the checked [XpsIo](../scripts/xps/XpsIo.form) protocol library.
They turn a backed DMAR snapshot, a requester ID and a trusted allocation
record into **private RAM**, not a live IOMMU configuration. Neither routine
performs PCI, MMIO or firmware calls. [Form Native](XPS-NATIVE.md) still
rejects DMAR for its identity-DMA path. Do not use a successful return to
bypass that check or enable bus mastering.

A separate [VT-d port](../scripts/xps/VtdPort.md) reruns the builder and
implements installation and global invalidations for a cold, coherent,
exclusively handed-off legacy unit. It never enables bus mastering. Its nine
additional laws constrain CPU access sequences, not the physical effect of
an invalidation. The [vectors](../scripts/xps/VtdPort.inc) use private RAM.
A linked-byte control changes the drain-writes bit of an IOTLB command.

For the separate scalable SC profile see [WlanDomain](../scripts/xps/WlanDomain.md)
and [WlanUnit](../scripts/xps/WlanUnit.md). They require **all of dmar2**,
including storage, quiescent and handed off. Never install a per-device root
while another requester needs that unit. No ownership transfer is attempted
by the guest checks.

The [XG10](XPS-XG10.md) has its own [storage-only domain](../scripts/xps/XgDomain.md).
When both XG10 and SC need translation, [DualRoot](../scripts/xps/DualRoot.md)
builds a **separate joint image** with two distinct domains. The checked
[DualUnit](../scripts/xps/DualUnit.md) transactions accept that joint image
only. Do not install the two single-device roots in succession. The RAM
vectors exercise status and completion paths without changing a device.
Success is not a transfer of endpoint ownership or a DMA grant.

## Accepted inputs

The reference is Intel *Virtualization Technology for Directed I/O*
architecture specification rev. 4.1, DMAR reporting and legacy translation
structures, with the ACPI 6.5 common table header. The software profile is
intentionally narrower. The ABI is integer SysV x86-64, little endian,
allowing unaligned snapshot loads. Only these two entry points are public
protocols. Other procedures assume their caller's prior checks.

`dmSelect(table, bytes, rid)` returns the selected DRHD register base **as a
number**, or zero on refusal. The caller supplies the unique authoritative
DMAR table and a stable, independently enumerated endpoint in segment zero.
`rid` is `(bus << 8) | (device << 3) | function`, at most 65535. The caller
must ensure this is the actual DMA requester, without aliases or changes to
bus routing. No pointer inside the table is followed.

* Exactly 64..65,536 backed bytes, nonwrapping, signature `DMAR`, exact
  declared size, revision 1, zero checksum modulo 256, host address width
  39..52 bits (encoded width minus one), flags 0 or 1, zero reserved bytes.
* Only complete type-0 DRHD records, segment and register-size byte zero.
  Require strictly increasing 4 KiB-aligned register bases in
  `[0xf0000000, 0xfee00000)`. This ordering and aperture are policy,
  not guarantees of the specification.
* An explicit unit has flags zero and one or more eight-byte PCI endpoint
  scopes. Require a single device/function hop, zero reserved fields and
  enumeration ID, device < 32 and function < 8. Scope RIDs must increase
  strictly across **all** explicit units. A final, scope-free, 16-byte
  `INCLUDE_PCI_ALL` unit may cover unmatched RIDs. An explicit match wins.
* Validate the entire table, even after a match. Reject duplicates,
  unsupported scopes, bridges, malformed lengths, and **all** non-DRHD
  structures including every RMRR. No implicit reserved-region mappings.

`vtPrepare(table, bytes, rid, record, recordBytes, epoch)` repeats selection,
checks the device snapshot and grant, and returns the staged root physical
address or zero. The record must be exactly 104 bytes, thirteen `u64`s:

| Byte offset | Value and check |
| --- | --- |
| 0 | Snapshot's DRHD base equals `dmSelect` result |
| 8 | VER = `0x10` |
| 16 | CAP: ND not 7, SAGAW bit for 39-bit walks, MGAW 39..52, ZLR set |
| 24 | ECAP: coherent walks, SMTS clear |
| 32, 40 | GSTS and FSTS both zero |
| 48, 56 | Owner RID and nonzero allocator epoch equal the arguments |
| 64 | Private writable staging CPU address, aligned 4 KiB, nonzero, whole extent below 2^47 and separate from both input snapshots |
| 72, 80 | Corresponding table physical base and exact size `0x5000` |
| 88, 96 | Exclusive NVMe buffer physical base and exact size `0x7000` |

The physical grants must be page-aligned, disjoint, and entirely inside
`[1 MiB, 2 GiB)`. Adjacency is allowed. Only the specified capability bits
are checked. Register fields are snapshots, **not** instructions to probe
the address returned by `dmSelect`.

## Result and authority

On success `vtPrepare` clears all five pages. They hold, in order, the
legacy root, context, PDPT, PD and PT. Only one bus entry and one device/
function context are present. Domain 1 uses AW=1 (39 bits), multi-level
translation, no pass-through and no superpages. Upper-level pointers have
read and write permission. The leaf entries restrict device access:

| IOVA page | Grant page (zero-based) | Use | Device permission |
| --- | --- | --- | --- |
| 1 | 0 | Admin SQ | read |
| 2 | 1 | Admin CQ | write |
| 3 | 2 | I/O SQ | read |
| 4 | 3 | I/O CQ | write |
| 5 | 4 | Identify | write |
| 6, 7 | 5, 6 | NVMe Read PRPs | write |

All pages are 4 KiB. IOVA zero and all other pages are absent. This is a
fixed **read-path** grant, not a general-purpose DMA allocator. For example,
[NvmAdmin](../scripts/xps/NvmAdmin.form) receives `0x5000` for Identify and
[NvmIo](../scripts/xps/NvmIo.form) receives `0x6000` and span `8192` for a
two-page Read. Use IOVAs, not the physical backing addresses. The builder
writes the root entry last. **Refusal performs no stores**, so old bytes may
still exist. Discard the old result on every new attempt. Staging is not
publication, revocation, synchronization or a fault-recovery mechanism.

## Evidence and open obligations

[DMAR plans](../scripts/xps/DmarPlan.form) and [VT-d plans](../scripts/xps/VtdPlan.form)
are checked against every entry and cut of the compiled Form procedures.
Five laws quantify over handler interpretations and observations:

* `dmNoReserved` rejects a non-DRHD record at the header gate, even with a
  prior match. `dmNoRepeat` rejects a second explicit target hit.
* `vtNoOverlap` shows that overlapping physical half-open intervals cannot
  pass the extent check, whichever interval starts first.
* `vtAuthority` restricts the authorization cut to rejection or entry to
  the wipe through a nonzero selection, device success and nonzero grant.
* `vtConfinement` lifts any invariant preserved by the seven listed leaf
  writes through the leaf phase, assuming it holds at the installation
  continuation. It needs no preservation premise for any other write.

The laws require the stated faithful reads, calls, branches and operation
interpretations. They are not a proof of a hardware page walk, end-to-end
memory safety, termination, or the provenance of a grant. The normal
[builder](../scripts/xps/platform_io.py) pins the mathematical contract,
source, work, linked machine evidence and resolved RX bytes, and checks the
same bytes in the final observer. To recheck the roots and refusals:

```sh
./form --check scripts/xps/Dmar.form
./form --check scripts/xps/Vtd.form
python3 -B scripts/xps/test_platform_io.py
```

The negatives change each implementation with its source hash repinned,
change the DMA plans along with the code to test the five laws separately,
and alter linked bytes including the ACQ permission. The `protocols` case
of the [guest comparison](XPS-LINUX.md) runs independent [DMAR](../scripts/xps/Dmar.inc)
and [VT-d](../scripts/xps/Vtd.inc) callers. Synthetic profiles exercise
malformed and ambiguous topology, invalid capabilities, aliasing, stale
grants, every output byte and canaries, plus an independent walk of actual
NVMe command addresses. Do not run the observer on the host.

A real platform must still establish the authoritative topology, stable
backing, correct register identity and semantics, RAM type and CPU/physical
correspondence. A trusted allocator must own every page exclusively, use
fresh nonreused epochs, and keep snapshots immutable and output private.
Assume no concurrent CPU/device writes, stale translations, alternate
requesters, spoofing, peer-to-peer, ATS/PASID or bypass paths. No other
requester may depend on this domain or on an existing translation setup.
Quiescence, platform reservations, legacy-mode and write-only permission
support, barriers, invalidations, actual register sequencing and readback,
interrupt isolation, fault handling, drain, teardown and qualification on
the laptop are **open**. No host ACPI table or physical device was used as
a test input.
