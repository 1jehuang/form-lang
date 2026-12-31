# XPS XG10: checked namespace reads in supplied windows

The [XpsIo](../scripts/xps/XpsIo.form) entry
[`xgDrive`](../scripts/xps/XgDrive.form) accepts **one exclusive owner, one
outstanding command across both queues, and only NVM READ**. It uses CPU
loads/stores on a caller-supplied control page, DMA arena and BAR0 mapping.
It does not enumerate PCI, size a BAR, take ownership, install translation,
enable bus mastering, mount a volume, unlock an SED, or grant access to data.
It is neither the firmware pass-through path nor the identity-DMA native boot
path. The [legacy DMA layout](XPS-DMA.md) is not this grant.

## Qualification is not an observation

The target is segment zero `01:00.0` below `00:06.0`, PCI `1e0f:0031`, rev
`01`, class `010802`, subsystem `1e0f:017f`. The observed resource was
`0x9c200000` for 16 KiB. **The address is not a constant in the driver.**
The observed strings were `XG10 SED KIOXIA 4096GB` and `12207101`, NSID 1,
8,001,573,552 logical blocks of 512 bytes, physical size 512, host limit
256 KiB. No raw controller CAP, VS or Identify data was available. No
serial, OUI, EUI, NGUID, controller identifier or user data is a test input.

The protocol subset follows PCI type-0 configuration space, NVM Express
Base 1.4b or the compatible Base 2.0 / PCIe Transport 1.0 / NVM Command
Set 1.0 fields, and Intel VT-d rev. 4.1. A 2.x version is admissible only
under the caller's express compatibility obligation. The following are
**required at runtime**, not claims about the installed drive:

* A fresh disabled controller (`CC=0`, `CSTS=0`), 1.4.x or compatible 2.x,
  `CAP.MQES >= 63`, NVM supported, `MPSMIN=0`, `DSTRD <= 8`. Use contiguous
  depth-64 queue pairs 0 and 1, round robin, 4 KiB pages, 64-byte SQEs,
  16-byte CQEs, polling, no other producer, consumer or asynchronous commands.
* [Identify Controller](../scripts/xps/XgIdentify.form): VID and SSVID both
  `1e0f`, exact space-padded 40-byte model and 8-byte firmware, `VER=VS`,
  controller type 0 (unreported) or 1 with I/O-controller status independently
  established, standard SQES/CQES `66/44` hex, `1 <= NN < 0xffffffff`,
  `MDTS=0` or 1..19. The transfer is at most **one page**, not 256 KiB.
* Identify Namespace, CNS 0, NSID 1: `NSZE=NCAP=8001573552`, `NUSE<=NCAP`,
  no thin provisioning, `DPS=NMIC=0`. Require a conventional active NVM
  namespace, independently known not to be zoned. For 1.4 require
  `FLBAS <= NLBAF <= 15`. For compatible 2.x, decode index bits 6:5 and 3:0,
  reject bits 7 and 4, and require index `<= NLBAF <= 63`. Only the selected
  row with MS zero, LBADS 9 and no high bits except relative performance
  passes. These are conservative admission conditions, not discovery of all
  command sets, sector topology or active namespaces.

## Grant ABI and trust boundary

All public calls are SysV x86-64 with little-endian `u64` arguments. `s` is
the aligned CPU VA of a full private **non-DMA** 4 KiB page. It remains owned
and accessible even on loss of device rights. Before staging, zero the page,
then supply this [XgGrant](../scripts/xps/XgGrant.form) header. Do not clear
or replay a live page. Fields are byte offsets, all `u64` except the snapshot.

| Offset | Meaning |
| --- | --- |
| 0, 8 | Segment-zero RID `0x100`, nonzero exclusive owner epoch |
| 16, 24, 32 | XPS dmar2 VER `0x71`, CAP `0xe9de008cee690402`, ECAP `0x12c89804f0efda` |
| 40 | Physical start of the four contiguous SL-PML4, PDPT, PD, PT pages |
| 48, 56, 64 | Arena PA, CPU VA, exact contiguous length `0x7000` |
| 72 | IOVA base, 2 MiB aligned in `[0x200000,0x3fe00000]` |
| 80 | Segment-zero parent RID `0x30` |
| 88, 96 | BAR0 PA and mapped CPU VA |
| 104, 112 | Decoded resource and mapped lengths, both `0x4000` |
| 120 | PA backing the control page `s` |
| 128..176 | Seven proposed (staging) or fresh read-back (active) second-level entries |
| 184, 192..255 | Configuration length 64 and that exact PCI header snapshot |

RAM spans must be page aligned, private, physically disjoint, within
`[1 MiB,2 GiB)` and distinct from BAR0. The type-0 header must encode a
non-prefetchable 64-bit BAR matching the grant, 16 KiB aligned in
`[1 MiB,2^52)`. Control, arena and BAR CPU spans must be mutually disjoint,
page aligned and wholly in `[4096,2^47)`. Arithmetic checks cannot prove
backing, completeness of the mapping or absence of aliases. The caller also
reserves and excludes the rest of the translation hierarchy and every
other allocation. The pure `scDmaApart` interval check is shared, **not**
the SC translation root. SC and NVMe share dmar2. No concurrent use of a
competing root, untranslated requester, ATS, PASID override or bypass.

| Page from arena/IOVA | Use | Exact device access |
| --- | --- | --- |
| 0, 2 | Admin SQ, I/O SQ | read only |
| 1, 3 | Admin CQ, I/O CQ | write only |
| 4, 5 | Identify Controller, Identify Namespace | write only |
| 6 | READ data | write only |

Require each 4 KiB leaf to equal `(arenaPA + 4096*i) | permission`, with
permission 1 for read and 2 for write. No A/D bits or permission widening.
The mediator independently establishes the exact active requester context,
upper-level walk, invalidations, ZLR and absence of any other mappings. A
matching leaf vector alone does not establish those facts.

`xgPreflight(s,epoch)` is a RAM-only staging check, requiring proposed
entries and `(PCI command & 0x407)==0x402` (MSE, INTx disabled, BME and IO
off). `xgGrant(s,epoch,rights)` is also a RAM-only check, for **active**
readbacks with `0x406` instead: BME on only after independently successful
isolation. Both return 1 on match and 0 otherwise. Neither starts work.

`rights` must be exactly `0xff` on **every** active call. Each bit is a
fresh trusted attestation, not a value generated by the drive:

| Bit | External obligation for the entire operation |
| --- | --- |
| 0 | Exclusive locked D0 endpoint, stable route, cold/drained handoff at open, no reset, MSI/MSI-X off, interrupts masked and INTMS bit zero implemented |
| 1 | Fresh authentic PCI/configuration and resource readbacks for this exact BAR, UC mapping, naturally aligned ordered MMIO of the specified widths |
| 2 | Exclusive pinned contiguous backing, no hidden aliases, accessible private non-DMA state and intact queue lifecycle |
| 3 | Independent active isolated translation for this RID, owner and IOVA, fresh table readbacks, visibility and invalidation completion, no competing requester |
| 4 | Coherent WB DMA, x86 ordering including release before UC bell, acquire on CQ phase, complete CQ reads before ack, posted writes drained by status reads, no extra sync needed |
| 5 | Qualified compatible NVM controller and namespace, authorized reads, stable NSID and geometry, all applicable transfer limits satisfied |
| 6 | External pacing and monotonic deadlines for ready transitions, commands and shutdown under the applicable specification including CAP.TO |
| 7 | Successful bounded accesses, no transport or IOMMU fault, standards-conforming device using only its assigned spans, stable CQE and completed data after phase publication |

If an obligation cannot be met, do not perform device access. On active
loss, invalidate the request and quarantine. A missing bit passed to the
live owner latches fault without further BAR or DMA access. Processor
faults or unreturned accesses need external containment, not a software
retry. No hardware time, progress, authenticity of a device response or
freedom from internal media changes by the controller is inferred here.

## Transport and result

Use only `xgDrive(s,epoch,rights,op,arg,n)` on the same serialized page.
Never invoke internal helpers to skip a failed or pending stage. Refresh the
PCI and translation evidence before each action. The first 16 grant words
are snapshotted at open and must remain identical. Everything at `s+256`
and above is private driver state, except for observing the receipt below.

| Operation | `arg`, `n` | Valid from |
| --- | --- | --- |
| 0 open | poll budget 1..1,048,576, zero | fresh phase 0 only |
| 1 advance | zero, zero | pending only, one sample per call |
| 2 READ | 64-bit SLBA, 1..8 blocks | ready only, `SLBA <= NSZE - n` |
| 3 close | zero, zero | ready only |

[Open](../scripts/xps/XgControl.form) initializes both `ndInit` records,
clears all seven pages while disabled, masks interrupts, sets AQA and the
ASQ/ACQ **IOVAs**, checks readbacks, and then sets CC.EN. Advance checks
live registers, waits for RDY and issues, in order, Identify Controller,
Identify Namespace, Set Features Number of Queues, Create I/O CQ then SQ.
Only clean completions and accepted responses permit the next command.
Close deletes I/O SQ then CQ and requests normal shutdown. SHST processing
cannot regress. A final pending sample fails. Only starting a new command
or shutdown replenishes a running budget.

[Queue transport](../scripts/xps/XgQueue.form) uses `naBuild`, `nioBuild`,
`ndStart` and `ndPoll`, not a second encoder. A single slot is admitted
only when both pairs are idle. READ has fixed NSID 1, opcode 02h, one
aligned data IOVA and no metadata or second PRP. All 64 encoded bytes are
checked before ringing. Only the four selected 32-bit doorbells are used.
The expected CQ phase gates SQID, CID, SQHD and status consumption. Wrong
phase stays pending. Poison, status errors and failed readbacks are fatal.

| Return | Meaning |
| --- | --- |
| 0 | Refused or terminal fault. Stop. A live owner latches phase 255. |
| 1 | Pending, advance only with renewed authority and time left. |
| 2 | Ready after opening. No data. |
| 3 | Successful READ, ready again. `u64[s+312]` bytes at `arenaVA+0x6000` are valid only until the next call. Never consume the tail. |
| 4 | Normal shutdown complete, terminal phase 13. Not permission to free RAM. |

**Keep all mappings and pages pinned on every return**, including timeout,
fault and normal shutdown, until independent quiescence, DMA drain, BME
revocation and translation teardown have been established. No automatic
fallback, hot reset, media write, NVM flush or retry is performed.

## One read after joint translation activation

The separate [joint owner](../scripts/xps/XgLease.md) connects the terminal
result of `dualUnit` to `xgDrive` for **one** bounded NSID 1 READ. The
original cold records stay sealed. The owner rechecks the shared mapping,
current evidence for both functions, queue completion, health and the
specific authorized data range. It requires a fresh serial and timestamp
for every call. A trusted external mediator, not this code, must perform
and confirm any XG-only command transition. The radio remains stopped.

In the [RAM vectors](../scripts/xps/XgLease.inc) the observer simulates the
mediator and device, checks queue images and data, acknowledges consumption,
drives normal shutdown and confirms bus mastering is off. Rejection tests
change individual ticket fields independently of the caller clock and also
challenge stale and expired clocks with a matching ticket. A failed lease
cannot resume. Even final success keeps the reservation pinned. These are
not real PCI changes, reads from a laptop or evidence of durable storage.

### Mediating the command word in private RAM

[The owner wrapper](../scripts/xps/XgMediation.md) calls the actual
lease. Only its grant and revoke results, with a separate matching right,
can change bit 2 of the command word in a **private RAM copy** of the
header. An aligned 16-bit store leaves the adjacent status untouched.
The wrapper reads the command back and checks the full 64-byte delta.
This does not replace the next independent acknowledgment or authorize
release. A failed readback can mean the store already happened. Stop and
quarantine rather than retrying.

[The observer](../scripts/xps/XgMediation.inc) supplies independent
rights, checks both changes with nonzero status bytes and completes the
single read through shutdown. This tests the decision and write sequence,
not real PCI configuration access, ordering or ownership of the XPS.

### Retiring the storage translation in private RAM

After `xgMediate` returns 9 on normal shutdown, the owner must separately
authorize [retirement](../scripts/xps/XgRetire.md). `xgRetire` clears only
the XG10 entry in the joint root and requires a fresh publication before
issuing a batch of context, PASID and IOTLB invalidations with a fenced
wait. The stopped SC path stays present. Success requires the new completion
tag, exact queue head and healthy readbacks within eight observations. A
timeout or fault quarantines the reservation. Even success keeps translation
enabled and all backing pinned. It does not authorize physical teardown.

## Evidence

The five matching `*Plan.form` roots in `scripts/xps` give the architecture-2
flows and independent Form trace laws over arbitrary handlers, including
`xgDirections`, `xgQueueReadback`, `xgAdminOrder`, `xgReadOnly`, `xgSqeImage`,
`xgPublishRead`, `xgRetire`, `xgCompletedRead`, `xgSerial` and `xgQuarantine`.
The normal XpsIo gate checks entry and cut correspondence, effects and the
linked x86 instruction rows. The laws are about those software traces, not
an unconditional proof of the external attestations or a device model.
[Guest vectors](../scripts/xps/XgDrive.inc) use private RAM, including
synthetic configuration, Identify pages, successful and corrupt responses,
130 consecutive READs across phase wraps and interrupted shutdown. These
are regression observations, not evidence of physical XG10 compatibility.
