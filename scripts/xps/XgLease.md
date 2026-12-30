# One XG10 READ under the joint SC + XG root

**Guest qualification in private RAM only.** [XgLease](XgLease.form) joins
[DualUnit](DualUnit.md) to the existing [XG10 transport](../../docs/XPS-XG10.md).
There is no PCI writer, live adapter, interrupt setup, generic bus-master
API, media write, reset, fallback, translation change or resource release.
SC never enters service. The sole public entry (SysV x86-64, unsigned words)
is:

```
xgLease(d, u, m, epoch, serial, now)
```

## Preconditions and transfer

Use the **same** private reservations and single trusted owner from
[DualRoot](DualRoot.md) and `dualUnit`, after its actual successful terminal
return **10**. A sampled TES bit or a numeric phase supplied by a requester
is not provenance. Do not invoke `dualUnit` again. The immutable terminal
prefix at `u` (20 little-endian u64s) includes the sealed joint tuple,
phase 10, next serial, last tick and IQH 128. Preserve `d`, the **original**
cold XG control page `s`, both seals, both offline grants and source images,
the joint root, DMAR, firmware, SC state, queue and completed wait. Never
edit the cold command to simulate a grant. Do not install a private root.

* Transfer the unused private tail of the first owner page to this lease.
  `u[20..35]` must be zero. Indices 20..23 become stage, next serial, last
  tick and the protected transport phase. Only the procedure can set these
  or the request seal at 24..35. The owner can **observe** 20..23. Place a
  fresh, independent, immutable-for-this-call ticket at `t = u + 0x400`
  (byte offset). The owner alone supplies the ticket, time and permission.
* Retire the last per-call `dualUnit` ticket **entirely**. Its aligned page
  `c = u + 4096` is already certified, disjoint, CPU-only and pinned. Zero
  the full page once before populating the first new header. Supply a fresh
  256-byte [XgGrant](XgGrant.form) header there on every call. Its actual
  control PA must be the sealed `uPA + 4096`, **not** the old `sPA`. Bytes
  256..4095 must still be zero at both grant request and open. Thereafter
  they are exclusively `xgDrive` state, except for observing its documented
  byte receipt. Do not zero, substitute, reinitialize or replay a live page.
* Every header field, including actual active leaf readbacks and all PCI
  bytes, must match the original sealed inputs except for this one control
  PA and XG command bit 2, whose current value is checked independently.
  The old leaf proposals are **not** evidence. This reuses the reserved
  second page without granting any new DMA window or accepting an indirect
  state pointer. No untrusted pointer, PA, IOVA or table word supplies a VA.

The owner protects physical backing and the complete history, including
against rollback, aliasing, competing CPUs, firmware, OS, boot services,
other devices, re-entry, reset and epoch reuse. Serialize on one CPU. Every
claimed span, including on refusals, must have actual pinned backing with no
hidden aliases. There must be no foreign requester, pending transaction,
RMRR need, peer path, bypass, ATS, PRI, tagged PASID, spoofing, stale
translation or competing root. SC remains stopped and BME off, with its
bound phase 1 unchanged. Only the specified XG activity can occur. Retain
all isolation, noncoherent visibility, coherence, ordering and interrupt
conditions of the joint owner. Trust current samples through each operation,
including the interval to any requested external change. If this cannot be
established, **stop and quarantine**, never infer rights from stored bits.

## Independent ticket

Indices below are u64s at `t`. Byte offsets elsewhere are explicit.

| Indices | Required evidence |
| --- | --- |
| 0..15 | Same entire [joint tuple](DualUnit.md), including both RIDs, common epoch, `d,u,m`, DRHD PA, **joint** RTADDR, IQ and DMAR spans, release size, absolute expiry and wait tag. |
| 16..18 | Current lease stage, exact input `serial`, exact input `now`. |
| 19 | Exact class and guarantees below. No other rights go here. |
| 20, 21 | Independently sampled complete commands. SC `0x402` always. XG `0x402` at stages 0 and 8, `0x406` at 1..7. |
| 22..31 | Maintained releases for the three table spans and the four IQ slots and status as at the last `dualUnit` step. |
| 32 | **Separately supplied** actual [transport rights](../../docs/XPS-XG10.md): exactly `0xff` at 1..6, otherwise zero. |
| 33 | Current transport phase matching the protected `u[23]` and the actual control state. |
| 34 | Zero at stage 0. At 1..7 the confirmed grant request serial `u[17]`. At 8 the confirmed revoke request serial `serial-1`. |
| 35 | At 5 only, number of bytes already consumed before closing, exactly word 46. Zero otherwise. |
| 36..40 | Opcode/direction `2` (NVM READ), NSID `1`, SLBA, block count 1..8 with `SLBA <= 8001573552 - blocks`, bounded poll budget 1..1048576. |
| 41, 42 | Independently sampled controller CAP and VS (not VT-d capability words). |
| 43..46 | Exact authorized receive prefix: arena IOVA, CPU VA and PA **each plus `0x6000`**, length `blocks * 512`. The IOMMU still maps whole pages. |
| 47 | `c` itself, not `s` or a substitute page. |
| 48..55 | Fresh 64-byte SC PCI header. Require byte equality to the sealed SC snapshot. |

Ticket words 36..47 are sealed before returning the first request. Even a
new valid range or budget is not a renewal. Each transaction must also
carry the right authorization **for its specific stage and phase**. Low
bits 0..7 of word 19 attest respectively:

1. Unbroken joint ownership, protected terminal history and serialization.
2. Authentic endpoints, topology, route, configuration and window samples.
3. Exact, pinned, private backing with isolated directed DMA and no aliases.
4. Installed joint translation, maintained table/IQ releases, invalidation
   completion, coherent acquired wait, no fault or competing traffic.
5. SC stopped with BME off, independent interrupt containment for both.
6. Authorized bounded ordered reads of the unit and XG BAR, reliable time,
   pacing and validity through this operation and its applicable deadline.
7. Authentic fresh evidence, including the exact current commands and
   unambiguous history of any prior external step, no intervening change.
8. Permission for this exact single READ and its data prefix, qualified
   endpoint, ordered coherent payload and no other command owner.

Exactly one class bit is added. `0x10ff` (stage 0) authorizes a single
external transition **only** of XG command `0x402` to `0x406`, on a cold,
drained, disabled controller. `0x20ff` (1..6) confirms that transition and
authorizes precisely one transport action specified by the stage. Word 32
must independently supply **all eight** XG transport obligations through
that action. `0x40ff` (7) confirms continued XG-only BME, successful normal
shutdown and quiescence for one externally mediated change back to `0x402`.
`0x80ff` (8) attests that change completed unambiguously, BME remains off,
and the owner independently established quiescence and drain. No transport
rights at 0, 7 or 8. No polling an uncertain external result. These are
obligations of an independent owner, not discoveries by software.

## Sequence and outputs

Start stage 0 with `serial = u[17]` and `now > u[18]`. Each success returns
the next stage and consumes the serial, **even on holds**. Require
`serial <= 4095` and `last < now < sealed expiry` every time, without wrap.
Before the first grant require credits and room for at least one tick per
call even for all `6 + 10 * budget` calls (grant, open, READ, close, revoke,
ack, plus ready, five startup completions, READ completion, two deletes and
shutdown). This does not assume future ticks advance by one, guarantee
progress or excuse a late sample. Actual clock and deadlines are external.

| Current stage | One operation and possible nonzero return |
| --- | --- |
| 0 | Recheck last cold grant and disabled controller. **1** requests one external XG BME enable, not an assertion of completion. |
| 1 | Require new confirmed-on evidence and still-disabled controller. Real `xgDrive` open, then **2**. |
| 2 | One ready/admin advance. Hold **2** or **3** after the actual ready result. |
| 3 | Submit only the sealed READ. **4** means outstanding. |
| 4 | One advance. Hold **4** or **5** only on transport result 3 and exact byte count. Consume only the approved prefix before the next call. |
| 5 | Require the matching nonzero consumption acknowledgement. Close once, invalidating the receipt. **6**. |
| 6 | One advance through delete SQ, delete CQ and normal shutdown. Hold **6** or **7** only on result 4 and phase 13. No revoke yet. |
| 7 | Recheck shutdown, including `CC=0x464001`, `CSTS=9`. **8** requests one external XG BME clear. |
| 8 | Require a fresh, matching off/drain acknowledgement and retained shutdown. **9** is terminal, still pinned. |

The owner may simulate the two external steps **only** on precise returns
1 and 8, once each, under their corresponding still-valid grants. No
configuration space is written here. **0** means quarantine every span and
invalidate any prior data permission. A failure after identifying the
terminal session and a live lease latches 255. Invalid arguments, a
nonterminal `dualUnit` record and terminal re-entry return 0 without writes.
Never retry, close, attempt the external step, reclaim or fall back after
0, timeout, ambiguous completion or lost evidence. Previously issued work
may still complete. Independent containment is mandatory. **No result,
including 9, authorizes release**, teardown, re-entry or any SC operation.

## What is checked

[XgLeaseMap](XgLeaseMap.form) calls the cold `dualUnitGrant` only at stage
0. Subsequent calls use a distinct read-only structural path: sealed
reservation and private cold snapshot, bounds and disjointness of all 14
spans, exact hold/release, both routes, bound SC state, the two grant-free
word oracles for every word of both source images and `dualRootRead` for
the third page. A sealed cold observation never serves as current authority.
The shared joint readbacks check the retained queue slots, profile, IQA,
RTADDR, IQT, head 128 and completed status tag, health and full GSTS
`0xc4000000`. Check the current XG BAR CAP/VS and disabled or shutdown
status at the corresponding boundaries. No SC BAR access. All active
transport actions enter the existing `xgDrive` with actual owner rights.
The seven XG leaves remain exactly read, write, read, write, write, write,
write from the device perspective, with no widened or additional mappings.

References and explicit assumptions: Intel VT-d rev. 4.1, D51397-016,
§§3.10, 6.5.2, 6.6, 9.2, 9.4..6, 9.8, 11.2 and 11.4, PCI type-0 command
and BAR behavior as specified above, NVM Express Base 1.4b or the expressly
compatible Base 2.0 / PCIe Transport 1.0 / NVM Command Set 1.0 subset in
[the existing transport contract](../../docs/XPS-XG10.md).

[Readback laws](XgLeaseMapPlan.form) and [owner laws](XgLeasePlan.form)
constrain the registered implementation entries and cuts for arbitrary
operation handlers satisfying the stated guard, branch, observation and
continuation hypotheses. They establish software trace constraints, not
physical ordering, authenticity, memory backing, hardware isolation,
termination or elapsed time. [RAM vectors](XgLease.inc) exercise the real
entry from the joint terminal state, rejection and quarantine, the exact
admin and READ slots, data acknowledgement, shutdown and the two external
receipts. Their synthetic inputs do not establish compatibility with a
physical controller or any permission to try one.
