# XPS 14 SC/WH Wi-Fi driver

**Guest qualification, not a working Wi-Fi connection.** Linux retains
`iwlwifi` ownership of `0000:00:14.3` (`8086:e440`, subsystem `8086:4110`).
The Form code is a freestanding device library, not a module loaded into
Linux or a driver attached to the running desktop. No boot change, device
assignment, radio transmission or credential is needed.

## Reproduce from the repository root

Use an ordinary account and a verified Form KVM runner. The normal
[comparison](XPS-LINUX.md#hardware-protocol-code-in-the-comparison) includes
synthetic protocol vectors. These two commands separately check deliberate
corruptions and replay the reference laptop's read-only inputs:

```sh
python3 -B -m unittest -v scripts.xps.test_platform_io
python3 -BS -m scripts.xps.device_replay
```

[Snapshot replay](../scripts/xps/device_replay.py) requires the Dell XPS 14
DA14260, Linux SC/WH c107 firmware identity, PCI header, BAR resource
metadata, VT-d capabilities, isolated group, 16 allocated vectors and the
853-byte Synaptics report descriptor. No BAR contents, input events or
network identifiers are read from the laptop. Before and after snapshots
must agree. The pinned installed firmware is decompressed in memory, not
executed or distributed. A different image or machine is not accepted.

The reference input has 29 LMAC, 20 UMAC and 24 paging sections, 242
command-version entries and eight embedded PNVM variants. Each variant
gets a synthetic probe and a separate runtime epoch. This does **not**
identify the physical board's calibration. CSR samples, elapsed waits, access rights,
interrupts, queue completions, antenna policy and the NVM v5 reply are test
inputs, not observations of the card.

## Cold path and contract

The implementation follows the SC/BZ subset of Linux v7.3.6
`drivers/net/wireless/intel/iwlwifi` cited in each unit. Assume an intact
3 MiB arena, exclusive D0 ownership, a single issuing CPU, fresh nonzero
epoch, ordered little-endian UC register access and a stable NIC lock.
No other CPU, DMA alias or competing driver may modify private state.
The checked [DMA builder](../scripts/xps/WlanDma.form) constructs translation
tables, not a live IOMMU domain. The caller must establish physical backing,
permissions, synchronization, isolation and actual deadlines independently.

1. `scPrepare` validates the board snapshot and firmware layout. It does not
   authorize register access. [WlanWake](../scripts/xps/WlanWake.form) checks
   the silicon ID, binds the register window and drives [WlanClock](../scripts/xps/WlanClock.form).
   [WlanBind](../scripts/xps/WlanBind.form) checks the completed power record
   and stages translation tables. Timing and mapping grants are external.
2. [WlanSense](../scripts/xps/WlanSense.form) provides the `scService` entry
   for steps 0 through 13. It reads GP at `0x24` on every step. Before routing,
   context publication and ROM start (steps 0, 1 and 2) it rechecks the full
   silicon ID. On interrupt steps it reads the raw FH and HW dwords at
   `0x2800` and `0x2808`, in that order. The caller provides the delivered
   vector, not the cause words. [WlanDispatch](../scripts/xps/WlanDispatch.form) produces twelve
   batches and [WlanProbe](../scripts/xps/WlanProbe.form) adds the NVM request
   and reply. [WlanPort](../scripts/xps/WlanPort.form) issues each successful
   batch on the same 16 KiB aperture, advancing the cursor at `a+0xdf00`.
   An active fault halts the epoch. Never advance on zero.
3. [WlanCsr](../scripts/xps/WlanCsr.form) uses byte IVARs and dword masks,
   split low/high dwords for the context and IML pointers, CSR_FUNC_SCRATCH,
   ROM start, W1C acknowledgments, rearming and doorbells. [WlanPrph](../scripts/xps/WlanPrph.form)
   issues indirect UMAC selector/data pairs. Only RXQ0 and the unshared
   non-RX vector 15 are active. This path does not configure RSS.
4. [WlanClose](../scripts/xps/WlanClose.form) stops submissions and orders
   reset, drain and APM stop. [WlanHeld](../scripts/xps/WlanHeld.form) checks
   the same completed aperture binding, halted epoch and active component.
   [WlanAck](../scripts/xps/WlanAck.form) issues the reset request, samples
   both causes, acknowledges them, samples IPC and rearms vector 15. Its
   final step requires **external confirmation** of the rearm.
5. [WlanFlush](../scripts/xps/WlanFlush.form) reads both full-enable masks
   before switching to the shutdown masks. This subset refuses if either
   changed after reset. It consumes a fresh GP sample before RFH disable
   and each status read. The 100-credit bound is not a timing guarantee.
   [WlanOff](../scripts/xps/WlanOff.form) executes the outstanding GP reads
   and writes for APM stop. Delays, synchronization, real interrupt delivery
   and posted-write completion are still external. Quarantine the arena on
   success **or** failure. Neither result permits DMA reuse.

## Power and table handoff

Call `scWake(a, epoch, serial, rights, bar, action)` only after reset and
the external settling delay. Start with `serial = action = 0`. Use rights
`31` on every call: the four [WlanPower](../scripts/xps/WlanPower.form)
conditions plus a stable, ordered register mapping for the admitted PCI
function. The 16 KiB window must be page aligned and disjoint from the arena.
Keep it fixed through shutdown. A numeric address match cannot prove the
physical mapping stayed the same.

| Result | Caller action |
| --- | --- |
| 1 or 2 | Increment the serial and pass this result as `action` for a read or write |
| 3 | Wait 10 µs externally, then increment the serial and pass `3` |
| 4 | Stop calling `scWake`. Proceed to table staging only |
| 0 | Do not advance. A stale call has no effect. Quarantine on an active failure |

The driver reads `CSR_HW_REV` at `0x28` then `CSR_HW_RF_ID` at `0x9c` on
entry and again on clock readiness. [WlanCard](../scripts/xps/WlanCard.form)
checks 33 bits for SC-A/WH-B without CDB. The full pair must remain identical
across all five samples, including the three prelaunch steps. A zero RF type
is refused, even on boards where Linux could reconstruct it from CRF data.
The driver assumes both CSRs are readable before activation. This is not
evidence that the physical XPS exposes this direct-ID subset.

`scBind(a, epoch, bar, grant, out, bytes)` now takes **the same window**, not
a pointer to a caller-supplied power result. The private power record starts
at `a+0xdd40`, followed by the serial at `+0xdd70` and ID at `+0xdd78`.
`0x2000` is the terminal power serial. The binding at `+0xdf08` is mandatory
even on the first `scService` call. Keep this entire control page private.
Installing the staged tables, invalidating stale translations and confirming
device isolation are caller duties before the first batch.

### Scalable translation, not bus mastering

[WlanDomain](../scripts/xps/WlanDomain.md) builds a private nine-page
scalable image restricted to SC. [WlanUnit](../scripts/xps/WlanUnit.md)
checks the cold unit, table release, queue setup, invalidation and status
before accepting translation enable. This profile requires every other
requester on dmar2, including the XG10, to be quiescent. Nothing in this
path changes PCI Command or confers permission to start radio DMA.
The tests model register responses and coherent completion in private RAM.

## Calling `scService`

| Steps | Source argument | Expected event |
| --- | --- | --- |
| 0, 1, 2, 4, 5, 9, 12 | 16 | No IRQ, caller certifies the 16-vector layout |
| 3 | 15 | Isolated ALIVE, raw FH = 0 and HW = 1 |
| 6, 7, 8, 10, 11, 13 | 0 | Dedicated RXQ0, both causes quiet after auto-clear |

Quiet causes alone do **not** establish an interrupt. The caller must
certify delivery, exclusive access, absence of competing events and a
coherent completion through rearm. The grant is `0x21f1f` through step 8
and `0x31f1f` thereafter. Bit 17 requires the entire ordered transaction,
including visibility of ordinary DMA-buffer stores before the UC doorbell
without an intervening synchronization call. Do not use this entry if that
precondition cannot be met. It does not provide a barrier or flush posted
writes. The ROM start bit must be clear before launch, not afterward.

## Runtime prefix after NVM

Complete the probe shutdown and keep that arena quarantined. Only after
external quiescence, revocation and a new cold-load grant, prepare a fresh
arena and epoch for the same board and firmware. Repeat `scWake`, `scBind`
and `scService` steps 0..8. Then [scRuntime](../scripts/xps/WlanRuntime.md)
steps 9..13 inherit the stopped probe's normalized NVM, constrain the new
PHY, consume INIT_COMPLETE and issue and reclaim the
[TX antenna command](../scripts/xps/WlanAntenna.md) instead of probing NVM
again. The guest uses synthetic TX=A and RX=A|B, then closes the second
load too. This is transport completion, not permission to transmit. BT
coexistence, remaining firmware configuration and MCC are still open.

## What is checked

The [normal build](../scripts/xps/platform_io.py) checks 346 flows, 297 cuts
and 392 laws in 84 units and verifies the linked instructions. Both guest
callers require the exact checked code again in their final ELF. The tests
challenge 84 repinned flows, 462 paired source/plan changes and 63
linked-byte changes. The expected named check must fail, not just a hash.

The [power tests](../scripts/xps/WlanWake.inc) exercise the last allowed
ownership and GP polls, both timeout paths, a changed ID on the final poll
and a different window on a pending write. These counts are poll credits,
not measured hardware timings. The [RAM oracle](../scripts/xps/sc_aperture.h)
compares the whole window and adjacent pages after every batch. It seeds
repeated masks and rearm destinations with different bytes and inverts
outputs before replaying an expired serial. These checks observe final
memory, **not** device ordering, write posting or W1C behavior. The matched
flows constrain the CPU operation sequence separately.

The legacy VT-d port must refuse the SC VER/CAP/ECAP tuple in an otherwise
admissible synthetic cold fixture without modifying its state or pages. The
Synaptics descriptor passes through a simulated LPSS session. Input Mode 3
is written and [read back](../scripts/xps/PadConfirm.md) using a synthetic
feature response. No live HID or radio transaction is involved.

Linux, Form KVM and Form EFI in TCG matched the original 63 rows using the
same executable. The complete 26-case virtual EFI comparison reported no
incompatibilities. The direct disk path refused `rw` on the disposable
virtual disk. No guest booted the installed root.

Open: a physical Form boot, PCI and interrupt ownership, UC mapping,
hardware DMA containment and invalidation, device completion and recovery,
real calibration and regulatory policy, scan, association, protected traffic
and a network interface for Arch. The standalone plaintext receive decoder
assumes prior admission. The [guest HTTPS path](XPS-HTTPS.md) is separate.
