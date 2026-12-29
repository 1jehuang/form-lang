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
command-version entries and eight embedded PNVM variants. The guest tries
each variant in its own synthetic epoch. This is **not** identification of
the physical board's calibration. CSR samples, elapsed waits, access rights,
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

1. `scPrepare` validates the board and firmware layout. [WlanClock](../scripts/xps/WlanClock.form)
   executes outstanding power reads and writes. `scBind` requires the matching
   power and DMA inputs. The timing and mapping grants are external.
2. [WlanDispatch](../scripts/xps/WlanDispatch.form) produces twelve batches.
   [WlanProbe](../scripts/xps/WlanProbe.form) adds the NVM request and reply.
   [WlanPort](../scripts/xps/WlanPort.form) consumes each fresh batch in order,
   pins the 16 KiB aperture and advances a private cursor at `a+0xdf00`.
   After an active issue failure the cursor is terminal. A zero return never
   authorizes continuing with later records.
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

## What is checked

The [normal build](../scripts/xps/platform_io.py) checks 166 flows, 177 cuts
and 149 laws in 60 units and verifies the linked instructions. Both guest
callers require the exact checked code again in their final ELF. The tests
challenge 60 repinned flows, 148 paired source/plan changes and twelve
linked-byte changes. The expected named check must fail, not just a hash.

The Linux and Form KVM observers matched all 61 rows. The [RAM oracle](../scripts/xps/sc_aperture.h)
compares the whole window and adjacent pages after every batch. It seeds
repeated masks and rearm destinations with different bytes and inverts
outputs before replaying an expired serial. These checks observe final
memory, **not** device ordering, write posting or W1C behavior. The matched
flows constrain the CPU operation sequence separately.

Open: a physical Form boot, PCI and interrupt ownership, UC mapping,
hardware DMA containment and invalidation, device completion and recovery,
real calibration and regulatory policy, scan, association, protected traffic
and a network interface for Arch. The standalone plaintext receive decoder
assumes prior admission. The [guest HTTPS path](XPS-HTTPS.md) is separate.
