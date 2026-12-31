# SC/WH c107: from the stopped probe to a new firmware instance

[WlanRuntime](WlanRuntime.form) is a bounded prefix of radio configuration,
not a link. Its last action rearms RXQ0 after reclaiming the
[TX antenna command](WlanAntenna.md). No channel, transmit permission,
scan, association or network interface follows from that result.

## Why two loads

Linux v7.3.6 [mld/mld.c](https://github.com/gregkh/linux/blob/v7.3.6/drivers/net/wireless/intel/iwlwifi/mld/mld.c#L433-L460)
loads regular firmware, gets NVM, flushes notifications and **stops** it.
Later [iwl_mld_start_fw](https://github.com/gregkh/linux/blob/v7.3.6/drivers/net/wireless/intel/iwlwifi/mld/fw.c#L521-L543)
loads regular firmware again. The PHY command on that load has the NVM
masks available. Appending runtime commands to the still-live probe would
both miss the new PHY policy and use the wrong command sequence.

1. Complete the [cold path](../../docs/XPS-WIFI.md) through `scService`
   serial 13, NVM v5 and **all four** successful `scClose` transitions.
   Keep the first arena and translation pages quarantined. A successful
   APM stop is not proof that bus mastering ended or translations retired.
2. Externally ensure the same board is stopped, prior interrupts and DMA
   are excluded, old mappings revoked and invalidated, and another cold
   load is permitted. Reserve a fresh nonzero epoch, a disjoint 3 MiB
   arena, non-overlapping IOVA range, physical backing and five fresh
   translation pages. Keep the same stable 16 KiB aperture mapping and
   the same immutable authenticated c107 image. Do not recycle the probe.
3. Repeat `scPrepare`, `scWake`, `scBind` and `scService` **0 through 8**
   for this new instance, including the independent ALIVE and PNVM path.
   After the new INIT_EXTENDED_CFG reply, call `scRuntime`, not `scService`
   or `scProbe`. One CPU issues everything serially. Never interleave the
   individual component procedures with either public service entry.

## Runtime entry

`scRuntime(a, epoch, step, 0x61f1f, bar, note)` uses the [same ordered
port](WlanPort.form) as the probe. `note` points to an aligned, backed,
immutable, disjoint little-endian `u64[4]`: source, monotonic microseconds,
old arena address and old epoch. The last two fields are required only on
step 9 and must both be zero thereafter.

| Step | Source | Input | Result and action |
| --- | --- | --- | --- |
| 9 | 16 | No pending RX, old stopped probe | `1`, post constrained PHY, Q0 bell 2 |
| 10 | 0 | PHY transport reply | `0x100`, rearm RXQ0 |
| 11 | 0 | Unsolicited INIT_COMPLETE | `0x100`, rearm RXQ0 |
| 12 | 16 | No pending RX | `1`, post TX_ANT_CONFIGURATION_CMD, Q0 bell 3 |
| 13 | 0 | Its solicited reply | `0x100`, rearm RXQ0, phase 13 |

The grant retains `scService` bits 0..4, 8..12 and 17. It replaces the
first-load neutral claim with **bit 18**: the above handoff is valid,
exclusive, current and remains intact, the new instance uses the same
board, ALIVE SKU, platform policy and firmware, no user chain restriction
or nonzero WPFC filter applies, no diagnostic command is required, and no
other command, interrupt or packet can intervene. Require a protected
CPU-only control page, no DMA alias, the NIC lock, RF and platform
permission for these initialization commands, a stable ordered UC window,
coherent descriptor release before the bell, acquire before the loan and
confirmed completion of each preceding issue. No implicit DMA barrier,
clock, mapping or real interrupt is supplied by the driver. Source 16
attests the 16-vector topology without delivery. Source 0 attests an
isolated delivered RXQ0 interrupt, not just zero cause words.

The driver confirms the old halted epoch, close cursor 4, issue cursor 14,
retired command, matching BAR, silicon pair and image identity, disjoint
CPU/IOVA/table ranges and consistent NVM count. It reads only the old
private control page. The checks do not identify a physical board or
prove physical isolation. The ALIVE SKU match is an explicit precondition.
The normalized 512 bytes at `a+0xd400` and count at `a+0xd090` are inherited,
not a second NVM reply. A nonzero count excludes the probe submission.
The old epoch at `+0xd098` distinguishes this path from a first load and
prevents another runtime being used as the original probe. `+0xd0a0` and
`+0xd0a8` hold last sample and absolute deadline.

## Termination and evidence

Require nondecreasing time and **strictly less than 2,000,000 µs** from
step 9 through 13, rejecting overflow before starting. This is one local,
conservative envelope. Linux sets `HOST_COMPLETE_TIMEOUT` in
[pcie/gen1_2/tx.c](https://github.com/gregkh/linux/blob/v7.3.6/drivers/net/wireless/intel/iwlwifi/pcie/gen1_2/tx.c#L2555)
and `MLD_INIT_COMPLETE_TIMEOUT` in
[mld/fw.c](https://github.com/gregkh/linux/blob/v7.3.6/drivers/net/wireless/intel/iwlwifi/mld/fw.c#L198-L199)
separately to `2 * HZ`. Neither is a hardware progress guarantee. The
caller must enforce expiry **even without an IRQ**. Pass a null `note`
for the outstanding step on timeout or revocation. A stale epoch or step
returns zero without issuing an action. An active refusal returns zero,
latches issued cursor 15 and phase 0, and requires external containment
and quarantine. Do not retry or interpret stale lists or copied data.

After a successful final rearm and external completion confirmation,
use the same `scClose` sequence as for the probe. It sees phase 13, an
idle Q0 with sequence 2 reclaimed, and a real nonzero inherited NVM count.
Both arenas remain quarantined. Neither epoch grants DMA reuse.

[Form laws](WlanRuntimePlan.form) check admission, record transfer,
deadline, refusal before GP on expiry, isolated completion, retirement and
issue against the implementation flows. [Guest vectors](WlanRuntime.inc)
exercise both loads, last valid microsecond, stale calls and 36 active
faults, including a missing IRQ. [The replay helper](sc_runtime.h) uses
independent RAM observations. Its board responses, clock, platform grants,
NVM and interrupt delivery are synthetic even when firmware bytes come
from the digest-bound installed image. No device is accessed or firmware
executed by these tests.
