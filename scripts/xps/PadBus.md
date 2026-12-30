# PadBus LPSS / DW_apb_i2c snapshot contract v1

These are required integration preconditions, not claims about detected silicon.
Assume an exclusive, idle, clocked, out-of-reset LPSS DesignWare controller,
correct pad routing/power, 32-bit little-endian register view, single 7-bit
master, TX and RX FIFOs each 16 deep, explicit STOP/RESTART supported,
and bus hold across empty TX until STOP. Require board-qualified timing,
clock stretching and adequate polling service. No register access in this module.

Caller setup model (byte offsets): disable IC_ENABLE 0x6c and wait for
ENABLE_STATUS 0x9c bit 0 clear with independent deadline. Configure IC_CON
0x00 master bit 0, speed bits 2:1 (1 standard or 2 fast), restart bit 5,
slave disable bit 6, IC_TAR 0x04 unshifted address, appropriate SCL high/low
counts and SDA hold. Mask interrupts for polling, start with empty FIFOs and
cleared stale causes, enable and confirm. DATA_CMD 0x10 low byte data, bit 8
read, bit 9 STOP, bit 10 RESTART. Capture TX_ABRT_SOURCE before clearing
abort. On error quiesce and recover controller before resetting software.

All arguments/results u64. s is exclusive aligned nonwrapping 4304-byte RAM.
Offsets 0..63: eight u64 phase, batch count, prefix sent, reads issued,
received, prefix length, read length, poll budget. Caller only fills prefix
at 64 (64 bytes) and RX bytes in FIFO order at 128 (16 bytes). Batch is
16 u32 at 144. Received data starts at 208, valid on success only. Reset
invalidates old lengths, does not erase buffers. Never modify private counters.

pbiReset(s,nw,nr,budget): nw <=64, nr <=4096, nonempty, budget positive.
For a 30-byte descriptor use nw=2 with low then high register bytes, nr=30.
For fixed-length HID input use nw=0 and validated maximum report size,
then validate the embedded length separately. No variable-length termination.

pbiPump(s,raw,tx,rx): coherent RAW_INTR_STAT (0x34), TXFLR (0x74), and
count drained from RXFLR (0x78) into snapshot. Supply fault bits even if
masked. Sample TX after draining or otherwise ensure a consistent snapshot.
If STOP_DET arrives during collection include all final bytes and final TX
level before presenting STOP. Assume raw bits 0..11 only: reject 0x8ab
(FIFO errors, RD_REQ, RX_DONE, GEN_CALL), abort on 0x40, complete only
on 0x200 with empty TX and all bytes accounted. Not all impossible traces
can be detected. Submit exactly count commands in order once before next
snapshot, or abandon and recover. Read credit includes every undrained
request, even if TX is empty. Budget counts active polls, not wall time.
Return 1 active, 2 complete, 3 abort, 4 exhausted, 5 invalid. Terminal
states latch until reset. No partial-result consumption on failure.

pbiReadFlags proves the symbolic command observation at the request cut.
Architecture flows tie all cuts to source. The full cross-poll invariant,
controller behavior, snapshot coherence and hardware integration are not proved.

## LPSS register transport (PadPort profile v1)

For a pending backend-2 session transfer, [PadPort.form](PadPort.form)
implements the [PadBus](PadBus.md) snapshot contract with actual 32-bit
register accesses. Its only external entry is
`ppStep(d, session + 192, bar, epoch, rights, now_us)`. Do **not** also
call `pbiPump`, submit a firmware packet or issue any helper directly.
When using a session wrapper, let that wrapper make the call and deliver
its result. Each call returns:

* `1`: poll again on the same lease, including while aborting or disabling.
* `2`: deliver exactly one completion. The pump saw STOP and all bytes,
  and the driver then confirmed disable, empty FIFOs, idle and no late
  fault. Reuse the port only after the session has prepared a new request.
* `0`: fail the session and release input. Do not replay a partial write,
  consume response data, release the mapping or restart on this result.
  Retain ownership through independent containment or recovery. A denied
  call might not have touched the controller at all.

Use a private zeroed, 8-byte-aligned `u64 d[16]`, distinct from the entire
4,496-byte session and from the controller's page-aligned 4 KiB UC mapping.
Fill words 1 through 9 once: nonzero lease epoch, `bar`, 4096, unshifted
slave (8 through 119), speed (1 standard or 2 fast), HCNT (6 through
65535), LCNT (8 through 65535), 24-bit SDA_HOLD (TX bits 15:0 between 1
and LCNT minus 2), transaction timeout (1 through 1,000,000 microseconds).
The board must validate actual clock, counts, filter, stretching and hold
requirements. Numeric ranges are not electrical qualification. Keep the
whole state stationary, serialized, inaccessible to DMA and free of all
aliases, including physical aliases. Scratch, session and page must lie
in the lower 47-bit address range, not in page zero.

Reattest `rights = 31` each poll: 1 exclusive D0 lease for the intended
controller, 2 ordered UC register profile, 4 qualified target and timing,
8 private RAM and no DMA, 16 monotone microseconds, adequate polling and
prior accesses complete. No competing firmware, handler, other master,
power change or edits between calls. Require a clocked, out-of-reset,
initially idle controller, routing and power already established. Assume
little-endian ordered dword accesses and posted writes flushed by same-device
readback. Require DW_apb_i2c type `0x44570140`, version at least `0x3131312a`
(excluding all ones), encoded 16/16 FIFOs, 32-bit APB, fast-capable master,
DMA_CR, programmed-register readback, ENABLE_STATUS, self-clearing ABORT,
empty FIFOs on disable, idle STATUS `0x06`, and the raw cause, explicit
STOP/RESTART and bus-hold behavior in PadBus v1. In particular require
sticky STOP and TX_ABRT until acknowledged, STOP only after final data,
coherent levels, and DATA_CMD reads containing just the byte and optional
FIRST_DATA_BYTE (bit 11). Unknown RAW bits and FIFO errors fail closed.
These preconditions rule out a competing reader, spurious STOP and a
controller that silently drops, duplicates or reorders commands or data.

The driver masks interrupts, disables and waits, clears stale causes,
programs and verifies target, timing, polling thresholds and master mode,
then enables and confirms. It drains at most 16 bytes before sampling TX.
A STOP arriving during collection is deferred to the next snapshot,
not combined with an incomplete drain. Each poll posts at most one
command, completing the pending batch before another snapshot. A RAW
check precedes and follows each store. Abort capture precedes the clearing
read. A held active master can require a separate software abort before
disable. A lost grant never authorizes an emergency store.

The transaction has 16,384 follow-up polls and the configured elapsed
window, plus PadBus's independent budget of at most 4,096 snapshots.
Recovery gets a separate 4,096 polls and 10,000 microseconds. Equality
with a time limit is expiry. A stalled clock still spends poll credit.
These are admission bounds, **not** wall-clock or device-cycle guarantees.
No progress can be inferred if a register access itself stalls. The
caller must bound the time between polls and contain a nonresponding bus.

Words 0 and 10 through 15 are private. For diagnostics `d[0]` is 0 ready,
1 waiting to program, 2 waiting for enable, 3 collecting, 4 finishing,
5 posting a held batch, 6 waiting for abort, 7 waiting for disable after
failure, 8 failed with disabled/idle observed, 9 recovery expired. Neither
8 nor 9 authorizes reuse. `d[15]` retains the first captured abort as
`(RAW_INTR_STAT << 32) | TX_ABRT_SOURCE` during recovery.

The checked architecture flows and laws cover symbolic register accesses,
guards and transitions. The linked proof checks instruction slices against
this build. The guest vectors use private RAM, not a physical LPSS device.
Hardware behavior, board discovery, physical mapping, interrupt delivery,
electrical timing and whole-session liveness remain external obligations.
