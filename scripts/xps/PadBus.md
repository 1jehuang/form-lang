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
