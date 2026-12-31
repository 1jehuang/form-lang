# HID over I²C session (1.00 subset)

[PadSession.form](PadSession.form) combines the request, bus, descriptor,
report and motion routines. It does not discover devices, call firmware,
read a controller or send desktop events. The two backends encode the same
transaction. **Submit it on one backend only.**

This is the generic session. For the exact XPS `06CB:D01D` layout on
LPSS, use [PadLink](PadLink.md) instead. It drives the controller and
the product-specific `psEvent` session, including the Input Mode write
and mandatory [feature readback](PadConfirm.md) before input.

## State and events

Use one exclusive, stable, eight-byte-aligned 4,496-byte RAM block per
session. Pointers and integers are little-endian x64. Keep it stationary
until all outstanding transfers have completed or been quiesced. Start
only on an idle transport with a qualified ACPI descriptor register and
slave address. Call `tpStart(s, descriptorRegister, backend)`, then
`tpEvent(s, event)` with the same state. Interpret each result as follows:

| Result | Caller action | Next successful event |
| --- | --- | --- |
| 1 | Complete exactly one transaction, including the full requested read. | 1 |
| 2 | Wait for the device's level-triggered interrupt. | 2 |
| 3 | Wait for the device-specific power-on delay. | 3 |
| 0 | Stop; discard the transfer, release input and recover the bus. | None |

Report timeout or failure as event 0. An unexpected event or malformed
report stops the session and clears held contact and button state. A new
start after recovery is required. The caller enforces deadlines; a poll
count does not measure elapsed time.

* Backend 1: at byte 64, a PI 1.9 X64 `EFI_I2C_REQUEST_PACKET`. Read the
  64-bit operation count and only the indicated 16-byte entries: flags,
  byte length (both 32-bit), then buffer address. Use one combined request
  for a prefix followed by a read. Do not signal completion on a short read.
* Backend 2: [PadBus](PadBus.md) starts at byte 192. Feed snapshots to
  `pbiPump(s + 192, raw, tx, rx)` as documented there. Bytes 320–335 hold
  drained RX data and 336–399 hold the next TX commands. Success requires
  status 2. The poll budget is 4,096 per transfer.
* The write prefix starts at byte 256 and the read buffer at byte 400.
  The caller owns the buffer only for the selected operation. Leave all
  other state alone. For EFI the transport fills the read buffer directly;
  for LPSS the pump fills it from the RX snapshots.

## Sequence and limits

Read the 30-byte HID descriptor, set power on, wait for settling, then
reset. On the reset interrupt, read the maximum input length and require a
zero length word. Only then request the report descriptor (93–289 bytes).
After enumeration each interrupt requests a full input buffer. This subset
requires distinct valid device registers, one of the exact layouts accepted
by [PadReport](PadReport.form), and an input maximum of at least
`7 + 5 × slots` and at most 4,096 bytes. The caller is responsible for
selecting the matching operating mode. No feature negotiation is attempted.

After each accepted sample read eight 64-bit fields at byte 128:
`x, y, button, active, contact ID, previous X, previous Y, layout`.
The cursor starts at (320,200) and stays inside 640×400. Only one confident
tip drives movement. Integer deltas do not accumulate fractional motion.
This is a state update on a synthetic event stream, not a demonstration
of physical touch, multitouch gestures or a moving firmware cursor.
