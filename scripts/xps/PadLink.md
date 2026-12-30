# Synaptics 06CB:D01D on LPSS

Use only `plStep(s, bar, epoch, rights, now, event)` on this link. It owns
the [session](PadSession.md), [bus](PadBus.md) and [port](PadPort.form).
Do not separately submit the EFI packet or signal transfer completion.
There is no generic fallback, device discovery or desktop event injection.

## Contract

Reserve a zeroed, exclusive, pinned, eight-byte aligned 4,648-byte RAM
block at `s` disjoint from the 4 KiB aligned UC register page at `bar`.
Both spans must be in the lower canonical half starting at or above 4096.
Initialize `ppStep`'s 128-byte record at `s+4496` as specified in PadPort,
then store the qualified HID descriptor register as a little-endian u64
at `s+4624`. Leave the 4,496-byte session and last two words private.
Reattest the same nonzero epoch, BAR, rights `31` and nondecreasing
microsecond clock per PadPort on every call. No concurrent master, IRQ
handler accessing the controller, DMA, power change or competing writer.
The link RAM must remain safe to stop even if the controller grant expires.

Start once with event **4**. Each nonzero result requests the next event:

| Result | Next event |
| --- | --- |
| 1 | Poll with 1, including during controller recovery. Only port result 2 after disable delivers `psEvent(s,1)`. |
| 2 | Send 2 on the device's asserted level IRQ, not an LPSS FIFO interrupt. |
| 3 | Send 3 after the board-qualified power settling interval. |

The caller owns IRQ delivery, external deadlines and the settling delay.
Send 0 to abandon. Any zero return means stop, release input and quarantine
until independent containment, recovery and fresh initialization. Do not
infer controller quiescence. On valid disjoint RAM the stop path clears
held state and latches 4 at `s+4632`. Invalid RAM bounds, alignment or
overlapping spans cannot promise a state update. After an accepted input
read, consume the eight motion words at `s+128` as in PadSession.

## Wire profile and limits

[PadSynaptics](PadSynaptics.form) applies Microsoft's HID over I²C 1.00
descriptor, power, reset and `SET_REPORT` rules. After reset acknowledgement
it requires all 853 descriptor bytes. USB HID 1.11 §6.2.2 and HID Usage
Tables 1.5 identify the Configuration collection, usage `0D:52`, Report ID
4. Microsoft's Windows Precision Touchpad Configuration Collection defines
Input Mode **3**. The single write is `commandLE 34 03 dataLE 04 00 04 03`.
Successful transport is not feature readback. Assume the device honors
the command and supplies fresh parallel frames. Mouse or malformed input
stops the link. [PadContacts](PadContacts.form) decodes the 42-byte ID 3
frame and [PadMotion](PadMotion.form) updates the cursor and button.

The [Form laws](PadLinkPlan.form) cover the lease, outstanding-event
dispatch, port completion and quarantine cuts under their stated read,
comparison and call observations. The [guest test](PadLink.inc) supplies
only synthetic register state, frames and events. It is not evidence of
physical routing, device timing, feature acceptance or eventual progress.
