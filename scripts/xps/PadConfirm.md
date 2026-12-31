# Confirming Synaptics 06CB:D01D Input Mode

A successful mode write says nothing about the value the device reports.
[PadConfirm.form](PadConfirm.form) is a mandatory part of `psEvent`, not
another public entry. On LPSS call only [PadLink](PadLink.md)'s `plStep`.
No new state, caller event or interrupt source is needed.

## Wire sequence

[PadSynaptics](PadSynaptics.form) requires the exact 853-byte report
descriptor. Under USB HID 1.11 §6.2.2 and HID Usage Tables 1.5 its
Configuration collection declares usage `0D:52`, feature Report ID 4,
size 8, count 1. Microsoft's [Input Mode Feature Report][mode] assigns 0
to Mouse and 3 to Windows Precision Touchpad. ID 4 is specific to this
profile, not the ID of the input frames (3).

Use the command and data register words from the same admitted HID
descriptor, low byte first. Microsoft [HID over I²C 1.00][spec] §§7.2.2–7.2.3
and Figure 8 specify Feature type `11b`, an inline ID below 15, and no
third command byte. See also Linux v6.12 [command encoding and combined
transfer][linux] and [feature type selection][type].

| Pending phase | Host transaction | Successful completion |
| --- | --- | --- |
| 10 | `SET_REPORT`: write `commandLE 34 03 dataLE 04 00 04 03`, STOP | Queue phase 11, return 1. Do not arm input. |
| 11 | `GET_REPORT`: write `commandLE 34 02 dataLE`, repeated START, read four bytes, STOP | Require `04 00 04 03`, publish the layout, enter phase 8 and return 2 for the first input IRQ. |

The little-endian length includes itself, the report ID and the one-byte
mode. The read is fixed to this profile, not the maximum input size. Even
an unset report (zero length), a valid mouse mode or a length with extra
padding fails. Before submission, fill all four receive bytes at `s+400`
with `ff` so no unwritten byte can match. The reply is never taken from
the previous write's payload at `s+262`.

## Transfer and failure boundary

* Use the same private block, device and exclusive lease throughout. Keep
  [PadBus](PadBus.md)'s hardware, timing and ordered-access preconditions.
  LPSS admits phase 11 only for a 6-byte prefix and 4-byte read. Poll
  through STOP, empty FIFOs, disable and any controller recovery. Only a
  successful port result passes completion to the session. The session
  checks bus status 2 and the sent, issued and drained counts `6,4,4`.
* For a direct EFI [session](PadSession.md) use `tpStart(s, reg, 1)` then
  only `psEvent(s, event)`, never generic `tpEvent`. Submit **one** packet
  with both operations. Its second operation's length must remain 4. This
  is not proof of transfer: event 1 must attest the complete fresh response
  from the intended device. Report short transfers, timeouts and failures
  as event 0. Never mix backends or call `psConfirm` directly.
* On failure `tpStop` clears the layout and held input. The link also
  latches quarantine. Do not retry or fall back to mouse or generic HID.
  This does not guarantee controller quiescence.

The [Form laws](PadConfirmPlan.form) cover phase selection, the command
and receive invalidation, paired transfer setup, accounting and the exact
word required to publish the layout. `psFeaturePath` composes the
[session entry and completion cuts](PadSynapticsPlan.form) for native
mode transfers. `ppQueryShape` checks the [port size gate](PadPortPlan.form).
They require the stated read, comparison and call observations, not a
particular timing or a promise of progress. [Guest controls](PadConfirm.inc)
and [LPSS replay](PadLink.inc) use private RAM, synthetic responses and IRQs.

`GET_REPORT` returns a last-known feature. A truthful current response,
no intervening reset or power loss, and fresh subsequent frames are device
preconditions. Reporting may wait until contacts lift. A matching reply
does not prove physical switching, IRQ routing or eventual input. Mouse,
reset and malformed input still stop the session after confirmation.

[spec]: <https://learn.microsoft.com/en-us/previous-versions/windows/hardware/design/dn642101(v=vs.85)>
[mode]: https://learn.microsoft.com/en-us/windows-hardware/design/component-guidelines/touchpad-configuration-collection#input-mode-feature-report
[linux]: https://github.com/torvalds/linux/blob/v6.12/drivers/hid/i2c-hid/i2c-hid-core.c#L188-L310
[type]: https://github.com/torvalds/linux/blob/v6.12/drivers/hid/i2c-hid/i2c-hid-core.c#L639-L667
