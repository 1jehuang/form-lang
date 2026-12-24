# Even G2: can we get back to stock?

**Do not flash the retail pair.** As of December 24, 2026, we have no
verified way to restore either arm (temple) if its normal firmware cannot
start after a restart. This is a gap in the evidence, not a finding that
the hardware is unrecoverable. No glasses, phone or case were accessed.
An arm's **app** here means its embedded software, not the phone app.

## Next step: ask Even

Keep the reported glasses firmware **`2.5.1.1.2`** as written. In the Even
app, check [My Devices → Even G2 → Glasses Info → Firmware Version][info]
without starting an update. Record the phone app and case versions
separately if available. Don't infer either arm's individual build from a
single label. Even's [version comparator][versions] treats `2.5.1.1.2` and
`2.5.1.12` as different.

Suggested message for [Even Support][support] (not sent):

> My retail Even G2 reports firmware `2.5.1.1.2`. I'm checking recovery
> options before any experiment. If the left or right temple cannot start
> its application or connect over Bluetooth after a restart, can that
> temple return to the original official firmware without the other temple
> running? What if neither starts? Is there automatic rollback or a
> supported recovery procedure for this revision, including after a power
> interruption? Can the same build be restored, and how is each side
> verified afterward? If service is required, is it a repair or replacement?

Keep serial numbers, licenses and personal logs out of this repository.

## What the available routes establish

* **Even app.** Even's guides for failures [below 50%][early] and [at or
  above 50%][late] cover retries, restarts, reconnection and escalation.
  A restart can clear a transient problem. Neither guide says a factory
  reset reinstalls the original firmware on an arm that cannot boot.
* **Enterprise SDK.** [Firmware 2.5.0 or later and a device license][sdk]
  are prerequisites. A version string alone does not establish eligibility.
  [Updating][ota] requires a ready pair and a complete G2 firmware package
  for that model, not the 180-byte [simulator image](README.md).
  [Native SDK][events] `recovering` concerns a broken transfer. Cancel does
  not undo accepted bytes. Even 100% transfer is not `succeeded`. Success
  means both versions match after reconnect, from [one authenticated pair
  response][versions]. It does not demonstrate recovery from a failed boot.
* **Charging case.** Even documents a [case restart][restart] for a frozen
  display, not a firmware rollback. The community [SybilSight tool][case]
  requires a running arm for reinstall. On `2.2.6.10`, its authors
  [reported][observed] a silent left arm recovering by reset alone and,
  separately, a right arm accepting a stock image. Their [analysis][older]
  distinguishes retrying a staged install from reverting to a known-good
  image. Their [separate discovery probe][probe] cannot restore an image.
  None of this establishes rollback on `2.5.1.1.2`.
* **Other updaters.** The `g2flash` authors [warn][crash] that an early boot
  crash can prevent further over-the-air updates. Their [modified build][label]
  can report the stock version number. Matching versions alone therefore
  cannot establish which software is running.

## What would change the decision?

Require a vendor-supported recovery path or protected fallback that survives
the proposed change. Get evidence for the same hardware, case and firmware
revision from Even or a supervised test on designated lab hardware. Do not
cause a failure on the owner's glasses to fill this table.

| Starting condition | Required observation | Evidence |
| --- | --- | --- |
| Left app cannot start | Restore left without either app, preserve right | Missing |
| Right app cannot start | Restore right without either app, preserve left | Missing |
| Neither app starts | Restore both without first connecting a working pair | Missing |
| Restoration interrupted | Recovery still available after power returns | Missing |

For each case, require the original authorized stock build, evidence of
its identity beyond a version label, and a fresh cold start with both
displays, controls and pairing checked. A replacement unit is not a
restored unit. Recovery would still not establish native Form Kernel entry.

## Check the argument offline

Run from a trusted checkout with Python 3.11+ and the pinned Form checker.
No emulator, device access, network or firmware package is required.

```sh
sha256sum -c bootstrap/form.sha256
./form --check experiments/m55-boot/Recovery.form
python3 -B experiments/m55-boot/test_recovery.py -v
```

[Recovery.form](Recovery.form) models each arm as `down` (no updater even
after restart), `live`, `matched` (target version reported) or `stock`
(independently checked after cold start). A Bluetooth dropout alone is
not `down`. A paired update needs two working apps. To give recovery the
benefit of the doubt, the model also allows an ideal updater for **one**
working arm without its peer. Either arm can fail at any time. A hypothetical
rescue capability works without either app and stays available across faults.
That persistence is an assumption, not a property proved for the G2.

`accessOrigin` proves by induction that every arm accessible at the end of
a finite history was accessible at the start. `leftRequired` and
`rightRequired` apply even with a healthy peer. `finishLeft` and
`finishRight` show how one accessible arm can reach `stock` without
changing its peer's state. `restore` combines them into one successful
continuation, not a guarantee of progress through endless faults.
`normalReturn` and `lateFailure` share the same version report but have
different outcomes.

[The tests](test_recovery.py) ask Form for a path or a proof of impossibility
for every start and rescue combination. With no rescue, **9 of 16** starting
pairs can reach two checked arms. All seven starts with a `down` arm fail.
With only left or only right rescue, 12 of 16 succeed in each case. With
both, 16 of 16 succeed. These are model cases, not success rates. Separate
checks cover an interruption after a version report on each side. They
reject borrowing a rescue capability from the opposite arm, substituting
a version report or one cold check for two, and using the paired updater
when either arm is down.

[info]: https://support.evenrealities.com/hc/en-us/articles/13499311356943-Update-Even-G2-Firmware
[support]: https://support.evenrealities.com/hc/en-us/requests/new
[early]: https://support.evenrealities.com/hc/en-us/articles/17131872435599-G2-Firmware-Update-Fails-Below-50-Progress
[late]: https://support.evenrealities.com/hc/en-us/articles/17131932084111-G2-Firmware-Update-Fails-at-50-Progress-or-Above
[restart]: https://support.evenrealities.com/hc/en-us/articles/17141832541839-The-G2-Display-Is-Frozen
[sdk]: https://hub.evenrealities.com/docs/enterprise
[ota]: https://hub.evenrealities.com/docs/enterprise/ota
[events]: https://github.com/even-realities/enterprise_sdk/blob/3a773835317ee2ab1be200785f37c7109ef57901/docs/enterprise/enterprise-android-sdk.md#L368-L385
[versions]: https://github.com/even-realities/enterprise_sdk/blob/3a773835317ee2ab1be200785f37c7109ef57901/native/android/src/main/kotlin/com/evenrealities/devices/G2OtaVersionWire.kt#L3-L25
[case]: https://github.com/AM-Guru/SybilSight-webflasher/blob/fa785dcdd1ad26a4ee44f10c1799cf0ee4a2314f/README.md#L107-L116
[observed]: https://github.com/AM-Guru/SybilSight-webflasher/blob/fa785dcdd1ad26a4ee44f10c1799cf0ee4a2314f/README.md#L514-L545
[older]: https://github.com/AM-Guru/SybilSight-webflasher/blob/fa785dcdd1ad26a4ee44f10c1799cf0ee4a2314f/README.md#L151-L166
[probe]: https://github.com/AM-Guru/SybilSight-webflasher/blob/fa785dcdd1ad26a4ee44f10c1799cf0ee4a2314f/README.md#dead-application-recovery-candidates
[crash]: https://github.com/jimrandomh/g2flash/blob/f3473379c1a82f3600e048cab22d4cacf948c7a7/README.md#L29-L33
[label]: https://github.com/jimrandomh/g2flash/blob/f3473379c1a82f3600e048cab22d4cacf948c7a7/README.md#L72-L75
