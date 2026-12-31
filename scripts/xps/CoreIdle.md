# Suspend to idle in S0

[CoreIdle](CoreIdle.form) coordinates an S0 idle attempt on a private
[CorePark](CorePark.form) ledger. It commits entry, cancels on an intervening
wake, checks a wake against fresh topology and gates return to RUN. It never
arms an S3 wake vector, writes a power register, evaluates AML, or executes a
processor idle instruction. The guest test uses synthetic RAM. A Linux
`s2idle` selection does **not** establish that a particular FADT, wake
source, device power state or platform residency has been observed.

## Owner contract

A single trusted BSP serializes all calls, including `pmAck` and wake
notifications. Use private, disjoint, stable, backed, nonwrapping buffers.
Words below are aligned little-endian u64. Keep the ledger exclusively under
these transitions. Do not mix it with S3 or call raw `pmBegin`, `pmSleep`,
`pmAbort`, `pmResume`, `pmFinish` or internal `ciSample` on it. The authority
must authenticate reports and AP identities, freeze submissions, establish
and maintain device/DMA isolation, and keep topology fixed through RUN.

* `s[0..9]` starts zero. Words 0–5 are the CorePark phase, epoch, CPU count,
  saved map pointer, participant count including the BSP, and AP ack bits.
  Words 6–9 hold the last consumed serial, armed source mask, event counter,
  and pending mask at successful wake or entry cancellation. A new park clears
  the previous cause. No reset, reuse, or wrap while old messages can survive.
* `saved` and `fresh` are independent, already checked [CoreMap](CoreMap.form)
  images: BSP slot followed by `n` unique `uid << 32 | apic` identities,
  `1 <= n <= 64`. Keep `saved` immutable until RUN. Reacquire `fresh` on wake.
* `t` is an immutable nine-word **owner ticket** for this ledger and call.
  The owner supplies a newly collected snapshot, not a relabelled old one.

| Word | Meaning |
| --- | --- |
| 0 | Nonzero epoch. Next epoch for begin, current epoch otherwise. |
| 1 | Required phase: 0 RUN, 1 PARK, 2 IDLE, 3 RELEASE. |
| 2 | Strictly increasing serial across phases and attempts. |
| 3 | Exact quiescence coverage `0x3f`: bits 0–5 are NVMe, radio, display/GPU, audio, I²C/input and **all remaining** owners. No missing or unknown bits. |
| 4, 5 | Outstanding DMA and busy-device counts. Both must be zero. |
| 6 | Mask of qualified, enabled idle wake sources. The owner fixes the meaning of all 64 bits. Zero at finish means normal routing restored. |
| 7 | Pending wake mask. Keep causes latched until delivered or explicitly handled by the owner. |
| 8 | Nonwrapping event counter, advanced even for wake events whose pending bits have since cleared. |

The mask and counts are owner evidence, not register readback. For RELEASE
they mean every owner is restored or safely contained, with submissions still
frozen. The protocol does not prove the truth, currency or completeness of
externally supplied evidence. Protect the final sample, entry and handoff to
the wait loop under the same wake synchronization. A wake after commit must
be delivered even if the BSP has not yet waited. See the lost-wakeup rule in
[Linux v6.18 `s2idle_enter`](https://github.com/torvalds/linux/blob/v6.18/kernel/power/suspend.c#L91-L131).

## Transitions

1. `ciBegin(s,n,saved,fadt,len,t)` validates the table and RUN ticket, a
   nonempty armed mask, no pending wake and a nondecreasing event counter
   with room for a wake. It calls `pmBegin` and returns the new epoch `e`,
   or zero. Tell APs to enter the idle loop. Submit authenticated park acks
   with `pmAck(s,e,1,slot,identity)`. Acks are for this epoch, not offlining.
2. `ciEnter(s,e,t)` checks fresh PARK evidence and unchanged routing. **Only
   1 commits IDLE**, through `pmSleep` with every AP parked. A pending wake
   or advanced counter instead calls `ciAbort` and returns **2 (RELEASE)**,
   even if the latch already cleared. To abandon an incomplete or failed
   park explicitly, `ciAbort(s,e)` returns 1 on RELEASE, only from PARK.
3. `ciWake(s,e,t,n,fresh)` requires fresh IDLE evidence, unchanged routing,
   a nonempty subset of armed causes and a newer event counter. It rejects
   the saved pointer as `fresh`. Only `pmResume` success after comparing
   the entire fresh map permits RELEASE and returns 1. A bad map leaves the
   system in IDLE. Abort cannot bypass this check, even after a failed wake.
4. In either RELEASE path, tell **all** APs to resume, including those with
   unconfirmed park requests. Collect `pmAck(s,e,3,slot,identity)` only after
   each AP fences late park messages. `ciFinish(s,e,t)` requires restored
   routes, no pending cause, no event rollback and fresh RELEASE evidence.
   Only `pmFinish` success returns 1 and permits thawing submissions.

Zero means no phase transition. Once ledger, ticket phase, epoch, serial and
serial headroom match, the serial is spent **even on refusal**. Only that
word can change on failure. Never retry with the same evidence. A ticket
must leave at least `3 - phase` newer serials for uninterrupted success.
Exhaustion, inconsistent ownership or irrecoverable topology requires
external containment, not ledger reset or an optimistic release.

## Checked boundary

`ciFadt` accepts a backed snapshot with at least 276 available bytes, `FACP`,
exact length 276, major 6, minor byte 5 or 6, zero reserved byte 111 and a
valid [dmSum](Dmar.form) checksum. Flags at offset 112 must set bit 21, clear
bits 24–31 and avoid reserved cache encoding `11b`. Either value of bit 20
is allowed because no fixed-register interface is used. This is a profile
filter, not root discovery or complete ACPI validation. See ACPI 6.6
[§5.2.9, tables 5.9–5.10](https://uefi.org/specs/ACPI/6.6/05_ACPI_Software_Programming_Model.html#fixed-acpi-description-table-fadt)
and [§5.6.4.3, wake GPEs](https://uefi.org/specs/ACPI/6.6/05_ACPI_Software_Programming_Model.html#general-purpose-events-in-low-power-s0-idle).
Physical integration still owes trusted discovery, `_PRW`/GPE routing,
platform-specific [constraints and notifications](https://github.com/torvalds/linux/blob/v6.18/drivers/acpi/x86/s2idle.c),
device suspend/restore, timers, AP execution, IRQ delivery and recovery.

[CoreIdlePlan](CoreIdlePlan.form) binds each flow and the sample cut. Eight
independent trace laws order the guards, calls and publication under explicit
handler invariants. [CoreIdle.inc](CoreIdle.inc) exercises normal wake, partial
park abort, pending and cleared wake races, stale or consumed evidence,
changed topology, AP fencing and the last representable one-CPU cycle. These
are separate checks of supplied observations, not proof of physical sleep,
wake liveness, timing, power use, or hardware safety.
