# Resident instruction calibration (M2.13)

Run `python3 -B scripts/kernel/measure.py` from the repository root. There are
no arguments. First run `scripts/kernel/build.sh` with the repository Lean
toolchain to build the checked image, predictor and invoice imports. Keep
`lake` on PATH. It also needs Linux, a C compiler, pkg-config, GLib headers,
QEMU system x86-64 with matching plugin headers, `timeout` and `prlimit`.
The run builds only a temporary plugin. `machine.sealed` checks the resident
against `machine.SHA256` before passing the sealed descriptor to QEMU.

This is a disposable development microvm using `isolation.command`, **not**
the guarded admission path. No real accounts, locks or external packets.
`Machine` still uses a fresh nonce and checks every reply against the streaming
Lean predictor. The public workload, masks, ledger and costs are fixed. Private
socketpairs carry the protocol. The plugin uses no register or memory callbacks,
keeps no event log and emits only five totals at exit. QEMU is limited to one
vCPU, 30 CPU seconds and a 45-second timeout with a two-second kill grace.

## Observed with QEMU 11.1.4

Each run boots three times with separate predictors and plugin counters. After
each clean guest exit, `Capture` writes the two public socket byte streams
(including ACKs) to temporary files removed after comparison. To price an
existing public fixture separately, run:

```sh
lake env lean --run scripts/kernel/Invoice.lean TO_GUEST FROM_GUEST
```

[Invoice.lean](Invoice.lean) emits five integers in the order below or fails
without an invoice. It receives no counters, masks or expected replies from
the plugin. [`invoice_iff`](../../FormLang/Architecture/ServiceResidentInvoice.lean)
requires an exact complete session. `invoice_execution` relates that session
to the modeled startup and execution. `Execution.invoice_exact` identifies
the scheduler count, combined service cost, reset and wrapper counts and
bounds the total. The harness checks all five fields against the independent
plugin observations and fixed regression vectors, including under `-O`.
The guarded TCG and KVM tests also change an ACK and a DONE byte separately
and require rejection with no counts printed.

### Mixed session (1024 initial fuel per owner)

Four independent boots returned status 33 with these same counts. In a separate
negative check, increasing only the expected ready total by one in memory
failed the comparison even under Python `-O`.

| Exchange | Host to guest | Guest to host |
| --- | ---: | ---: |
| Boot, all 16 enabled | 266 | 20 |
| Full `0xffff`, 256 valid operations each | 4594 | 572 |
| Sparse `0x1008`, empty program and paid invalid | 67 | 82 |
| Wrap `0x4021`, dispatch 14 then 0 then 5 | 85 | 117 |
| Stop | 2 | 12 |
| Total | 5014 | 803 |

`Capture` counts socket bytes, not predictor framing or UART line bits. Each batch
sends a two-byte mask and, per owner, a two-byte length, packet and 17-byte ACK.
It receives 35 bytes per owner and a 12-byte trailer. Full: **5166 bytes**.
The wrap batch includes a cancellation and a rejected empty packet. Of 21
dispatches, 19 pay for execution, including the empty program and invalid opcode.

| Guest slice (hex instruction starts) | Comparison | Observed |
| --- | --- | ---: |
| `form_ready` `[11ec40,11ecee)` | 22 per call + 16 per probe, including one 16-probe miss per batch | 1904 |
| `ServiceResidentStage` `11e6cb` through CALL `11e70e` | 12 if empty, otherwise 13 + 5 per code byte | 20751 |
| `ServiceResidentResetRun` `11e713` through `11e77c` plus its callee | 4126 per paid call | 78394 |
| `form_invoke` `[200030,2001a1)` | pre-RET, at most 19 × 11538 | 139040 |
| User CALL `200000`, RET `2001a1`, INT `200005` | 3 per paid call | 57 |

The ready cursor starts at 15 and advances only on hits. The scrub gate opens
at CALL `11e727` and closes after counting RET `100723` of `form_reset`
(entry `1006c0`). This assumes the normal non-reentrant path and excludes the
other reset. Fault and timer probes are outside both user counters.

The invoice uses `Guest.meter` instead of duplicating branch costs in Python:
base 22, NOP 21, increment 38 (37 on wrap), decrement 45 (40 on wrap),
invalid 41 then stop. For a program of length n ≤ 256 the exact maximum
before RET is [22 + min(45n, 11516)](../../FormLang/Architecture/ServiceResidentMeterMax.lean).
These counts are modeled instructions, not fuel debits or cycle costs.

### Bit count and Hamming distance (one batch, separate boot)

The [service frontend](service.py) builds actual packets with 255 fuel per
account. Slot 1 counts the ones in 85 copies of `101`. Slot 12 compares
15 copies of `ab55` followed by `ff` to 15 copies of `a0ff` followed by
`00`. The answers are 170 and 113, with balances of 0 and 7. The two jobs
cover 503 bits and the [price theorem](../../FormLang/Architecture/ServiceResidentBitPrice.lean)
gives 2 × 22 + 503 × 21 + 283 × 17 = 15418 pre-RET Invoke instructions.
The reference vector is `530 2541 8252 15418 6`, with 835 bytes to the guest
and 114 returned over the session. The host does not supply either answer.

### Joint peak (one batch, separate boot)

All 16 accounts start at epoch 0 with 256 fuel. The `0xffff` batch sends
each owner an epoch-0 packet with input 255, 255 decrements (`02`) reaching
zero without wrapping, then invalid opcode `ff`. Every reply was `(2, 0, 1, 0)`:
invalid, canonical zero value, epoch 1, no remaining fuel (charge 256).

| Selected slice | Calculation | Observed |
| --- | --- | ---: |
| Ready | 16 one-probe hits and one 16-probe miss | 886 |
| Stage | 16 × (13 + 5 × 256) | 20688 |
| Scrub | 16 × 4126 | 66016 |
| Invoke before RET | 16 × (22 + 255 × 45 + 41) | 184608 |
| Wrapper | 16 × 3 | 48 |
| Total | Selected slices only | 272246 |

This is the concrete fixture for `ServiceResident.joint_peak`, not a proof
that the emulator implements the model. The batch alone used 4594 sent
and 572 received bytes. Including boot and stop gives 4862 sent and 604
received, **5466 session bytes**.
In a separate negative check under Python `-O`, adding one to each of the
five observed slice counts or either session byte count, one at a time,
failed all seven comparisons as expected.

### Limits for all sessions

These are TCG instruction execution callbacks, not retirement measurements.
The comparison assumes this witness's virtual layout and successful paths.
Aggregate equality can hide offsetting deviations. It does not establish a
per-call bound experimentally, verify QEMU, cover polling or interrupt handlers,
or imply anything about elapsed time, hardware cycles or other workloads.
