# Resident instruction calibration (M2.13)

Run `python3 -B scripts/kernel/measure.py` from the repository root. There are
no arguments. It needs the existing `.lake/serverless/resident.elf` and
`.lake/build/bin/residentCheck`, Linux, a C compiler, pkg-config, GLib headers,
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

`Wire` counts socket bytes, not predictor framing or UART line bits. Each batch
sends a two-byte mask and, per owner, a two-byte length, packet and 17-byte ACK.
It receives 35 bytes per owner and a 12-byte trailer. Full: **5166 bytes**.
The wrap batch includes a cancellation and a rejected empty packet. Of 21
dispatches, 19 pay for execution, including the empty program and invalid opcode.

| Guest slice (hex instruction starts) | Comparison | Observed |
| --- | --- | ---: |
| `form_ready` `[11ec40,11ecee)` | 22 per call + 16 per probe, including one 16-probe miss per batch | 1904 |
| `ServiceResidentStage` `11e6cb` through CALL `11e70e` | 12 if empty, otherwise 13 + 5 per code byte | 20751 |
| `ServiceResidentResetRun` `11e713` through `11e77c` plus its callee | 4126 per paid call | 78394 |
| `form_invoke` `[200030,2001a1)` | pre-RET, at most 391020 summed | 139040 |
| User CALL `200000`, RET `2001a1`, INT `200005` | 3 per paid call | 57 |

The ready cursor starts at 15 and advances only on hits. The scrub gate opens
at CALL `11e727` and closes after counting RET `100723` of `form_reset`
(entry `1006c0`). This assumes the normal non-reentrant path and excludes the
other reset. Fault and timer probes are outside both user counters.

`X64GuestWrapperLow.StagedReturn` bounds the pre-RET path by `95*length + 75`.
In addition to summing that bound, the script checks an independent branch
count from the fixed public programs: base 22, NOP 21, increment 38 (37 on
wrap), decrement 45 (40 on wrap), invalid 41 then stop. This exact prediction
is a regression calculation, not a new theorem.

These are TCG instruction execution callbacks, not retirement measurements.
The comparison assumes this witness's virtual layout and successful paths.
Aggregate equality can hide offsetting deviations. It does not establish a
per-call bound experimentally, verify QEMU, cover polling or interrupt handlers,
or imply anything about elapsed time, hardware cycles or other workloads.
