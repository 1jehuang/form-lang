# Independent Form kernel: first race checkpoint

Run `scripts/form-kernel.sh` with Lean/Lake on PATH, Python 3, a Linux x86-64
host with GNU binutils and cc, and QEMU system emulators for RV64 and x86-64.
No Rust kernel files, generated bindings or Cargo. For persistent RV64 images,
run `lake exe rv64boot OUTDIR` and use `form-kernel.elf`.

`Sys/KRace.lean` composes four Sys components. The S-mode payload allocates a
512-word page, rejects exhaustion, installs its word index in a checked table,
passes the token through a two-slot FIFO, skips a blocked task and selects a
consumer based on the queue count. The consumer writes the page, exercises
wraparound and empty receive, clears the mapping and checks the all-blocked
path. The gate requires the literal UART transcript `AMPSCI` as well as
agreement with the interpreter and calibrated retirement count. Failed checks
print `!`. The x86-64 boot gate separately runs the allocator only, using byte
units and a small assembly monitor.

First baseline: nonblank, noncomment lines under the inventory in
`scripts/formrace/score.py`, excluding shared compiler, startup and harness.

| Contract | Runtime generator | Spec, proof and support | Acceptance |
|---|---:|---:|---|
| Bump carve | 14 | 70 | exact fit, zero, unchanged on failure, preserve neighbors |
| Ready selection | 17 | 187 | first ready after current, bounded idle miss |
| Word IPC | 33 | 175 | FIFO, wrap, no mutation on full/empty |
| Table update | 11 | 104 | bounds, ownership interval, frame and local invalidation |

The script measures warm rechecking including process startup, not authoring
time. For a head-to-head, give both teams the same fresh change and failure
cases before starting. Record start and first passing commit, agent minutes
including failed attempts, proof assumptions, test-only claims and trusted glue.
Compare runtime only on the same ISA, workload and emulator. Leave the Rust
column unscored until a matched run.

This is a serialized supervisor workload, not a general-purpose OS. Component
proofs concern Sys/ISA execution. QEMU checks the composition by observation.
The table is not the monitor's hardware Sv39 root and selecting a task is not
switching CPU contexts. Next parity gate: two independently resumable tasks,
real trap entry/return and blocking IPC wakeup. Then run the same workload on
x86-64 before comparing instruction counts.
