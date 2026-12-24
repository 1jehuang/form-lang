# Tenant streams

`bash scripts/kernel/tenant/build.sh OUTPUT_DIRECTORY` uses the pinned native
Form compiler. `python3 -IBS scripts/kernel/tenant/test_monitor.py -v` rebuilds
in a private directory and tests backpressure, EOF, faults, a disabled slot,
rejected mutations and preservation of the last output on a failed build.

`form-tenant` is a Linux stream monitor, **not** an execution sandbox. Launch
without arguments for A, or with the single argument `2` for A and B. Before
exec, authenticate the parties, provide exclusive nonblocking, unidirectional
descriptors, close unrelated descriptors and ignore SIGPIPE. The paired ABI is:

| Direction | Source fd | Destination fd | Private page |
|---|---:|---:|---:|
| A request | 0 | 4 | 0x404000 |
| A response | 3 | 1 | 0x405000 |
| B request | 5 | 8 | 0x406000 |
| B response | 7 | 6 | 0x407000 |

EOF or an unrecoverable error retires just that direction. The exit mask is
for the trusted parent only (A failure bit 0, B bit 1, usage error 64). Neither
payloads nor a peer can supply a route or a buffer address. Do not interpret
an interrupted session as permission to replay a command.

`TenantProfile.form` requires v2 effects and exact CPS flow correspondence.
`TenantTransferLaw` restricts effects including the range of each write,
`TenantRunLaw` fixes the endpoint/page schedule and reinstallation of cursors,
and `TenantIsolation` and `TenantTrace` prove a two-run result under local
primitive effects. Removing finitely many peer steps preserves the selected
view and the next coupled observation. The hypotheses require independent
endpoint behavior, not just different fd numbers. They exclude shared buffers
or shared worker state. This is not a timing or availability guarantee.

The publisher checks the generated rows on the linked ELF, not just the source
plans. It also quotes the raw entry/syscall bytes and data addresses into
independently specified Form witnesses and pins the complete image. The
assembler, linker, quotation, ABI, underlying OS, setup of the endpoints and
isolation of the programs behind them are not proved by this stream theorem.
