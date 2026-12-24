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

## Paired launcher

`form-kernel` runs A and B as two banks of one VM and one vCPU. It is a separate
program from `form-tenant`. `launcher.sh` is an internal stage of
`scripts/kernel/build.sh`. It refuses to publish unless each root below passes
the pinned `form --check` and the listed theorems are reported as checked by term.

| Root | What is proved about the actual plans |
|---|---|
| `BankCold` | Seeding returns 1 only after a completed stop with the exact CS and CR4, a bounded and aligned frontier, and matching ceiling and pairing words. At that point B's globals and used heap equal the public bytes, B's remaining heap is zero, and A and every other byte in the flat map are unchanged |
| `BankSwap`, `BankSwapTrace` | The order and guards of an exchange, including every refusal prefix |
| `BankLiveSwap`, `BankLiveReset` | A successful exchange lands on the selected owner, and a reset is required before resuming |
| `BankLive` | Over every finite run of successful turns, a retired bank is never selected again and the owner, closed and failure words stay consistent |
| `BankLiveQuantum` | A rotation can be deferred at most once. The second call is indexed at the owner and masks the first call leaves |
| `BankService*` | Commands and mailbox data are attributed to the installed owner, including the two-run projection |

These theorems have premises that the build does not discharge:

* KVM performs each successful ioctl as documented. In particular, completing a
  pending `OUT` with `immediate_exit` set returns `-EINTR` without running
  another guest instruction, and `KVM_GET_SREGS` reports the current registers.
* `BankCold` assumes that A's initial image holds the public bytes, that B's
  unallocated heap starts zeroed, that the copied regions are disjoint, mapped
  and do not wrap, and that `rep movsb` copies exactly the requested range.
* The guest supervisor, host kernel, CPU, assembler and linker are trusted.

The theorems cover finite executions and safety only. They do not claim timing,
fairness against a stopped host, availability or absence of side channels.
Memory is volatile: replacing a worker process was tested, but losing the VM
loses both workspaces. Nothing here is a durable-storage guarantee.
