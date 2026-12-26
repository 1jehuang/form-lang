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
| `BankNeutral` | After any two successful resets, from different earlier states, the seed prefix, the whole supervisor stack, the saved user stack pointer, and the general and FPU register images are byte-for-byte equal. `KVM_SREGS` bytes the reset does not patch keep the values staged before it. This theorem does not say which owner staged them |
| `BankLive` | Over every finite run of successful turns, a retired bank is never selected again and the owner, closed and failure words stay consistent |
| `BankLiveQuantum` | A rotation can be deferred at most once. The second call is indexed at the owner and masks the first call leaves |
| `BankConfined` | The finite-run result again, with the exchange and reset rules derived from their own plans instead of assumed. All three use the same state, owner, masks and mapping predicates |
| `BankPlaced` | The same runs, with the memory layout taken from the mount plan. If that plan can return 1, each later insertion has a certificate for its exact slot: every byte lands in the selected bank's range, and none aliases the other bank's private memory, the shared image or the fixed low code |
| `BankServiceRotate` | Two runs that agree on the closed mask, port status, finish result and scheduler credit rotate to the same bank, through the actual next, retire, rotate and quantum plans |
| `BankServiceDrain` | Two runs of the actual final drain return one nonzero report, for any two finite unrollings of its poll loop |
| `BankServiceSwitch` | Two runs of the actual exchange and reset plans report alike, and success means every guarded stage passed. `bankTurnSwitched` puts both and the drain into the turn |
| `BankServiceTurned`, `BankServiceJoin` | The actual turn meets `BTTurn`, and any rotation meeting `BTTurn` supplies the rotation input of the actual burst. They are two theorems over one shared definition, because the checker refuses one import closure holding both, though it accepts each alone |
| `BankService*` | Commands and mailbox data are attributed to the installed owner, including the two-run projection |

These theorems have premises that the build does not discharge:

* KVM performs each successful ioctl as documented. In particular, completing a
  pending `OUT` with `immediate_exit` set returns `-EINTR` without running
  another guest instruction, and `KVM_GET_SREGS` reports the current registers.
* `BankCold` assumes that A's initial image holds the public bytes, that B's
  unallocated heap starts zeroed, that the copied regions are disjoint, mapped
  and do not wrap, and that `rep movsb` copies exactly the requested range.
* `BankNeutral` covers a reset that returned success on a stopped vCPU, with the
  same public seed and untouched zero buffers in both runs. It does not cover
  vCPU or device state outside the three tracked KVM images, the host's own copy
  of the departing registers, or what success or failure itself reveals.
* `BankConfined` still assumes how each single read, write, copy and ioctl
  behaves, how the four reset helpers behave, and what the installed-mapping
  predicates mean. It also assumes that the machine's word comparison agrees
  with equality of words. Form encodes words as functions, so that last fact
  cannot be proved by cases inside Form. The theorem is about which owner is
  installed and resumed. It is not a two-run secrecy theorem for the launcher.
* `BankPlaced` replaces the free choice of layout with the mounted one. It adds
  the unsigned arithmetic laws for machine words and that the state words read
  back at a switch are the ones the mount stored. What an installed slot lets
  the guest reach is still KVM's documented behaviour. Command attribution in
  `BankService` is a separate theorem and is not yet joined to these runs.
* `BankServiceRotate` proves, for pairs of runs, the rotation rule that
  `BankService` assumes. `BankServiceDrain` proves the final drain's
  result, not that its polls finish. `BankServiceSwitch` proves the exchange
  and the reset from their stages. `bankTurnSwitched` still assumes paired
  rules for each state read and store, the port calls, the poll, and each
  single stop, map, segment, point, rebuild, scalar and control call.
* The guest supervisor, host kernel, CPU, assembler and linker are trusted.

The theorems cover finite executions and safety only. They do not claim timing,
fairness against a stopped host, availability or absence of side channels.
Memory is volatile: replacing a worker process was tested, but losing the VM
loses both workspaces. Nothing here is a durable-storage guarantee.
