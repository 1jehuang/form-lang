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

### Approval and staging

The monitor and launcher have separate approvals. `build.sh` pins
`TenantProfile.form` and its contract for `TenantEntry.form`. `launcher.sh`
takes the `BanksProfile.form` digest from the authenticated manifest and
pins its own contract for `RunHost.form`. Each runs a fresh `--assembly-set`
on staged sources with `--architecture "2:PROFILE:CONTRACT MODULES..."`.
The module list must match profile order exactly, including unused peers.
Every module needs a named law. Neither a standalone proof check nor an
unverified build qualifies for publication.

`PROFILE` hashes the whole file, including source closure hashes and the final
`contract KEY` line. `CONTRACT` must match that key and Form's recomputation
over the profile before the footer, with mathematical job digests in place
of closure hashes. This commits to requirements, checked declarations and
static data, not semantic equivalence. A comment may require new source and
profile pins only. Review changes to the mathematical job independently
before updating the external key, footer and then profile pin. Do not derive
approval from the candidate footer. Both stages check proof receipts and
linked products and recheck inputs before handing off output.

## Paired launcher

`form-kernel` runs A and B as two banks of one VM and one vCPU. It is a separate
program from `form-tenant`. `launcher.sh` is an internal stage of
`scripts/kernel/build.sh`. It refuses to publish unless each root below passes
the pinned `form --check` and the listed theorems are reported as checked by term.

For each profiled procedure the launcher also requires `ArchProc_` and
`ArchLocal_` receipts for transitive and direct effects respectively,
`ArchFlow_` for the entry and each cut, and `ArchLaw_` for each named law.
Repeated requirements consume separate receipts. The `LaunchCheck*` laws
add local behavior to flow correspondence. For example, `ArchFlow_bindRegular`
ties the implementation to `lpBind` with `bindInfo`. `lpvBind : LpvBind`
proves that plan preserves a supplied predicate given branch rules and
handlers for arbitrary call and read results. The mode read requires stat
success, the size read also requires regular-file mode, and returning the
size requires that it not exceed 1 GiB. Other branches return zero. This
does not establish the syscall semantics or isolation of the whole launcher.

The launcher compares nine saved links in the stopped guest's kernel stack at
each handoff. `biLinks` derives them from the linked guest's symbols, call sites
and frame sizes and proves that `bankSkeleton`, the plan those checks and the
stack rebuild follow, uses exactly these values. A guest relocation that leaves
one behind fails the build.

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
* `bankTurnState` runs the actual release plans, `Plan_bankVolumeClose` over
  `Plan_volClose`. `bankReleasePair` proves that they return the same way in
  both runs and keep the owner, closed and failure words. It assumes that both
  runs hold the same directory number in the released record, that the
  record's two stored words are not the owner or armed word, that `own`
  survives those stores, and that the close call itself keeps the relation.
  Linux dropping the lock is also an assumption.
* `bankTurnState` also runs the actual status plans, `Plan_portStatus` over
  `Plan_portInfo`. `bankStatusPair` proves that both runs read the same status
  if they agree on each account's phase and fault words and on its two queue
  lengths. The pump proof below already assumes that agreement, so
  `bankTurnState` states it once for each account.
* `bankEndPair` proves that the actual finish plans, `Plan_portEnd` over
  `Plan_portClose`, return the same way in both runs and keep the relation. It
  assumes that both runs agree on the input handle's phase and on the host's
  close result, that the relation survives the handle and fault stores, and
  that the pump keeps it.
* `bankPumpPair` proves the pump premise for the actual plans: `Plan_portPump`
  over `Plan_portCycle`, `Plan_portFlush`, `Plan_portFinish` and
  `Plan_portClose`. `bankEndPumpPair` uses it, so the finish step no longer
  assumes anything about the pump. Both assume that the runs agree on each
  account's phase and fault words, on each output queue's phase, start and
  length, and on the host's result for every write and close, and that the
  relation survives the queue and account stores. The host's write result is
  an assumption about the outside world: a reader that stalls in only one run
  breaks it.
* `bankTurnState` runs these finish and pump plans too, so it no longer takes
  the finish step, either pump or the status words as separate premises. It
  assumes the facts listed for `bankPumpPair` about both accounts instead.
  `bankTurnFits` still takes the release, status, finish and pump steps as
  premises.
* `bankBurstRuns` joins `bankTurnState` to the burst. Command handling then
  runs the actual turn and the same pump, so the turn is no longer a premise.
  Seeding, both side pumps and both data requests still are.
* `bankSeedPair` proves the seeding premise for the actual `Plan_bankSeed`:
  both runs return the same way, and a result of one leaves both armed with
  the same owner. It assumes that both runs hold the same mapping addresses
  and template bounds, that the template header reads agree, that the stop
  call and each of the four copies keep the relation, and that the arming
  store does not disturb `own`. Stop and copy are single calls here.
* `bankTurnService` joins the service to that turn. Its result is the
  `bankService` certificate for the real drive loop, with exits running the
  actual `bzTurn` and `bzPump`. It takes the burst premises at every reachable
  armed word and owner. The KVM run, the exit fields, the clock and debug
  requests are still assumed.
  The full proofs exceed the parser's budget in one root, so this theorem takes
  `BankServiceSpec`, `BankBurstSpec`, `BankSideSpec`, `BankDataPortSpec` and
  `BankSeedSpec` as hypotheses. The roots `bankService`, `bankBurstWorld`,
  `bankSidePort`, `bankRequestPort` and `bankSeedPair` prove those statements, read from the same pinned files.
  `bankRequestPort` in turn takes `BankMailSpec`, which the root `bankMail`
  proves. The last step, applying one to the other, is made by the gate
  requiring every root, not by a single checked term.
* `bankSidePort` proves the side-pump premise for the actual `bzPump`. It
  assumes facts about the selected account: its queue words agree in its own
  view, its stores keep that view, do not show in the peer view, and miss the
  supervisor words. Each host write and close is still assumed to stay inside
  that account and to leave the supervisor words alone, but only while the
  queue or input it belongs to is open. A close is one step: the store that
  marks the descriptor closed, then the call. `BankStep` proves this for the
  actual port plans, which test for it before every call. Nothing is assumed
  about a closed descriptor, whose number the host may reuse.
* `bankRequestPort` proves the port premise of both data requests, for the
  actual `bankRequest` plan running the actual mailbox and its copy loop. It
  assumes, for the selected account: each read of the request record and of
  the payload agrees in both runs and stays private, each reply and ring store
  and each host read, poll and size query stays inside the account, and none
  of them moves the supervisor words. The read, poll and size query are
  assumed private only while the input is open.
* The scheduler reads the queue words of both accounts, so the turn proofs need
  two runs that agree on them. The watched relation `own` cannot give that: a
  private step of the other account keeps `own` whatever it stores there. An
  earlier version assumed both, which made every value equal and the theorem
  empty at a turn owned by the account that is not watched. `BankSeen` now
  states the agreement of a second relation, `seen`, that moves only when both
  runs take the same step. The turn and seeding premises use both relations.
  Each side pump and data request must also keep `seen` when both runs perform
  it. So the theorem compares only runs in which the other account's queue
  lengths, phases and fault words agree. Whether that account's output has
  drained is visible to its peer through scheduling.
* The store premises cover the state offsets 0x0 and 0x50, the failed word at
  0x58 for mask values only, and the released record's offsets 0x0 and 0x8.
  An earlier version let any value be stored in the failed word. That could
  not hold together with its other premises where addition wraps, as it does on
  the real machine, so the earlier `bankBurstRuns` and `bankTurnService` said
  nothing there. `ModelFailedMask` checks that the corrected failed-word
  premises hold together in a small model whose addition does wrap.
* The bank switch loads five state words, at 0x10, 0x18, 0x20, 0x28 and 0x30,
  and its read premise covers only those. An earlier version assumed that a
  stopped pair reads alike at every state offset. `BankWordsAll` proves that
  where addition wraps, as on the real machine, this makes all memory alike,
  so that version could not cover two runs with different hidden words across
  a switch. The reset premises now name the first account's base instead of
  any address.
* The `Model*` modules
  build one concrete world that meets every premise of `bankTurnService` at
  once, for an accepted mapping and every phase and owner it reaches, starting
  from two states that differ in a word of the second account. `mdApply`
  applies the theorem's own statement to it. So the premises do not contradict
  each other in that model, whose addition never wraps. No model with wrapping
  addition yet meets all of them at once. This says nothing about Linux or KVM: the model's host calls
  answer a fixed value and change nothing, and only the first account is
  watched. The model uses the axiom `Quot.sound`. No launcher theorem does.
* `bankTurnService` no longer assumes that loading a mailbox base returns that
  base. It assumes that any two states related by `seen` hold it (`BABase`),
  and `baKnown` proves the load. `own` cannot carry this fact: the side pumps
  need `own` to relate every state to itself, so a fixed word would be fixed in
  every state, even after a store changes it.
* `bankMountHeld` runs the actual mount plan over memory. If it ends, it has
  refused or both bases are in their state words, whatever its mapping,
  separation and install calls answer. It assumes that the later stores do
  not land on the second base's word (`BMApart`). `BankBaseHold` then proves
  that every later store to the state record keeps both words, which gives
  `BABase` for a `seen` that includes them. It assumes that each host call,
  side pump and data request leaves the two words alone.
* `bankAnswerRoot` proves that the actual `bankRequest` plan, with the actual
  mailbox, copy loop and volume command, answers only 0 (resume) or 0x101
  (refuse), whatever its host calls, reads and disk engine return.
  `bankPeerRoot` then narrows what `bankTurnService` assumes about a request
  of the other bank. It no longer assumes equal outcomes, only that both runs
  refuse the request or neither does. Whether that holds still depends on the
  peer's own state and host replies, so it remains a premise.
* `bankVolumePrivate` proves the volume command private for the actual
  `Plan_bankVolume`: only the record of the selected account reaches the disk
  engine, after the length and operation checks, and only the reply word is
  stored. `bankRequestPort` uses it directly. It assumes that the five header
  reads and the reply store are private, and that the disk engine is one
  private call.
* `bankDiskVolume` proves that disk-engine premise for the actual
  `Plan_volIOAt`. Each descriptor comes from the record of the selected
  account, so each host call is assumed private only together with the load of
  the descriptor it uses, and only where the record is open, holds a new
  image, or has a published image past the place read. Nothing is assumed
  about the descriptor numbers left in a failed record. It also assumes that
  both runs agree on the record words, and that the record stores and the
  checksum are private. Starting and publishing an image are single calls
  here.
* `bankEngineVolume` replaces those single calls with the actual
  `Plan_volBegin`, `Plan_volPublish` and `Plan_volSum`, the last for any
  finite number of loop steps. The two runs may get different descriptor
  numbers. Its premises follow what an account owns between two host calls:
  its directory, then a new file, then the published image. Each call is
  assumed to keep the relation only in the phase that owns its descriptor. It
  assumes that both runs get equal results from each call except the open,
  where either both or neither gets a file. It also assumes that each payload
  byte read is private and that no host call moves the supervisor words. It
  takes `BankStartSpec`, `BankPublishSpec` and `BankDiskSpec` as hypotheses,
  proved by the roots `bankStartRoot`, `bankPublishRoot` and `bankDiskRoot`.
  `bankTurnService` holds for any disk engine, and no single checked term
  applies it to this one. Power loss is not covered.
* `mdkVolume` meets the host, load and store premises of `bankEngineVolume`
  (`BKEVolume`) in one concrete world, for the first account's record.
  `mdkFacts` gives two related states there with an open record, a new and a
  published image, different descriptor numbers and different words of the
  second account. Its host calls also answer a fixed value and change nothing.
* The guest supervisor, host kernel, CPU, assembler and linker are trusted.

### Serving state of the pair

The `BankAccept*` roots follow one state through the launcher and the service.
`APServe` says that each account either has its queues open or is stopped with
its bit set in the closed word, and that an owner of 0 or 1 is not stopped. It
does not say that the owner word is 0 or 1.

* `apLauncherWithMet` takes the launcher plans from a clear start, through setup
  and the service loop, to an exit status. It holds for any set of facts about
  the loop's host calls that implies the loop's premises. `apServeFacts` and
  `apServeKept` state such facts, and `apServedPlain` derives the premises.
  Putting the plain facts into the launcher theorem exceeds the checker's
  budget, so no single term does it.
* The turn in these theorems includes `Plan_bankQuantum`. It checks port status,
  may spend or reset the time-slice word, and only then rotates. `apTurnFacts`
  adds one fact for this: the slice word is not one of the watched words.
* The request step includes the disk command as well as the mailbox. `apDiskReal`
  proves that the actual volume command keeps the serving state. It assumes that
  the record, header and reply words are not watched, that disk reads land only
  in the running account's buffer, and that file calls leave watched words alone.
* `apHandlerLasts` proves that the exit handler keeps the serving state after
  every pass, in both runs. It assumes that each step the handler calls keeps
  it, and that `KVM_RUN` has one outcome and leaves the state alone.
  `apHandlerOnce` and the `BankOnce*` roots show one outcome per run for the
  handler and its steps, if each host call and primitive has one outcome.
* `apIntoPump` proves that the pump in `bankTurnService` gives only results of
  the pump used here. The request, turn, seeding, clock and debug steps are not
  yet linked in this way.
* `apCalmService` removes the premise that both runs agree on refusing a peer
  request. They agree if both hold the serving state and both mailboxes meet
  `APMail` for the command the guest issued. Those two facts are premises.
  `bmServe` and the later `bm*` roots replace `APMail` with a weaker condition.

Read these limits with the theorems:

* The roots meet through named premises. A required root proves each premise
  whose type is a named `Spec` or `Goal`. A premise written out in full is
  matched by a script outside this build, not by the gate or by one checked term.
* `bankTurnService` now also assumes that loads leave the state alone and that
  the serving fact holds after each pass (`BSLasts`). Its request premises
  apply only to the command in a completed `KVM_RUN`'s exit record. The
  earlier version applied them to every possible command, which a new mailbox
  with a zero tag cannot meet.
* The memory law (`BLBack`) says that a load returns the word just stored at the
  same address. What a store leaves alone is a separate premise, `BLApart`, for
  two words that do not touch. Overlapping words are neither the same nor apart,
  so nothing is claimed about them. An earlier version assumed that a store
  changes only the word at that exact address, which is false on byte memory.
  `blbApart` derives `BLApart` for byte memory, and `lpBytesOld` shows that the
  earlier law fails there. The layout premises still have to hold of the linked
  addresses.
* `portCopy` stores whole words at any ring offset. `BankStorage` checks at the
  linked addresses that such a store ends before the next symbol, for each of
  the four output rings (`ringHeld1` to `ringHeld4`).
  `ModelLapFalse` and `ModelLapPast` disprove four altered statements about
  where a ring store lands: a base one byte later (`mzBase`), an unmasked index
  (`mzWide`), a header eight bytes longer (`mzHead`) and an index allowed past
  the mask (`myFalse`). The checker ran out of budget on the altered proofs,
  which alone would not show that the statements are false.
  `ModelLapAbove` adds that a ring placed at one base never satisfies the
  placement statement for a higher base (`kyAbove`).
* `ModelCalmApart` gives small worlds in which six altered premises of
  `apCalmService` hold and the original does not: both states equal, no serving
  facts, the wrong account base, the closed word and owner exchanged, the
  accounts' outputs exchanged, and a later poll window. So each altered service
  theorem would claim something different. This does not show that those
  theorems are false.
* `bmPrim`, `bmPoint` and `bmWhole` drop the premise that each guest request is
  well formed. If the two runs make different malformed requests, both are
  refused in the same way. They still assume that a live account's two runs ask
  for the same kind of command (`kindsL`, `kindsR`). `mbShape` shows a malformed
  request that meets the new condition and fails the old one. No model in
  this tree meets every premise of `bmPrim` at once with such a request.
* Each account can still observe its peer's output drain state and the delay of
  its peer's `fsync`, because one supervisor thread serves both.
* This is not a two-run secrecy theorem for the launcher. Real host calls,
  separate addresses for the stored words and the guest mailbox facts are
  assumptions.

### Hostile guest programs

[test_bank_hostile.py](test_bank_hostile.py) runs a guest program that writes to
the command, debug and exit ports or stores to the mailbox, including after it
asks for port access or forges its flags through `sigreturn`. Each attempt must
end only its own account while the peer keeps working. This is a test, not a
proof. An unexpected exit that does reach the supervisor still ends both.

### Host syscall filter

Once setup is done, [hostDrive](HostFilter.form) sets `no_new_privs`, installs
a seccomp filter and only then enters the run loop. If either call fails the
launch is refused. The filter allows the twelve syscalls the running pair
uses, eight ioctl requests, and `openat` only with the flags that create a new
volume file. Any other call kills the process, both banks stop and the launch
reports 126.

`HostDriveChecked` proves the exact filter words stored and that the run loop
is reached only after both calls return zero. What Linux does with those words
is an assumption, tested by [test_bank_filter.py](test_bank_filter.py), which
rewrites calls in a live supervisor.

* The filter covers the paired launcher only. A single launch has none.
* It starts after setup, so opening files, volumes and KVM is not covered.
* It sees numbers, not memory. It cannot tell one open descriptor or path from
  another, so it does not separate the two banks' own files.
* Linux exempts `uprobe` and `uretprobe` from every filter.

The theorems cover finite executions and safety only. They do not claim timing,
fairness against a stopped host, availability or absence of side channels.
Memory is volatile: replacing a worker process was tested, but losing the VM
loses both workspaces. Nothing here is a durable-storage guarantee.
