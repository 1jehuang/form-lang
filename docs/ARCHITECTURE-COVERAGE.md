# M5.1: Architecture-to-binary coverage

**All nine generated procedure symbols in the paired SERVICE image now have
`Architecture.Certified` bindings.** At inventory `873996e` only the dispatcher
was registered. `583d9eb` added the other eight and made the registry the source
of generated entries for `PairedImage.accept`. `_start` is a tenth global text
symbol written in assembly. These counts concern `scripts/serverless.sh`, not
the allocator fixture, every Sys definition or a release approval.

## Native SERVICE lifecycle

`ServiceKernel.certified` is a single `Architecture.Certified` family over
`Action n`, with `n ≤ 65536` from `KAdmission.Tenant`. `ServiceLane.index`
embeds zero-based lanes in disjoint seven-word rows. Public SERVICE owners
are numbered from one. The paired specialization uses the existing generators,
not reimplementations. `paired_source` and `covered` check both directions of
the role binding. `linked` ties each paired action to its emitted image slice.

* `ServiceKernel.history` covers arbitrary finite sequences of compiled calls
  sharing memory, with ABI registers supplied at each boundary. Enabled calls
  preserve quota validity and the rows of all non-targeted tenants. Dispatcher
  writes and scrub ranges must be separate from the protected rows. The
  dispatcher still selects between two supplied slots, not an N-way scheduler.
* `ServiceKernel.lifecycle` specifies an already staged job. `total` and
  `retire` cover reservation, accounting dispatch, guest, reset and finish in
  that order. All five use one memory. The result matches the interpreter,
  all 256 arena words are cleared, the reservation is released and the epoch
  advances. `no_replay` rejects the old epoch without changing memory.
  `staged` constructs a fresh logical state per lane, not a shared physical
  boot. The one-unit example reservation is not a measure of runtime.
* `metered` bounds each accounting call, including rejection, at 54 Form ISA
  instructions by checking a longest path through the emitted statement.
  For length L, the five bodies cost at most `3*54 + (19*L + 12) + 1285`
  instructions. This excludes staging, register setup, interrupts, the
  separate scheduling dispatcher and I/O. It is not a hardware cycle bound.
* `ServiceKernel.admitted` supplies both lane witnesses from a checked image.
  `boot_schedule` refines supplied interrupt histories to the `scheduling`
  spec under the capstone's fuel, tick and yield premises. `reporting` covers
  finite frame lists. `observed` relates A's computed response to the paired
  release given completed console rows, exit bytes and UART readiness.
* For the fixed paired template, [ServicePlatformOnline.execute](../FormLang/Architecture/ServicePlatformOnline.lean)
  connects the original bytes, two request writes, loaded mode entry, startup,
  four user returns, both software yields and both paid exits to debug OUT.
  It derives both UART rows and DONE on one status stream, without supplying
  a frame, intermediate state, reply or poll plan. The first matching OUT costs
  exactly 28,529 plus three instructions per UART poll in this projection.
  The [terminal observer](SERVICE-OBSERVERS.md#what-the-paired-terminal-log-reveals)
  also identifies exactly which readiness bits the order of reads and writes
  reveals. See the [platform contract](SERVICE-PLATFORM.md) for entry conditions,
  permitted DMA, charge and projection boundaries.

The generic five-call contract does not construct an asynchronous IRQ history.
The concrete paired execution uses synchronous software interrupts and does
not turn the paired ELF into an arbitrary-tenant executable. The mailbox pilot is
not admitted by these proofs. The production hardware gate remains closed.

## What counts as registered

`FormLang/Architecture.lean` packages a particular `program : A → Sys Unit`
with `checked : Implements D view program`. In `Architecture/Core.lean`,
`Implements.total` gives a completed Form ISA run for each safe, enabled
input. `refines` covers any such completed run and `trace` composes enabled
calls from initialization. `Synthesis.Family.build` also returns a `Certified`
program. `PairedProcedures.certified` binds each named role to its own generator and
contract. `complete` and `unique` prove exhaustive roles and distinct offsets.
`PairedImage.registered` proves successful admission means every role has the
actual ABI-lowered bytes in the image, an enabled terminating Form ISA run,
and a postcondition for every completed Form ISA run. The implementation
requires separated dispatcher slots, a byte input for invoke and valid accounts
for lifecycle calls. The reset contract specifies its exact write footprint
and cost. Invocation includes output semantics, memory equality and resource
bounds. Accounting includes success/rejection, the exact memory transition,
quota validity and the other-row frame property. It does not claim an exact
cost for those transitions.

`scripts/kpages/inventory.py` compares global and weak symbols, RX mappings,
file offsets and sizes with the emitted registry and a fixed assembly/data
allowlist. It rejects a removed, renamed or extra function. This build check
uses `readelf`; it is not an in-kernel reachability analysis. The source/bytes
contract does not imply execution under every machine state, discharge ABI
preconditions, or prove that deployed control flow reaches only registered code.

| Binding in `FormLang/Architecture*` | Scope and endpoint |
| --- | --- |
| `Example.implementation`, `Snapshot.implementation` | Counter and reserved-word snapshot examples. The snapshot root must differ from the reserved word. Neither selects a SERVICE symbol. |
| `Synthesis.Lookup.build`, `Synthesis.Scheduler.build`, `Synthesis.Dispatch.certified` | Table scaling, two-tenant ring step, and tick/peek controller under their readiness invariants. The latter is **not** the boot dispatcher. |
| `BootDispatch.family`, `BootPair.system`, `BootPair.linked` | `unique` selects `.forward` over `.reload` for both peer cases. `dispatch_exact` and `dispatch_isa` require distinct current and peer slots. `BootPair.compatible`, `decision` and `no_resurrection` concern the two-slot protocol. |
| `BootCarve.family` | `unique` selects `.guarded` over `.eager` across fit/miss cases. `allocator_exact` requires `Separate`. `Sys/KCarveX64.lean` ties `carveCode` to this generator and proves `selected_code`, `encoded`, `decoded` and `exactObject`. `scripts/formrace/emit.lean` exports `form_carve` for `scripts/form-boot-x64.sh`, **not** SERVICE. `Backend/X64CarveLow.lean` checks `execute_contract` for its staged fixture. |

A different certificate, `KernelCompiler.Handler`, checks the translating
`kcall2` handler on the immutable Form word machine. `sameBytes` checks
alignment and exact decoded words. `source_to_isolation` depends on a valid
compiler image, parsed source and layout premises. `scripts/check-kernel-compiler.sh`
exercises this path, not the paired ELF loader.

## Paired binary inventory

`scripts/serverless.sh` assembles `scripts/formboot/boot.S` with `SERVICE=1`,
links via `kernel.ld`, then converts the kernel to `paired.elf`. The host
`form.so` contains only the invoke/reset pair. The table uses **file offsets**
from `FormLang/Architecture/PairedImage.lean`, not runtime addresses.
`PairedImage.accept` requires `KBootPages.accept`, `BootPair.check` and all
23 `blocks` matches. `linked` gives byte equality for a listed block, not a
proof that the CPU reaches it. `initialization` and `confinement` concern the
checked initial layout.

| Generated entry, emitter under `scripts/` | File offset | Evidence and boundary |
| --- | --- | --- |
| `form_dispatch`, `formboot/Dispatch.lean` | `0x1640` | Registered. `BootCallSite.linked` decodes the call site at `0x1310` targeting VA `0x100640`. `execute` requires `Ready`. `BootNativeExecution.call_agrees` identifies output memory under low-address entry assumptions. `BootWrapped.Calls.refines` includes save/restore through the RET boundary. |
| `form_invoke`, `serverless/emit.lean` | `0x19050` | Registered. This is `KGuest.guest` with a custom two-register result tail, not a direct export of `KInvoke`. `guest_isa` requires byte input. `Backend/X64GuestWrapperLow.lean` proves `every_return` under `Input` and `Entry`, not arbitrary guest resumption. |
| `form_reset`, `serverless/emit.lean` | `0x1cb0` | Registered. `KScrub.scrub_isa`, `full_clear` and `Backend/X64ResetLow.lean` (`Scrub.Low.wrapped`) cover the scrub and the supported native call. `BootRestore.reset_retains` preserves suspended frames for that call. This does not establish all caller arguments or order. |
| `kadmission_{0,1}_0_dispatch`, `kadmission/emit.lean` | `0x1690`, `0x19a0` | Registered. `KAdmission.transition_spec`, `machine_safe` and `reject` concern `transition`. `KAdmissionX64.lean` checks `arena_bounds` and `transition_homed`. |
| `kadmission_{0,1}_0_finish`, same emitter | `0x18000`, `0x18620` | Registered. Same transition family, with finish semantics. A checked routine alone does not establish the retiring job's ownership. |
| `kadmission_{0,1}_0_reserve`, same emitter | `0x18310`, `0x18930` | Registered. Same family, also used for stale-epoch replay. The emitter produces both slot bits, but only `kadmission_*_0_*.o` is linked. |

### Assembly roots and outstanding assumptions

These labels are not Sys registrations. Inspect local symbols too: `hex`,
`putc`, `done`, `failed` and `finish` from `console.inc` appear as **data**
symbols in this layout despite being control-flow targets.

* **Boot and traps:** `_start`, `long_mode`, `gate`, `trap0` through
  `trap31`, `timer_gate`, `yield_gate`, `exit_gate`, `interrupt`, `resume`.
  `PairedImage.idt_sites`, `task_sites`, `interrupt_site` and `restore_site`
  check selected slices. `BootInterrupt.save_correct`, `dispatch` and
  `BootRestore.timer_return` use modeled entry states. Derive these states
  from actual loading, permissions, trap delivery and instruction fetch,
  including faults, before treating the slices as a continuous execution.
* **Lifecycle:** `serverless/lifecycle.inc` calls reset on 14 account words
  in `start_service`, then reserves and dispatches both lanes. `end_service`
  resets and scans 1024 words before finish and replay rejection. These are
  executed in order in the paired projection. Both paid handlers check the
  scan and run finish and stale reserve on the actual ledger. Failure exits
  across arbitrary interruptions are not covered. `BootInterrupt.Hook` assumes
  preservation of RSP, RBX, DF, translation context, slots, peer and selected
  frame fields. This older hook is not an execution proof of `trace` or
  `end_service` and is not used in place of the paid handlers.
* **Guest and output:** `serverless/payload.inc` supplies `user_entry`,
  `bad_input` and `trace`. `BootFaultPolicy.checked_run` checks a projection
  on supplied frames. It does not generate the complete frame history or
  prove UART readiness, delivery or eventual exit through `finish`.
  `BootPauseChain.Chain.timer` uses a resumed hit and preserved payload for
  tenant A. `BootResumeMemory.round_spec` derives both facts for either
  tenant in the checked explicit switch/refill policy. Connecting the policy
  to the complete interrupt path and hardware timing remains open.
* **Composition and progress:** `BootRestore.Interval.retained` covers the
  finite interference constructors in `BootInterference.lean`, not arbitrary
  shared writes. `BootNativeStop.lean` drives finite histories from live
  slots, initial translation, fuel and external keep choices. Neither proves
  hardware fairness or bounded service time. `Concurrent.Observer.progress`
  needs local progress and recurring visibility. `Interleave.serialize` needs
  movers under SC. `Counterexample.shortest` is relative to the supplied
  transition system, not a deployed TSO replay. Instruction counts are not
  cycle guarantees.

## Recheck and extend

```sh
# Source bindings and generators, including indirect family construction
rg -n 'Certified|Family Plan|impl :=|def linked' FormLang/Architecture{.lean,/}
rg -n 'object |elfObj |admissionObject' scripts/{formboot,formrace,serverless,kadmission}/*.lean
# Fresh paired development checks, then inspect global and local entries
scripts/check-boot-refinement.sh
scripts/check-service-proofs.sh .lake/serverless/paired.elf
nm -g --defined-only .lake/serverless/{paired.elf,form.so}
nm -n .lake/serverless/paired.elf
```

Keep separate harness exports out of the paired count. For example,
`scripts/kowned/Emit.lean` emits `issueN`/`revokeN`, `scripts/kproc/Emit.lean`
emits `kp_{stage,finish,leave,reap,ready}N` for N = 0..3 plus two broken
controls, and `scripts/kscrub/emit.lean` emits `form_scrub`. None is a
registered paired entry. Symbol inspection can miss stripped, indirect and
inlined paths. Release still needs a fail-closed check mapping every reachable
entry, edge and external assumption to the exact final artifact and audited
proof roots. See [M5 acceptance](M5-ACCEPTANCE.md), [native execution](M5-NATIVE-EXECUTION.md)
and [release requirements](RUNTIME-RELEASE.md).
