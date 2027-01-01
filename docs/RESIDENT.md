# Form Kernel

> Use the native Form build and checker. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

## Linux applications

Form Kernel boots an x86-64 supervisor written in Form and runs a Linux
ELF at user privilege in a fresh VM (one vCPU by default). **Development use with
trusted programs and public inputs only.** It implements a subset of the
Linux ABI. It is not a Linux distribution, a hardened sandbox or the
[Form proof checker](FORM-KERNEL.md). The [fixed resident service](#fixed-resident-service)
later on this page has a different image and evidence.

To run several programs together, [boot an application image](#boot-a-linux-userspace-image).
The [nested Jstack example](#run-the-nested-jstack-desktop) runs a complete
terminal job and compares a screenshot with Linux. See the [ABI limits](LINUX-SYSCALLS.md)
for what is and isn't supported.

From a trusted Linux x86-64 checkout, use Bash, GNU binutils, coreutils
and awk. You need procfs, pidfds, an executable workspace and either
`/dev/kvm` or `/usr/bin/qemu-system-x86_64` with TCG. The application
build and launcher need **neither Lean nor Python**:

```sh
scripts/kernel/build.sh form-kernel
k=.lake/serverless/form-kernel
"$k" -- /usr/bin/echo 'Hello from Form Kernel'
printf 'input\n' | "$k" --stdin -- /usr/bin/cat
"$k" --tcg --file /form ./form --tree /examples "$PWD/examples" -- /form --check --kind rows /examples/image.form
```

The last command checks all four declarations in `image.form` inside the
VM. Omit `--tcg` to use direct KVM when available. Explicit `--kvm` requires
KVM; a failed job is not retried on a different backend. Keep the launcher
and its sibling `form-kernel.elf` together. The [build](../scripts/kernel/build.sh)
runs the [Form builder](../scripts/kernel/Build.form), checks the Multiboot
entry, bounds and load permissions, and checks Form proofs for the linked
bytes **before** installing one supervisor for both backends.

### Native applications in Form OS

The same build publishes `form-os`. It boots an admitted Form userspace
ELF as `/init` by default. Up to eight [Form-isolated processes
(FIP)](../scripts/kernel/fip/README.md) share one guest address space.
A successful send transfers ownership of a buffer, **not** access to a
peer's private memory. The trusted `form-os` adapter snapshots and checks
these nine siblings against its embedded digest before launch:

| 0.7 image | Work report | Linked map |
| --- | --- | --- |
| `form-kernel` (protected host) | `form-kernel.host.work` | `form-kernel.host.model` |
| `form-kernel.elf` (guest) | `form-kernel.work` | `form-kernel.model` |
| `form-fip` (guest userspace) | `form-fip.work` | `form-fip.model` |

The publisher takes a source inventory before the build and checks it again
before installing the adapter last. Under `.lake/serverless`, `form-os` also
compares the current checkout to that inventory on `check` and launch. It covers
the bootstrap, host, model index and imports, guest and builder, machine proofs,
access proofs, launcher, FIP and print inputs. A stale checkout requires a
rebuild. An exported copy checks the same nine artifacts but reports `portable artifact; no checkout
checked`. This is a pairing and freshness check, not a replay of the proofs or
authentication of the adapter itself. `form-tenant`, `form-tenant.work` and `form-tenant.model`
are published separately from this seal. Trust the installed adapter.
This check does not verify arbitrary downloaded binaries.

```sh
os=.lake/serverless/form-os
"$os" check
"$os" list
printf 'hello 42\n' | "$os" 2:upper mask             # HELLO ##
printf '++?-\n' | "$os" call counter                 # 1221
printf 'abc42\n' | "$os" linux --elf /usr/bin/cat /usr/bin/cat -- \
  /bin/sh -ec 'cat | /bin/fip upper mask | cat'      # ABC##
```

In the last command, ordinary Linux processes surround the group. Their
ELFs never become native actors. The original low-level `form-kernel`
interface is unchanged. See the [native guide](../scripts/kernel/fip/README.md)
for program installation, scheduler weights, the virtual keyboard example,
proof limitations and deliberately dishonest service tests.

### Tenant streams

For trusted internal Jcode jobs use the [dedicated worker](../scripts/kernel/tenant/WORKER.md).
`form-os worker JCODE VOLUME` launches a separate KVM VM for each account.
The paired scheduler below is not the worker isolation boundary.

**Ordinary mode** runs one job. The image, task, CPU and device options
below extend that job, not the paired interface. **`form-kernel --pair`**
selects direct KVM with one vCPU and two banks for the same public job.
It is not two independent VMs. Supply one command and public bindings.
[Run](../scripts/kernel/Run.form) rejects another backend selector (even
`--kvm` or a repeated `--pair`), `--stdin`, `--input-bytes`, `--report`,
`--trace`, `--root`, `--initramfs`, `--tasks`, `--cpus`, `--scratch` and
`--allow-tcp` in either
order, even for `--tasks 64` or `--cpus 1`. Paired memory is limited to
128–3072 MiB. There is no TCG fallback.

**Paired volumes.** Supply `--volume` exactly twice: the first directory
belongs to A and the second to B. Supplying one, three, the same directory
twice, a directory that is missing or not private, or one already locked
stops both banks before boot. The host picks the record from the running
bank, never from a guest field. A bank may only open, read, stage, append
and commit its own snapshot, at most 16,384 bytes at a time. It gets no
network operation. An invalid snapshot retires only its owner. Killing the
launcher releases its locks a little later, so a replacement must wait or
retry. Both banks share one supervisor thread, so one bank’s `fsync` delays
the other: this is a timing channel. Both records also share one 24-byte
staging header. [VaultScratch](../scripts/kernel/VaultScratch.form) proves
that serving a request never reads it, and sends it to the host only after
rewriting every byte from that request and record.
[VaultOpening](../scripts/kernel/VaultOpening.form) proves that opening a
volume reads the shared `stat`, header and block buffers only after that same
open refilled them. Both assume the host’s replies belong to the file it was
asked about, that a successful `stat` fills each field read, and that a
full-length read fills every byte. Host `openat2`, locking, rename and
`fsync` behavior are assumed. Power loss has not been tested.

The snapshot format is the same as for a single job, so a volume can move
between the two modes. A replacement after a kill holds what was synced or
committed, not every completed write: a plain shell redirect is lost until
its file is synced or its bank exits with status zero. One bank’s failed or
skipped exit commit leaves the other’s intact.

A bank that ends gives up its own volume while its peer keeps running. The
supervisor first marks the bank closed, then makes its record refuse every
request, then closes that directory, which drops the lock. The peer’s volume
stays locked. A **new** launch can then open the released directory, with a
retry until the lock is free. The old launch never restarts a retired bank,
and its status still reports that bank’s failure. The retired bank’s old image
and staging files stay open, unreachable, until the old launch exits.
[VaultClose](../scripts/kernel/VaultClose.form) proves the order and
[BankVolumeLaw](../scripts/kernel/tenant/BankVolumeLaw.form) that only the
retiring owner’s record is touched.
[BankReleaseState](../scripts/kernel/tenant/BankReleaseState.form) proves that
the scheduler’s state survives the release, given that the volume records do
not overlap that state and that the host’s close call leaves it alone. See
[test_bank_reopen.py](../scripts/kernel/tenant/test_bank_reopen.py),
[test_bank_volume.py](../scripts/kernel/tenant/test_bank_volume.py) and, with
real Jcode workers, [test_bank_home.py](../scripts/kernel/tenant/test_bank_home.py).
[test_bank_renew.py](../scripts/kernel/tenant/test_bank_renew.py) kills one worker
after a synced append and opens its files again in a second launcher while the
peer’s first worker continues. It covers neither the SSH broker nor renewal of
one account inside a running launcher.

[test_bank_ssh.py](../scripts/kernel/tenant/test_bank_ssh.py) repeats the renewal
through OpenSSH. Each account has one key, and
[relay.py](../scripts/kernel/tenant/relay.py) ties that key to one endpoint with
one live connection. The test runs `sshd` on a private pipe with synthetic data.
It does not cover the production broker’s grants, timed leases or cloud tasks,
and the renewed account runs in a second launcher.

A refused request stops both accounts, so a well-formed one must not be refused.
[BankAcceptRoot](../scripts/kernel/tenant/BankAcceptRoot.form) proves this for a
started, unfaulted account with open queues, and
[BankAcceptPeer](../scripts/kernel/tenant/BankAcceptPeer.form) that two such runs
agree. [BankAcceptBoth](../scripts/kernel/tenant/BankAcceptBoth.form) proves that
a pump turn for either account leaves a running account with open queues or stops
it. These theorems assume the host calls, distinct state words and that both
runs hold a well-formed request. For the pump,
[BankAcceptMemoryA](../scripts/kernel/tenant/BankAcceptMemoryA.form) and
[BankAcceptMemoryB](../scripts/kernel/tenant/BankAcceptMemoryB.form) replace the
assumed effect of each store with memory at distinct addresses. They are not yet premises discharged in
`bankTurnService`. The guest laws, such as
[GuestVolumeLaw](../scripts/kernel/tenant/GuestVolumeLaw.form), bound the size
and operation of the requests that the guest’s own plans send, and
[GuestRecordLaw](../scripts/kernel/tenant/GuestRecordLaw.form) proves that a
volume record within those bounds, with a nonzero operation, is one the host
accepts. [GuestOpLaw](../scripts/kernel/tenant/GuestOpLaw.form) shows that the
mount, sync and finish plans use only operations 1, 3 and 5.
[GuestRouteRecord](../scripts/kernel/tenant/GuestRouteRecord.form) and
[GuestBytesRecord](../scripts/kernel/tenant/GuestBytesRecord.form) follow both
routes to the host, so there the nonzero operation is proved, not assumed.
[ModelVolumeRoute](../scripts/kernel/tenant/ModelVolumeRoute.form) shows that the
premises of the first can hold together. The data route has no such model. [GuestMessageLaw](../scripts/kernel/tenant/GuestMessageLaw.form) proves
the same for terminal output, given the behavior of byte and halfword stores
and a tag of 1 or 2. [GuestTagLaw](../scripts/kernel/tenant/GuestTagLaw.form)
derives that tag from the guest’s own channel check, given what testing
one bit of the word 6 means, and [GuestSendLaw](../scripts/kernel/tenant/GuestSendLaw.form)
applies it to both terminal writers. [ModelTag](../scripts/kernel/tenant/ModelTag.form)
and [ModelSend](../scripts/kernel/tenant/ModelSend.form) show that the premises
of the tag and message theorems can hold together, not that the machine meets them.

The paired header fixes the task limit at 64 and the CPU count at one.
The [guest entry guards](../scripts/kernel/DeviceLaw.form) disable the
network and second-CPU portals for a banked job, and admit volume requests
only after the host has opened both directories. They do **not** disable its
standard streams. The [mailbox address](../scripts/kernel/tenant/BankMailbox.form)
in the checked host transfer plan must match the guest ELF’s `burstRecord`
symbol. A valid proof for another kernel layout cannot supply that address.

Before exec, a trusted parent must authenticate both parties and supply
six distinct ordinary Linux anonymous pipes. In **stdin, stdout, stderr**
order use host fds **0, 1, 5** for A and **3, 4, 6** for B. Reserve fd 2
for separate trusted diagnostics. Use exactly nonblocking read ends for
input and nonblocking write ends for output. Keep both ends in byte mode,
not packet or notification mode. The paired child ignores SIGPIPE.
[Port](../scripts/kernel/tenant/Port.form)
validates before arming either account. Each gets its own `--output-bytes`
credit shared by its two output streams. Keep endpoints exclusive and
stable, with independent consumers, producers and buffers. Pipe identity
checks cannot establish those conditions. The [mailbox trace](../scripts/kernel/tenant/BankDataTrace.form)
assumes local primitive effects, not isolation of arbitrary guest steps,
KVM, timing or the shared watchdog. The launcher also requires Form
checks for mailbox service and pump traces, quantum accounting, live
reset and exchange, and cold-start accounting. These are separate from
the launcher profile's law count.

**Standalone `form-tenant`** uses a different ABI. The [Linux stream monitor](../scripts/kernel/tenant/README.md)
relays streams without booting a guest. No argument selects A (requests
0 to 4, responses 3 to 1). Argument `2` adds B (5 to 8 and 7 to 6).
Supply exclusive nonblocking one-way descriptors, close unrelated fds
and ignore SIGPIPE before exec.
The trusted parent authenticates peers and supplies independent endpoints.
Under local primitive effects, deleting finitely many peer steps preserves
one tenant's view and next coupled observation. Distinct descriptor numbers
alone are insufficient. This does not isolate workers or guarantee timing
or availability.

### Compile in the Linux guest

To compile, link and run [a Form program](../scripts/kernel/Probe.form)
entirely in the guest, give it the compiler, source and both tools:

```sh
"$k" --file /form ./form --file /Probe.form scripts/kernel/Probe.form \
  --elf /usr/bin/as /usr/bin/as --elf /usr/bin/ld /usr/bin/ld \
  -- /bin/sh -ec '
    /form --assembly /Probe.form demo.s --unverified
    as -o demo.o demo.s
    ld -z noexecstack -o demo demo.o
    ./demo'
```

The probe is an unlinked test program, so only this invocation opts out.
The supervisor build below does not. The last line should be `FORM PROBE PASS`.
The shell is the main program,
so the launcher includes it automatically. The assembler, linker and their
libraries are guest inputs. The generated files disappear on exit.

### What the builder requires

The [builder](../scripts/kernel/Build.form) and the independent
[Binder](../scripts/kernel/machine/BindLower.form) both require the
[guest profile](../scripts/kernel/Architecture.form) with **two** commitments:
`2:PROFILE:CONTRACT` followed by the exact module order. `PROFILE` authenticates
the file, including source hashes. `CONTRACT` independently fixes the checked
mathematical declarations, top-level data and profile requirements. Refreshing
source hashes alone cannot authorize a different plan or a weaker theorem.
Every module must carry a named law. The compiler checks the whole set in one
`--assembly-set` invocation rooted at `Entry.form`, including unused peers.
The guest profile names **128 modules and 1,048 law requirements**. The [launcher stage](../scripts/kernel/tenant/launcher.sh)
uses a separate `--assembly-set` rooted at `RunHost.form` with the v2
[BanksProfile](../scripts/kernel/tenant/BanksProfile.form) inventory of
**48 modules and 137 law requirements**. These are counts of `module` and
`law` rows, not counts of all proofs or of raw interfaces.
Even a re-pinned v1 profile fails. [Entry](../scripts/kernel/Entry.form)
declares `system implements Architecture`, while
[RunHost](../scripts/kernel/RunHost.form) declares `system implements BanksProfile`.
Dropping either declaration, changing an imported file or editing the
profile without updating its pin stops the build. No previous proof frame can substitute for a fresh check.

`--check`, `--proof-frame`, `--cost`, `--model`, `--assembly` and `--assembly-set`
all enforce the architecture declaration. `--unverified` cannot accompany a
strict v2 pin or a profile with a contract footer.

The same two commitments are required separately for the
[Binder](../scripts/kernel/machine/LinkProfile.form), launcher,
[tenant](../scripts/kernel/tenant/TenantProfile.form), stock
[FIP](../scripts/kernel/fip/FipProfile.form) and the
[firmware entry](../scripts/kernel/EfiProfile.form). They do not turn a
per-module safety law into a complete specification of all service behavior.
For example, the EFI test changes the directory limit from 12 to 13 in the
procedure, plan and proof together. The new local rule checks. The original
approval still rejects it, before it can overwrite the assembly output.

The builder is itself a checked system. The publisher admits
[BuildHost and Build](../scripts/kernel/BuilderProfile.form) under a separate
dual pin, then checks `Build.work` and `Build.model` against the linked `Build`.
Its five ordinary procedures have plans, eight loop cuts and eleven required
laws across the two modules. These include bounds on path assembly, compiler
and child selection, and the nonzero assembly failure path. The
[entry proof](../scripts/kernel/BuildEncoding.form) checks the actual startup
and syscall stub bytes and the call target. These claims require the stated
RAM, syscall and continuation contracts. They do not verify GNU `as`, `ld` or
the host filesystem. The Binder and the final link checks independently test
their outputs.

The supervisor and launcher each use a closed, statically linked module set.
This restriction does not apply to Linux programs loaded inside the guest.
Form checks arities and the exact direct callee sets.
Matching those sets alone says nothing about call order,
frequency or arguments. The strict v2 profile also requires:

* For each regular procedure, one bound for its direct effects
  and one including callees’ bounds. [Authority](../FormLang/Authority.form)
  proves preservation over finite traces **if** each allowed step preserves
  the invariant. This is not memory safety. For example, permission to load
  says nothing about whether a particular address is valid.
* Whole-behavior models for individual segments: entry plans for handwritten and generated procedures, plus a plan for
  each control-flow cut. Each reflected segment must match
  its plan up to return or the next cut, including call arguments and result
  continuations, for arbitrary handlers. For example, the
  [loop plan](../scripts/kernel/AdapterFlow.form) for `kPuts` at `again`
  passes a nonzero byte to `putByte` and resumes at `p + 1`, not `p + 2`.
  This checks one step, not handler behavior, pointer safety or termination.
* Named laws with required types. These include the exact syscall
  catalog and compatibility subset. Laws about branches in the actual
  procedure plans cover syscall lookup and refusal, ELF loader recursion,
  page-table descent, write denial, nested event probes, the scheduler
  sweep, timer expiry, shared mapping references, descriptor and syscall
  permissions, and preemption of restartable sequences.
  They quantify over handlers satisfying explicit branch, read or effect
  contracts. These local laws do not imply a global recursion bound,
  fairness or process isolation. An unrelated true theorem does not suffice.
* Ten universal result equations comparing the actual reflected `word`
  functions with [independent specifications](../scripts/kernel/LeafResults.form).
  For example, `ArchResult_pgPublish` checks every input, not just the
  masked addresses used by the page safety laws. The compiler generates
  [packed word equality](FORM-LANGUAGE.md#checking-a-system-against-an-architecture)
  independently of the project's `WSame` and `wPack`. Pure `word` calls apply
  the reflected function to the actual arguments. The equation checks the
  result, not a particular call sequence or arguments irrelevant to it.
* [Scoped resources](FORM-LANGUAGE.md#scoped-resources) for `platformUname`,
  `fxTime` and `fxCheck`, and [initialization and preservation](FORM-LANGUAGE.md#architecture-invariants)
  for all four operations of `PairLoan` and its `localShutdown` boundary.
  The stock gate requires these rows and the corresponding checked terms
  as well as the approved architecture.
* On the same emitted supervisor, [loaded text and fetch history](MACHINE-PROOFS.md#from-modeled-boot-to-every-machine-prefix)
  at every modeled prefix under the stated memory and external-effect
  contracts, and the [two-ring loan lifetime](MACHINE-PROOFS.md#socket-loan-lifetime)
  including the linked clear/count windows. These do not follow merely
  from counting architecture obligations.

The guest profile requires **5,470 direct witnesses**: 2,428 effect bounds
for 1,214 procedures, 1,204 entry plans, 771 cut plans, 1,048 laws, ten
result equations, three resource checks, one initial-state proof and five
preservation proofs. This counts obligations from rows, not generated
packing definitions, the five intermediate combinations or the derived
`ArchInvariant_Loans`.
To count profile records with these weights, run this from the repository
root. This does not check proofs. Form must still check each linked module.

```sh
awk '$1 == "proc" {n += 2} $1 ~ /^(flow|cut|law|result|resource|invariant|step|resume|external)$/ {n++} END {print n}' scripts/kernel/Architecture.form
```

The regular machine test suite
includes the host-side architecture tests. After building, run them alone
without KVM or QEMU:

```sh
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_machine.FormArchitecture)
```

The tests change private source copies, then refresh the test hashes while
keeping the builder's v2 requirement, approved contract and module order.
In `test_architecture_contract_drift` the implementation, flow and law all
change the page-table alignment from 4 KiB to 8 KiB. The new proof checks
against the new policy, but Form rejects the changed contract and preserves
the old proof frame. For comparison, changing
the thread ID load from offset 8 to 16 must fail `ArchFlow_taskTid`. A wrong
page publication specification with a reflexive proof about the implementation
must fail `ArchResult_pgPublish` without replacing good assembly or proof bytes.

[Entry](../scripts/kernel/Entry.form) contains all 25 raw interfaces and
no regular procedures. The two keyboard services read the fixed status
port (`0x64`) and data port (`0x60`). Neither accepts a caller-supplied
port number. The emulated controller and its replies remain external to
the proofs. Architecture layout laws alone do not verify raw code. Raw calls carry all five effects. Some transitive bounds allow
all five, but direct bounds still apply.

Both builds run the [native machine gate](../scripts/kernel/machine/check.sh).
For the supervisor a [Form binder](../scripts/kernel/machine/BindMain.form)
reads the original sources, repeats the pinned lowering, compares every
assembler input and reads the actual linked ELF. The publisher requires
[one loaded execution](MACHINE-PROOFS.md#from-checked-declarations-to-one-loaded-execution)
using the same statements, byte ranges, prices, entry point and service
table. Form checks each typed proof input and their application, including
the [boot budget, console and instruction history](../scripts/kernel/machine/LiveProof.form).
The [proof-frame check](MACHINE-PROOFS.md#how-the-separately-checked-proofs-fit-together)
links the actual declarations across checker invocations. A provider with
the right name but a different definition of its claim is insufficient.
For every binder proof job, including review of its own required laws,
the binder reconstructs the declarations from source and checks their
types independently. [The Form proof](MACHINE-PROOFS.md#from-a-frame-to-typed-source-declarations)
relates those declarations to typing derivations under explicit execution,
file and memory assumptions. It does not verify the entire host compiler.
The gate checks the generated regions of Linux tools separately.
It also builds and checks the four [scalar resident
objects](MACHINE-PROOFS.md#native-scalar-sysv-objects) and the matching
[scalar RV64 images](MACHINE-PROOFS.md#native-scalar-rv64). A separate
[mixed RV64 lowering](MACHINE-PROOFS.md#native-mixed-rv64-payloads) is checked
against the compiler's two native quotations, without publishing a vector ELF.
None forms part of the supervisor text. For scalar RV64, Form handles the 60 reset words
through MRET and guarded payload execution from the resulting zeroed bank.
For a guarded exit it continues through ECALL to [the monitor status
store](MACHINE-PROOFS.md#from-ecall-to-the-monitor-status-store), including
the UART bytes. This is conditional on the machine and device laws.
For each resident object, Form checks
the original virtual registers through register allocation, entry pushes,
spills and the return to the caller under the documented ABI, memory and
source-path conditions.

[The Form boot theorem](../scripts/kernel/machine/KernelRun.form) joins
raw and generated supervisor code from the loaded entry under explicit
fetch, ABI, memory and hardware conditions. [Startup](MACHINE-PROOFS.md#from-multiboot-to-the-first-generated-instruction)
constructs a run through the three initialization loops to the linked
`kernelStart` without assuming a boot trace. Form then [follows the banner
loop](MACHINE-PROOFS.md#from-kernelstart-through-the-first-boot-test)
through the first boot-pointer test, including the error line and exit-port
write for a zero pointer. Given local event selection and
decidable permissions, Form then [constructs a prefix](MACHINE-PROOFS.md#reaching-a-visit-limit-or-the-first-refusal)
to any finite visit budget or the first unavailable or denied step, without
assuming a successful path. [Generated dispatch](MACHINE-PROOFS.md#finding-the-next-generated-statement)
uses the current PC and live registers to find a compatible checked row or
prove there is none in the table. For [native services](MACHINE-PROOFS.md#native-services-during-execution),
the installed table identifies candidates, but the platform still has to
grant each operation. The [loaded-ELF proof](MACHINE-PROOFS.md#from-checked-declarations-to-one-loaded-execution)
uses one image and table for the paid start and the running kernel.
[Granted continuations](MACHINE-PROOFS.md#from-guarded-visits-to-instruction-histories-and-back)
extend the same instruction history from the reached machine state.
[Protected execution](MACHINE-PROOFS.md#protected-execution-from-the-loaded-entry)
derives live code preservation from per-visit write permissions and the
primitive hardware laws. It does not prove those conditions hold
for every device, request or reachable state.

For the [supervisor scheduler](MACHINE-PROOFS.md#one-supervisor-scheduling-pass),
Form checks the actual entry and scan, the task-map helpers and their
linked direct transfers. On a stable unpaired table a continuously runnable
slot with a fixed leader and no veto is restored within 256 slot checks
across completed passes. The next cursor is derived from the restart
argument or from the saved task and re-entry calculation. This requires
nonwrapping pointers, serialized access and the stated memory and callback
conditions. It does not guarantee another activation or a turn for a bank.

The host refuses changed or incomplete evidence before installing outputs.
It rechecks both the proof library and the actual inputs used by the kernel
binder. The source pin does not certify a candidate ELF. Neither the
standalone guest builder nor a manual linker invocation runs this gate.
The bootstrap host, execution environment and platform laws remain
[trusted](MACHINE-PROOFS.md#trust-boundary-and-regression-checks). This
is not verification of arbitrary handwritten Linux code, all system call
semantics, general scheduling, isolation or physical hardware.

[Supervisor](../scripts/kernel/Supervisor.form) implements three former raw
entries as ordinary checked procedures. `kZero` fills the specified byte span
with zero, `kVacant` bypasses the scan for an empty range and otherwise requires
a full zero prefix, and `kFlush` reloads the current root. Their direct masks
are empty. The plans constrain calls and arguments, not the semantics of
`kFill`, `kPrefix`, `kRoot` or `kSwitch`. The extra procedure frames and calls
have a runtime cost. As before, use serialized entry, valid spans and stack,
DF clear and PCID disabled.

The no-argument build also requests a frozen legacy cross-check of the modules
in `form-kernel.elf` with [MachineCode](../scripts/MachineCode.lean) in
`kernel` mode. `build.sh form-kernel` skips that reference check. The
[resident gate](../scripts/check-resident.sh) uses the full build and runs
fault and execution tests. The exact witness for `resident.elf` belongs to
the separate [fixed resident service](#fixed-resident-service).

In that legacy model, given [admission](../FormLang/Machine/Admission.lean),
[Running.execution](../FormLang/Machine/Running.lean) proves refinement of
an open execution in the machine model, assuming depth limits and address
separation at every source step. [PagedUser.execution](../FormLang/Machine/PagedUser.lean)
derives separation from kernel and user premises for 4 KiB page walks.
[Platform.execution](../FormLang/Machine/Platform.lean) instead accepts virtual
user writes and uses local caller values and write ranges in the supervisor.
Trap events remain external. Neither theorem establishes scheduler correctness,
process isolation or raw hardware behavior. See [machine proofs](MACHINE-PROOFS.md).

### Inspect kernel work

The normal host build uses the checked-in `./form` for assembly, work
analysis **and** proof checking. It verifies `bootstrap/form.sha256`
before and after the build. Under `.lake/serverless/`, the publisher extracts
`form-kernel.work` from the guest assembly-set log and `form-kernel.host.work`
from the launcher log. It checks the guest ELF and ledger with the
[model gate](../scripts/kernel/check-model.sh) to produce `form-kernel.model`.
The [Linux event gate](../scripts/kernel/check-linux-events.sh) produces
`form-kernel.host.model` for the launcher. `form-fip.work` and `form-fip.model`
cover the FIP application. `form-tenant.work` and
`form-tenant.model` belong to the standalone relay. The publisher rechecks
product digests before installation. To compare an independent guest cost
report and regenerate the guest model without booting a VM:

```sh
d=$(mktemp -d "$PWD/.lake/serverless/review.XXXXXXXX")
profile=$(awk -F'"' '/^string modules / {print $2}' scripts/kernel/Build.form)
./form --cost --architecture "$profile" scripts/kernel/Entry.form > "$d/kernel.work"
cmp "$d/kernel.work" .lake/serverless/form-kernel.work
TMPDIR="$d" bash scripts/kernel/check-model.sh .lake/serverless/form-kernel.elf "$d/kernel.work" "$d/replay.model"
cmp "$d/replay.model" .lake/serverless/form-kernel.model
grep '^work nsLen ' "$d/kernel.work"
```

The `nsLen` summary is `22+12*k` instructions and 48 bytes peak stack,
where `k` counts selections of row 4's `next` edge. `statLen` is `20+16*k`
with its **own** count. For `vmZero` add 14 instructions to the call to
`pgBytes`, whose control flow needs more than one count. `symbolic` is not
a zero cost. See [how to read rows](FORM-HOST.md#system-work).

The publisher takes the work report from the actual assembly run. The
commands above regenerate it independently. `check-model.sh ELF WORK`
still checks the image without saving a map. An optional new map path
must share the temporary filesystem. Add a fourth, nonexistent directory
path to retain generated proof sources, the page list and the ordered
check list (`units`). To replay the latter, run `./form --check DIR/FILE` for
each listed file. `check-work.sh ELF WORK` alone
checks ordinary rows and summaries, not raw tapes or the linked model.

[Linked work evidence](MACHINE-PROOFS.md#linked-work-evidence) includes raw
sites and ordered effects even where no numeric returning summary exists.
For each page, `imMatch` checks the source operation sequence and `imBytes`
checks the bytes. `imProduce` builds the page from the operations and
operand fields computed from the linked plan, with opaque bytes only for
raw sites. `imDirect` interprets that sequence rather than fetching
operations from the encoded image. `imPort` adds the measured site and
byte counts for each group of pages. `imWhole0` composes the groups in
order, using one parameter per group on large images. Settlement of a
dependency bill requires no unresolved cuts. Replay trusts the byte and
layout adapters. It does not replace source admission, establish raw
hardware semantics or bound VM exits, I/O latency or cycles. Ordinary summaries do not bound user programs,
asynchronous entries or raw interfaces.

The same build also [checks user-buffer access](MACHINE-PROOFS.md#supervisor-user-buffer-access)
against the actual supervisor model. It checks the page walk and byte-level
refill, whole-span grants for `userText` and `platformUname`, and the text
bound for the ordered linked program. The machine result is for accesses
mediated by this policy, with explicit raw and interrupt premises. It is
not a proof of physical page-table isolation or of all syscall callers.

The [scheduler pass check](MACHINE-PROOFS.md#one-supervisor-scheduling-pass)
uses the guest's five scheduling continuations. A pass visits between 1 and
256 distinct slots; it may idle only after visiting every slot. Form also
checks the incoming trap call and the scheduler's direct transfer sites
against the linked model. A persistently runnable slot with both vetoes
clear is served in any series covering 256 probes if the incoming cursor
continues from the last probe. Bank changes can break that continuity.
This is not an unconditional fairness or latency bound.

### Verify the linked supervisor

The host [build](../scripts/kernel/build.sh) runs [Seal](../scripts/kernel/Seal.form)
then [checks a pinned digest](../scripts/kernel/check-link.sh) before publishing.
It covers the exact architecture (including the source closure hashes), the
RX segment, the named read-only data including terminators, the
initial writable segment and zero-fill length, with their load addresses.
It does not bind optional trailing GNU property information, ELF section
names or the symbol table. It applies to the normal host build, not to a
standalone invocation of Build in a guest or an image swapped after the build.

The SHA gate compares a reviewed commitment. It neither runs `linked.py`
nor proves execution semantics. The independent translation check below
is a review tool. The native machine and model gates check separate Form
claims under their stated premises, not a theorem about every byte covered
by the digest or every possible guest execution.

The [installed supervisor gate](OS-PROOF.md) additionally checks byte
reconstruction, modeled startup and the exact first refusal of a permission
test on the unguarded machine. It does not assume that every real syscall
passes that test, or prove that none can fail it.

Before publication the [print gate](../scripts/kprint/check.sh) checks the
**actual linked bytes** with the pinned Form host. A fresh directory contains
only the reviewed imports, proof templates, origin list and byte adapter.
`od` and [the adapter](../scripts/kprint/quote.awk) are trusted to quote octets
and offsets for the two callees, four callers and literal range.
[Form](../FormLang/KPrintWindow.form) reconstructs the lookup tables and
proves their size and agreement with the file for **every** filling of the gaps.
The [resident root](../scripts/kprint/Resident.form) checks the four state
tables, coverage and all origins together, derives `k_check` for each such
file, and proves the [file-backed trace](../FormLang/KPrintTrace.form) for
every listed row, including failure when the NUL is unavailable. The gate
requires complete axiom-free receipts, re-quotes the bytes and rechecks the
input digests. This complements the full link pin.

From the repository root, after building, run:

```sh
python3 -B scripts/kernel/linked.py
python3 -B scripts/kernel/test_linked.py -v
./form --check FormLang/KPrintFrameUse.form
python3 -B -Werror scripts/kprint/test_print.py .lake/serverless/form-kernel.elf
```

The independent checker reads the pinned `.form` files, not generated assembly.
See the [inventory test](../scripts/kernel/test_linked.py) for the checked-out image.
The inventory has 1,239 procedure starts (25 raw and 1,214 regular),
4,157 calls and 520,154 text bytes. The checker accounts for the entire
generated body after the **1,743-byte trusted
Entry** (including boot code and header), all regular procedures, every call
including the two boot/trap callbacks, and every local branch target. It checks
stack slots, arguments, widths and immediates, reconstructs the policy, word
and dispatch expansions and resolves addresses from source object layout.
The raw part is exact-byte pinned with an explicit trusted address inventory.
The checker accepts both short and near branches only to the required labels.
This is translation validation for this image, **not** a general compiler
proof, an x86 semantics proof or hardware attestation.

The [stack price regression](../scripts/kernel/test_linked.py) uses the
reconstructed frames and call graph to estimate the two root prices before
publication. It measures 178 words for `kernelStart` and 224 for `kernelTrap`
against the unchanged 225-word limit. This is not an observed stack depth
or a proof. The [Binder](../scripts/kernel/machine/BindLedger.form) still
checks its own stack price inequalities on the actual image.

For each of six calls to `kPuts`, a backwards walk through every predecessor
requires an immutable string definition. It checks the linked terminators and
the loop shape. Across those calls the largest input including NUL is 43 bytes.
The checker emits **all ten** reaching definitions with `--print-sites`,
including five feeding one shared error call. The controls compare that report
with the [reviewed inventory](../scripts/kprint/sites.txt). For each, the Form
[site checker](../FormLang/KPrintSites.form) reads the
RIP-relative LEA, stack store and argument reload, checks the same frame
slot and signed CALL target, then compares the payload and NUL with the
read-only file image. `kp_checked` obtains the input precondition and
43-read bound from these checks under the named data mapping. The regression
rejects 468 one-byte mutations across the ten rows (some offsets recur).
The source walk proposes rows. The following independent Form check derives
their coverage and the value passed in RDI from the intervening caller bytes.

* [Caller](../FormLang/KPrintCaller.form) decodes `kExit`,
  `kernelStart`, `kCheckBudget`, `trapTrace` and `kernelTrap` at fixed RX
  offsets. It checks five prologues, the bounds and alignment of frame slots,
  all branch targets and both directions of the inventory of 66 direct CALL
  sites and their 37 targets.
* [Flow](../FormLang/KPrintFlow.form) tracks RAX, RDI and
  initially uninitialized locals. Either conditional successor is possible.
  A returning call preserves the private frame, RSP and RBP but can replace
  both volatile registers. An indirect store not shown clear of the locals
  can overwrite **every** initialized local with an arbitrary value.
* [Reach](../FormLang/KPrintReach.form) checks the entry,
  successor closure and definite initialization of every local read separately
  from the bounded search. `kr_every_call` covers any finite prefix reaching
  `kPuts`: RDI is the row's pointer and the same path contains the LEA,
  save and matching reload, in order. Conversely `kr_every_row` supplies a
  path for each row, not just some row with equal bytes. These are paths
  in the effect model, not proofs that particular branches occur at boot.

[Coverage](../FormLang/KPrintCoverage.form) checks all 709 decoded PCs in
1,239 tagged states, including 24 states at the six print sites. The
[controls](../scripts/kprint/test_print.py) prove that the executable
`krCheckN` refuses 15 isolated byte changes that still pass the snippet
checks, each of ten omitted definitions and a banner overwritten before
the shared call. A timeout is not a refusal proof. Changing an irrelevant
immediate passes this check. Keep the full link pin and independent
translation check.

[KernelPrint](../FormLang/KPrintCore.form) models the 78 bytes of
`kPuts` and 17 bytes of `putByte`. Form compares both ranges in this
ELF and rejects a low-bit flip at each of the 95 offsets. For any accepted
image, [`kp_fetch_at`](../FormLang/KPrintFile.form) establishes the exact file
slice for each dynamic fetch.
Given a stable readable NUL-terminated input of length *n* excluding NUL,
[`kp_linked`](../FormLang/KPrintLinked.form) proves return with
RAX zero and restored frame after 23*n* + 14 modeled instructions. It reads
exactly *n* + 1 input bytes, stays in bounds at every prefix and writes
`[3, 1, 0, b]` to port 0xe9 per payload byte. Assumptions include the stated
long-mode instruction meanings, fixed mappings, a private five-word stack
window with a valid return, no interference or faults and successful OUT.
It does not prove device delivery or infer safety for arbitrary pointers.

[`km_installed_safe`](../FormLang/KPrintMemoryUse.form) checks
[`kmValid`](../FormLang/KPrintMemory.form) for **every attempted RAM operation**
in those two bodies, including stack reads and writes from PUSH, CALL, LEAVE
and both returns. An attempt is selected before the step succeeds.
[`km_first_probe`](../FormLang/KPrintMemoryProbe.form)
exhibits a first-byte attempt even on missing input, and `km_invalid_first`
rules out a stale token, dead region or uninitialized first byte. The caller
must supply live nonoverlapping storage, correct tokens, permissions, a
readable initialized string span and an aligned 40-byte private stack window.
Only the caller return is initially present on that stack. A concrete model
grant is possible for every accepted row, not proof of the machine's mappings.

[Caller frame](../FormLang/KPrintFrame.form) requires a live
private stack with an incoming return word, room for the saved BP and local
frame, and 40 bytes below the post-prologue SP. `kfr_header_write` and
`kfr_every_stack_attempt` cover the prologue push, local reads and writes,
every direct call's return-address write and the LEAVE/RET reads. Given
one stable mapping and grant for the named read-only data,
[`kfr_installed_safe`](../FormLang/KPrintFrameUse.form)
restricts the stack grant to the five words below SP and supplies the
**reached** RDI, BP and decoded continuation to the nested print proof.
`kfr_resume` returns to a checked caller boundary with restored frame registers,
RAX zero and the observed print results. `kfr_row_safe` supplies a model witness
for each row with a common data and stack grant. The private-frame ABI,
fixed mappings and projection of instruction effects remain assumptions.
This does **not** validate unrelated pointer accesses, prove the bodies of
opaque callees or cover every CPU effect of the four callers.

`km_safe_replacement` supplies the same safe implementation across inputs.
Its **input-byte count** is minimal on each input for any reader correct
on every terminated string at the given address whose output depends only
on bytes it probes. The proof changes an unseen byte to shorten or extend
the string. Only the extension argument needs another representable address
past the NUL, not a readable extra byte. This is not a minimum for programs
specialized to six callers, for readers with a length hint, or for cycles,
instructions or total memory traffic. It grants no release approval.

To review a change, run `./form --check scripts/kernel/Pages.form` (or the
affected root). Inspect the code, dependency changes and required laws
before accepting a new closure digest. Update the reviewed
[profile](FORM-LANGUAGE.md#checking-a-system-against-an-architecture) for
each affected root, then recheck. Treat a different `contract` key as a change
to the approved specification: review the changed laws, static data, definitions
and interfaces separately. Do not copy the diagnostic digest into a build.
Record the approved profile digest, key and ordered names in both `Build.form`
and `machine/BindLower.form`. Review the resulting changes to `BuilderProfile`
and `machine/LinkProfile` and their callers before rebuilding. The builder embeds
the guest request as data, so changing that request also affects the builder key.
Never derive a replacement pin during publication. To test drift controls use
`python3 -B scripts/test-architecture-contract.py` and
`python3 -B scripts/kernel/test_refinement.py`.
For a link change, inspect the new image in a private builder directory and
review the independent translation before replacing `linked.sha256`. Never
derive a replacement pin in a production build.

### Supplying a job

The examples below describe ordinary jobs, not [paired streams](#tenant-streams).
Use `"$k" --help` for the option list. After `--` give an absolute guest path
and its arguments, not a shell command. The guest does not inherit your home,
cwd or host environment. Host paths, ancestors and library directories must
be trusted and stable through packing. Bind only public fixtures: a binding
is permission to read its bytes.

* Without a [root image](#boot-a-linux-userspace-image), the main program
  defaults to `--elf /guest/exe /guest/exe` unless explicitly bound.
  `--elf GUEST HOST` discovers the interpreter and transitive
  `DT_NEEDED` libraries. The real loader runs in the guest.
  [Bind](../scripts/kernel/Bind.form) searches explicit `--dir GUEST HOST`
  prefixes and conventional x86-64 library directories. These are **search
  prefixes**, not mounts. Do not assume rpath resolution or automatic
  discovery of plugins, subprocesses, scripts or data.
* `--file GUEST HOST` binds a regular file as-is, including static binaries
  or scripts. Bind interpreters separately. `--tree /guest /host` snapshots
  a nonempty project recursively as raw files in byte order. Use absolute
  non-root paths. [Tree](../scripts/kernel/Tree.form) refuses hidden entries,
  symlinks at or below the root, special files, duplicate destinations and
  more than 32 directory levels. Empty directories aren't materialized.
  Input files are read-only. Create outputs in guest scratch and return them
  on stdout; there is no writeback to the input paths.
* `--env NAME=value` adds or replaces a variable. Defaults: `PATH=/usr/bin:/bin`,
  `LANG=C` and `HOME=/tmp`. Up to 1,024 arguments and 1,024 environment
  strings share 128 KiB including terminators. Up to 8,192 individual file
  bindings and optional snapshot stdin must fit the 1 GiB archive and low guest RAM.
* Stdin defaults to EOF. `--stdin` collects up to 16 MiB **before boot**;
  it isn't an interactive terminal. By default binary stdout and stderr are
  separate and the launcher returns the guest exit status. `--report` merges
  both with boot diagnostics on stdout; `--trace` adds syscall tracing.
  Neither is suitable for extracting binaries. Status 124 can mean timeout
  and 126 infrastructure or load failure; programs can also return either.

* For live input on ordinary KVM, use `--input-bytes N` **instead of**
  `--stdin`. Supply a read-only, nonblocking pipe on launcher fd 0 and
  keep its flags fixed. The guest connects once to `127.0.0.2:1` with an
  IPv4 stream socket. This [input channel](../scripts/kernel/test_input_channel.py)
  reads the pipe, not a host socket. It does not populate guest fd 0 or
  the boot archive. Reads reach EOF when the writer closes and buffered
  data drains, or after N bytes. Polling is supported, but sending, peeking
  and reconnecting are not. A regular file or blocking pipe fails the
  [connection check](../scripts/kernel/Egress.form).

Opening `/dev/console` does not make stdin interactive. Ordinary unpaired
file bindings (`FORMABI1`, UID 1000) give access to snapshot stdin and
send console writes to stdout. Paired jobs and root images restrict data
opens to guest UID 0. With `--initramfs`, the default UID 1000 gets
`EACCES`; `--root` gives EOF on reads and sends writes to stderr before
any `--report` merging.

### Boot a Linux userspace image

Use `--initramfs /absolute/root.cpio` instead of individual bindings. Supply
**one trusted, uncompressed newc archive** and an explicit guest command. The
same supervisor runs on KVM and TCG. This example uses the checkout's static
compiler and GNU cpio; the launcher does not run cpio or a host shell:

```bash
(
  set -euo pipefail
  image=$(mktemp)
  trap 'rm -f -- "$image"' EXIT
  printf '%s\0' form examples/image.form | cpio --null -o -H newc >"$image"
  .lake/serverless/form-kernel --initramfs "$image" -- /form --check --kind rows /examples/image.form
)
```

For a dynamically linked program, include its interpreter, libraries and any
symlink prefixes in the image. For instance, the [distro test](../scripts/kernel/test_distro_boot.py)
starts a shell script as `/init`, follows `/bin` and `/lib64` and runs an actual
pipeline. Omitting the loader must fail even if it exists on the host. There
is no host filesystem fallback, mount, or writeback. The image cannot be
repeated or combined with `--dir`, `--elf`, `--file` or `--tree`. Arguments,
environment, stdin and the separate job grants still work as above.

To reserve an immutable software tree, include an explicit `/opt` directory
with mode `0555`. Only successful [registration](../scripts/kernel/Ramdisk.form)
in the read-only archive pass selects it. An implicit parent, a `0755` entry
or a later `mkdir` does not. After the archive closes, the namespace refuses
new names, alias destinations and renames into the tree. For this image,
stat queries report UID and GID zero for `/` and read-only entries at or
under `/opt`, subject to imported metadata. This does not grant root to the
process or change workspace ownership. The [archive fixture](../scripts/kernel/test_sealed_opt.py)
contrasts this layout with ordinary images.

The [direct boot module reader](../scripts/kernel/Archive.form) is different
from this launcher option. It translates raw newc files, directories and
symbolic links to private `FORMABI1` bindings for `/init`. The guest resolves
links, including a linked `/init` or shebang interpreter. Dangling links,
loops and a non-executable target fail boot. This is not a disk mount. It accepts empty
`dev/console` (5:1) and `dev/null` (1:3) character records as markers,
not device grants. Omit them from `--initramfs` images. The Arch converter
skips the `dev` and `proc` directory entries and rejects their children.
The guest supplies its own virtual entries in both cases.

Only a successful direct raw newc conversion marks the guest as booting
from an initramfs. Its PID 1 starts as guest UID 0. That marker permits
[limited mount activation](../scripts/kernel/ApiMount.form) for proc,
sysfs, tmpfs at an empty `/run`, devtmpfs, tmpfs at `/dev/shm` after devtmpfs
and cgroup2 beneath an active sysfs. The [bounded descriptor API](LINUX-SYSCALLS.md)
can attach proc, sysfs, tmpfs and cgroup2 at supported targets, not
devtmpfs. [Paired tests](XPS-LINUX.md) use only
disposable guest disks and virtual devices.
Neither launcher `--initramfs` nor `--root` sets the marker. The paired
service still uses guest UID 10001. None of these guest identities or
mounts grants access to the host filesystem.

For the launcher’s `--initramfs` option:

* Use `070701` with zero check fields, four-byte alignment, one empty
  `TRAILER!!!` record and only zero padding after it. Use relative names
  (optional leading `./`), at most 255 bytes per component and 4,095 bytes
  for the resulting absolute guest path. One `.` directory record is allowed.
  Implicit parents and empty directories work. Empty components, traversal
  and installing through a symlink are refused.
* Use directories, regular files and symbolic links. No device nodes,
  FIFOs, hard-linked files or duplicate non-directory paths. File bytes are
  read-only. Regular files and imported directories keep the low nine mode
  bits; the image cannot assign host IDs, set-ID bits or change synthetic
  directories' modes. Symlinks resolve inside the guest, with a 40-hop limit.
* Allow at most 65,536 non-trailer records, 16 MiB of record names and
  65,536 total nodes **including** synthetic entries and implicit parents.
  The boot input, including metadata and snapshot stdin, must fit 1 GiB
  and low guest memory. An invalid record after the program still prevents launch.

[ImageSource](../scripts/kernel/ImageSource.form) selects a distinct, single-record
boot format. [Ramdisk](../scripts/kernel/Ramdisk.form) decodes it before exec.
Form checks the actual control-flow plans and conditional laws for the format,
header bounds, name terminators, cursor advance, node installation and boot
success. These rely on the specified memory, arithmetic, branch and callee
contracts; they do not prove Linux equivalence or make untrusted images safe.

### Compare distribution roots

The [offline distribution checks](DISTRIBUTIONS.md) compare the same
pinned Alpine, Debian, Ubuntu, openSUSE and Arch userspaces in Linux,
Form KVM and Form TCG guests. They exercise the distribution shell,
package database and file operations without a host root fallback. Two
roots also run a local dpkg lifecycle. Two others apply tmpfiles rules and
create system accounts with sysusers. The comparison checks exact output
against independent expectations, not just agreement between guests.
The separate [two-service comparison](DISTRIBUTIONS.md#service-manager-comparison)
passed on the pinned Arch and openSUSE roots on all three backends. It
requires a producer and consumer under PID 1 and manager status 23. These
are specific guest workloads, not normal distribution boots.

### Boot and check the Arch bootstrap

After the normal build, use a verified **2026.12.01** Arch x86-64 bootstrap
archive. [arch_root.py](../scripts/kernel/arch_root.py) lists the release,
key fingerprint and hashes. Verify the detached signature with a trusted
Arch keyring first. Run as an ordinary user with Python 3.14, GNU cpio,
unprivileged bubblewrap, KVM and QEMU available:

```sh
archive=/absolute/path/to/archlinux-bootstrap-x86_64.tar.zst
python3 -B scripts/kernel/check_arch.py "$archive"
```

This checks both the archive and the generated newc digest. The converter
keeps the stock program bytes and symlink targets; hard links become
independent copies. The pinned image has 33,413 entries and 570,171,572
bytes. It does not use the host's installed root as a fallback.

* On both KVM and TCG, stock Bash runs as PID 1, checks the distribution
  and executes a pipeline. The default identity is 1000:1000. With a newc
  image only, `--root` selects guest 0:0. This changes guest identity, not
  the host process or its authority.
* [The terminal test](../scripts/kernel/test_archlogin.py) runs stock
  `script` and `agetty` on a private PTY. It checks the login prompt, types
  and erases a character, then verifies alarm teardown. It never submits a
  username or password and does not test PAM authentication.
* With guest `--root`, the stock `/usr/lib/systemd/systemd` runs as PID 1 in
  container mode. The tests install their own units in guest RAM, select
  one target explicitly and disable generators. [Two services](../scripts/kernel/test_system_units.py)
  verify parentage and pass state through `/run`. [Stop and failure tests](../scripts/kernel/test_system_stop.py)
  check reverse stop order, cleanup and suppression of a dependent after
  its prerequisite fails. A [supervised terminal](../scripts/kernel/test_system_login.py)
  exercises the stock prompt under the manager and checks distinct PTY,
  service and manager statuses.
* The [soft reboot](../scripts/kernel/test_system_soft.py) starts with no
  state file, requests a userspace reboot and checks the manager's
  serialization/restart messages, state surviving in `/run` and a different
  service on the next pass. Both passes occur in **one** VM. This is not
  a hardware reset or a kernel reboot.
* [The package test](../scripts/kernel/test_archtransaction.py) queries
  the stock package database and exercises local install, a refused
  dependency break, upgrade, byte checks and removal with stock `pacman`.
  It uses a separate writable root and database under guest `/tmp`. This
  is offline; it does not update the host or the immutable input image.

Each scenario starts a fresh VM. This does not boot the distribution’s
default target, authenticate users or exercise a hardware shutdown.
To reproduce the userspace probe without the other checks, choose a fresh
output path on the host:

```sh
python3 -B scripts/kernel/arch_root.py "$archive" "$PWD/arch.cpio"
.lake/serverless/form-kernel --kvm --report --initramfs "$PWD/arch.cpio" -- \
    /bin/bash --noprofile --norc -c 'echo "PID $$ UID $UID"; cat /etc/os-release'
```

For a separate upstream ABI sample, build the ten unmodified LTP 20240524
cases listed in [ltp_checks.py](../scripts/kernel/ltp_checks.py). Run
`python3 -B scripts/kernel/ltp_checks.py --extended --bin-dir /path/to/bin --backend linux`,
then repeat with `kvm` and `tcg`. The checker compares individual results
and rejects warnings, skipped tests and cleanup failures. This is not a
full LTP run or a proof of compatibility.

### Job limits and grants

| Option | Default | Accepted range and scope |
| --- | ---: | --- |
| `--memory` | 2048 | 128–49152 MiB in 1 MiB steps on ordinary KVM; 128–3072 MiB on TCG or paired KVM |
| `--ticks` | 3000 | 1–360000 guest PIT ticks, nominally 100 Hz |
| `--wall-ms` | 60000 | 1–3600000 ms, host watchdog from binding resolution through exit |
| `--output-bytes` | 67108864 | 1–1073741824 bytes of combined stdout and stderr payload, excluding monitor diagnostics |
| `--tasks` | 64 | 1–256 live or unreaped task slots including threads; setting this option requires KVM |
| `--cpus` | 1 | 1–96 vCPUs on ordinary KVM; TCG accepts only 1; paired KVM rejects the option |
| `--input-bytes` | none | 1–1073741824 bytes from a single pipe. Ordinary KVM only, incompatible with `--stdin` and `--allow-tcp`. |
| `--scratch` | none | One absolute path to a trusted, private host directory with 8 GiB available for disposable file growth. Ordinary KVM only. |
| `--volume` | none | One absolute path to a private host directory (exactly two with `--pair`, see above); exposes a snapshot at `/persist`. The caller must own it and its mode must be exactly `0700`, otherwise the launcher exits 126 with `invalid supervisor or archive` |
| `--allow-tcp` | none | Up to eight distinct numeric `IPv4:PORT` destinations for outbound TCP |

An explicit task limit, more than one vCPU, memory above 3072 MiB,
`--input-bytes`, `--scratch`, `--volume` or `--allow-tcp` requires KVM.
The [launcher](../scripts/kernel/Run.form) rejects `--tcg` with any of
these in either option order. It never silently drops a limit or retries
the job on an emulator. These values come from the launcher, not the
program's environment or file archive.

**High memory.** Above 3072 MiB, low RAM stays at 3072 MiB. The extra
1–46080 MiB starts at guest physical address 16 GiB, immediately after
the scratch aperture, and ends no later than 61 GiB (exclusive). The
[allocator](../scripts/kernel/Ramdisk.form) uses these frames first for
private user pages, zeroing them before use, then falls back to low RAM.
Boot data, page tables and shared pages still need low RAM. A larger
[RAM grant](../scripts/kernel/test_high_memory.py) does not enlarge the
archive or the per-mapping limits.

**Disposable scratch.** For example, with a trusted directory on a filesystem
supporting `O_TMPFILE`, `fallocate` and shared mappings:

```sh
scratch=$(mktemp -d)
"$k" --kvm --scratch "$scratch" -- /bin/sh -c 'echo ephemeral > /tmp/item'
rmdir "$scratch"
```

The directory and ancestors must be controlled by the operator, not the job.
The launcher requires an absolute path but does **not** enforce ownership,
permissions or absence of symlinks for this option. It does not import any
host file. [Monitor](../scripts/kernel/Monitor.form) preallocates an unnamed
8 GiB inode and registers a separate KVM slot at guest physical addresses
`[8 GiB, 16 GiB)` before publishing the grant. Failure stops boot. Close and
unmap on monitor exit dispose of the backing, not a secure-erasure guarantee.

This is **not extra process RAM**. The [supervisor](../scripts/kernel/Rights.form)
maps those frames supervisor-only and non-executable. On the ordinary growth
path [fdResize](../scripts/kernel/Fd.form) charges the whole replacement extent,
not just the difference. Truncation, deletion and replacement do not replenish
the grant. Root `statfs` reports this remaining capacity. The first small
allocation, metadata and private mapping copies still need RAM. Shared
mappings of scratch data are refused.

[`fileLimit`](../scripts/kernel/Ramdisk.form) allows an ordinary writable file
to grow to **1 GiB** only when `scratchTotal` reports the full 8 GiB grant.
This is the original capacity, not free space. A resize can still run out of
space below that ceiling. Without scratch the allocator uses RAM and the
ceiling is **64 MiB**, even with extra KVM user RAM. Larger outputs require
incremental transfers. Archive and persistent volume limits do not change.
[The large-output fixture](../scripts/kernel/test_large_scratch.py) specifies
relative writes across 64 MiB, rename, readback, truncation and accounting,
with separate oversized truncate controls for RAM and scratch.

The [publication](../scripts/kernel/tenant/LaunchCutScratch.form) and
[allocation](../scripts/kernel/ScratchLaw.form) laws rely on the host providing
fresh zero-filled private backing, truthful Linux and KVM results, and serialized
supervisor updates. They do not prove the host filesystem or KVM implementation.

**Separate PC compatibility fixture.** The launcher's `--tcg` mode still
accepts only 128–3072 MiB and no `--scratch`. [The PC fixture](../scripts/kernel/test_pc_scratch.py)
instead boots a trusted Multiboot ELF and one packed initrd directly with
QEMU `-machine pc -accel tcg -cpu max -smp 1`. Its 15360 MiB configuration
uses fresh, private, zero-filled RAM at [8 GiB, 16 GiB) for **volatile**
scratch, not a host file, extra user RAM or persistent storage. The 3072 and
15359 MiB cases expect no grant. This is an exact map match, not a minimum
RAM threshold.

[`setupTransport`](../scripts/kernel/Ramdisk.form) checks the Multiboot info
address `0x9500`, flags `0x24f`, `mem_upper = 0x2ffb80` KiB, one module and a
192-byte map at `0x9000`. The record at `0x9090` must have size 20, base
4 GiB, length 12 GiB and type 1 (usable). Only the scratch flag is set.
`scratchTotal` also requires the direct transport byte and the word at
`arena + 48` to be zero. The operator must provide a truthful, nonoverlapping
map and a blank, single-CPU machine. The checks do not establish those
assumptions or grant scratch on arbitrary Multiboot systems.

For programs inspecting their own image, a read-only open of `/proc/self/exe`
can reopen the live regular file. [selfOpen](../scripts/kernel/ProcIdentity.form)
checks the original name identity, not just the spelling. After replacement it
returns `ENOENT` rather than opening a different file. This does not implement
Linux's retention of a deleted executable. Exercise both interfaces with
`python3 -B scripts/kernel/test_scratch.py` and the source-drift controls with
`python3 -B scripts/kernel/test_scratch_contract.py`.

**Persistent storage.** Use a dedicated, stable directory owned by the invoking user,
mode `0700`, without symlinks in its path. Linux `openat2`, exclusive advisory
locking, atomic same-directory replacement, and reliable file and directory
`fsync` are required. The guest cannot name host files. The directory is
**not** a mount: reserve `form.volume` and `form.pending` for the monitor.
Do not edit them, share the directory with other writers, or put secrets in it.

```sh
v=$(mktemp -d)
"$k" --volume "$v" -- /bin/sh -c 'echo saved > /persist/item'
"$k" --volume "$v" -- /usr/bin/cat /persist/item
```

A job starts with the last committed snapshot or an empty `/persist`.
The root cannot be replaced. A conflicting input or invalid snapshot stops
boot. The bounded stream holds regular files, directories, symlinks, modes
and access/modification timestamps. Names, metadata and contents must fit
**together** in 64 MiB. This is not a block device or a general host filesystem.
A successful `fsync`/`fdatasync` on a file node publishes the whole subtree;
a zero-status exit also commits, returning 126 on failure. A nonzero exit
does not perform the final commit or undo an earlier sync.

[Vault](../scripts/kernel/Vault.form) writes an exclusive staging file,
checks lengths, writes the header and checksum, syncs the file, renames it,
then syncs the directory **before** acknowledging. Given the host guarantees
above, interruption before rename leaves the old image; between rename and
directory sync either complete image can survive. Acknowledged changes survive
reopening. Recovery ignores unfinished staging files and rejects a damaged
commit rather than quietly starting empty. I/O failure can make the result
uncertain; the monitor stops accepting updates. The checksum detects damage,
not malicious replacement. [The durability law](../scripts/kernel/VaultLaw.form)
is conditional on the staged data and filesystem contract, not a proof of
Linux, the physical disk or crash-free execution.

**Snapshot format (v1).** All integer fields are little-endian 64-bit words.
The [24-byte header](../scripts/kernel/VaultLayout.form) contains the eight
bytes `FRMDISK1`, the exact payload length and the checksum. Start at 1 and,
for each payload byte, set `h = (65599 * h + byte) mod 2^32`. The
[writer](../scripts/kernel/VolumeWrite.form) emits the following payload:

1. The six bytes `FORMV1` and two zero bytes.
2. Zero or more records. Each has seven words (name length, mode, data
   length, atime seconds and nanoseconds, mtime seconds and nanoseconds),
   followed immediately by the name and data, with no padding or terminators.
3. Seven zero words and end of input.

The root is implicit. The [reader](../scripts/kernel/VolumeRead.form)
requires distinct absolute names under `/persist/`, at most 4,095 bytes each.
Components are 1–255 bytes with no NUL, `.` or `..` components. Parent
records must describe directories, not links; they can follow their children.
Directory data is empty. Link targets are 1–4,095 bytes without NUL; regular
file data is binary. A valid checksum does not bypass these checks.

**Network.** Guest-local sockets and `127.0.0.1` stay inside the VM. For
example, `--allow-tcp 127.0.0.2:8080` lets the job connect to a **host**
listener at exactly that endpoint. This is the sole grantable loopback
address. Grant only services you would allow the job to use directly.
No wildcard, DNS, inbound forwarding or external UDP is provided. The host
[checks the endpoint](../scripts/kernel/EgressGuard.form) before connecting
and confirms the connected peer. Per job: at most 16 live external sockets,
64 connection attempts, a one-second connect poll, 16 KiB per device transfer
and [16 MiB total](../scripts/kernel/EgressBudget.form) sent and received
(including successful peeks). Neither a guest handle nor an address is a host
file descriptor or pointer.

**Parallelism and isolation.** With `--cpus N`, up to N runnable tasks can
execute user code concurrently. Only the main CPU runs supervisor services.
It [joins all active peers](../scripts/kernel/TrapBarrier.form) before
servicing traps. Up to [95 secondary vCPUs](../scripts/kernel/test_manycpu.py)
can run user tasks. The launcher limit does not change the 16-vCPU cap per
paid share. Each secondary stops on a system call, exception or interrupt.
Its frame and fault address return through a private [8 KiB mailbox](../scripts/kernel/Peer.form).
The first page holds the 104-byte TSS at `+0x400` and the 528-byte IDT at
`+0x800`. The second page is a ring-0 stack ending at `+0x2000`.
The main CPU handles pending calls and exceptions after joining the peers.
For a deferred page fault it retries the original instruction on the main
CPU with that task's restored address space and no peer launch. A sibling
may already have populated a lazily allocated page. Retrying avoids denying
a legitimate write using the stale non-present error, while an actual
violation traps again with fresh fault information.
[TrapRetryChecked](../scripts/kernel/TrapBarrier.form) constrains that branch
of the dispatch plan, not the processor's fault semantics. The
[EFI RAM desktop](XPS-ARCH.md#how-processors-join) uses the same dispatch
with a different secondary transport. See the
[selection and join rules](../scripts/kernel/TwinLaw.form) and
[worker handoff](../scripts/kernel/PeerReceipt.form). The [peer gate check](../scripts/kernel/PeerSites.form)
also checks the linked entry and exit sites before sealing the image.
The monitor requires KVM interrupt delivery, immediate exit and XSAVE support. The design depends
on KVM register and interrupt semantics and Linux eventfd visibility. It is
not general SMP, a fairness guarantee or a multicore hardware refinement proof.

Peer selection scans a prefix, not the whole task table on every launch.
[Reservation](../scripts/kernel/Clone.form) records the greatest slot it
has reserved before returning a vacancy. A failed clone, reaping or reuse of
a lower slot does not shrink the prefix. With a peak of zero there is no
peer to launch. Otherwise [selection](../scripts/kernel/Twin.form) wraps
at that inclusive peak, even for a non-power-of-two task limit. A peak
above 255 is rejected. The main scheduler still scans 256 slots.

[TaskPeakLaw](../scripts/kernel/TaskReserve.form) checks the reservation
step; [TwinOwner](../scripts/kernel/TwinOwner.form) checks the launch plan
at entry and at the scan step, assuming a stable prefix and serialized
supervisor. These are not a global scheduling or progress proof. The KVM
[reuse](../scripts/kernel/test_peer_peak.py) and
[ceiling](../scripts/kernel/test_peer_ceiling.py) tests sample peer dispatch
after low-slot reuse and at slot 255 under first-free allocation. APIC IDs
identify CPUs, not task slots.

The [worker test](../scripts/kernel/test_manycpu.py) needs a guest task slot
for its leader as well as one per worker. It requests enough slots explicitly
above the default 64. At 1–16 CPUs it spins at the start barrier. At wider
settings it yields until all workers are ready: a spin can starve thread
creation on an oversubscribed host. The full test requires every requested
APIC identity, consistent filtered CPUID features, per-thread TLS and
FP state, joins and children. The separate
`--abi-only` check exercises the affinity and CPUID interface without those
workers. Neither test measures simultaneous physical core availability.

**Guest [CPU affinity](../scripts/kernel/Platform.form).** The raw
`sched_getaffinity` syscall reports CPUs 0 through N−1. It writes an 8-byte
mask for up to 64 CPUs or a 16-byte mask for 65–96 and returns the number of
bytes written. The buffer size must be a multiple of 8 and large enough for
the result. `sched_setaffinity` accepts only masks that include every online
CPU. It ignores offline bits and treats missing bytes as zero. An empty online
selection fails with `EINVAL`. A nonempty proper subset fails with
`EOPNOTSUPP`. Success does not pin a task to a CPU.

[Task reservation](../scripts/kernel/TaskBounds.form) counts occupied slots;
reaping makes a slot available again. [Arena allocation](../scripts/kernel/ArenaProof.form)
and [fork](../scripts/kernel/ForkSafety.form) check local extent, copy,
read-only borrowing, failure rollback and release obligations. Namespace
records use a lazy two-level table: an 8 KiB directory and 4 KiB per 64
allocated records instead of eagerly clearing 4 MiB. The proofs assume valid
initial ownership, truthful memory operations and serialized updates. They
do not establish noninterference between arbitrary programs or a security
boundary for untrusted tenants.

### What runs and what is checked

[Entry](../scripts/kernel/Entry.form) sets up paging, interrupts and the
privilege transition. [Linux](../scripts/kernel/Linux.form) uses one
[dispatch declaration](../scripts/kernel/Routes.form) to select one of
34 handler groups covering 317 syscall numbers. The service group selects
its implementation using the full syscall number. The [syscall catalog](LINUX-SYSCALLS.md) lists exact
routes and restrictions. Unless denied by a [per-thread filter](LINUX-SYSCALLS.md#per-thread-syscall-filters),
unknown numbers return raw `-ENOSYS` (`-38`).
The guest implements processes, threads, pipes, signals, poll/epoll,
futexes, private and shared mappings, RAM files, local sockets and IPv4
loopback. It defaults to 64 task slots, with 256 slots per descriptor table
and a 64 MiB writable-file limit (1 GiB with full scratch).
The soft and hard `RLIMIT_NOFILE` limits
default to 256. The soft limit bounds new descriptor numbers. Guest cgroup
`pids.max` can further restrict task creation, including threads. CPU
timers sample user execution, so profiling and
virtual timers use the same clock. External TCP and durable storage need
explicit launcher grants. Mappings that request write and execute
permission together are refused.

Legacy `clone` ignores `CLONE_DETACHED` in supported modes unless combined
with `CLONE_PIDFD`. That combination and `clone3` with `CLONE_DETACHED`
return `EINVAL`. Guests can [request a parent-death signal](../scripts/kernel/test_pdeath.py)
with `prctl`. A surviving [hard link](../scripts/kernel/test_exec_alias.py)
can still launch an executable or script after its original name is unlinked.

The tested Node workload uses `--jitless`. In separate startup probes,
normal V8 and OpenJDK 21 (even with `-Xint`) both requested
`mprotect(PROT_READ | PROT_WRITE | PROT_EXEC)`. The guest returned
`EACCES` and neither program completed startup.

The [application tests](../scripts/kernel/test_machine.py) use installed
Linux programs, not substitutes in the dispatcher. After building:

```sh
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_machine.FormKernel)
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_machine.FormDirect test_machine.FormApplications)
```

To run both plus the workload regressions in one command, run
[check-workloads.sh](../scripts/kernel/check-workloads.sh) from this checkout
after the build. It checks raw archive admission, paired launch policy and
[pidfd edge notifications](../scripts/kernel/test_pid_edge.py) on Linux, KVM
and TCG, including nested epoll and rearming after a child exits. It also
runs mutation controls, a paired Linux/KVM [syscall
comparison](../scripts/kernel/test_differential.py), and [2,048 real
jobs](../scripts/kernel/test_app_matrix.py) across 16 GNU tools, including
invalid arguments and binary inputs. The comparisons check results, not full
Linux semantics. The TCP tests need no Internet access.

The workstation gate also compiles small programs with the host C toolchain,
Wayland client/server, GTK3, Cairo, libsystemd, liburing, libseccomp and
libpng development files. The process tests require a native Linux host
that permits `clone3` and provides glibc's `pidfd_spawn`. The native
file comparisons need `O_TMPFILE` support in `/tmp` and in the test
scratch directory. The tests compare
a shared buffer over a socketpair and a named UNIX stream, a local
D-Bus method/reply exchange and a shared image transfer. No running
compositor, display hardware or system bus is needed. These cases do not
establish that a complete desktop or init system runs.

The first suite uses TCG; the second requires KVM. The workstation cases
also assume local Arch toolchains, library paths and installed Jcode. The
workload gate uses a private D-Bus daemon, GTK3 and Xvfb, Bash on a
pseudo-terminal, Vim, tar/gzip, curl over loopback, iproute2, findmnt and
an offline package database. The [deployment and rollback comparison](../scripts/kernel/test_swapapps.py)
requires GNU `mv -T --exchange --no-copy` and util-linux `exch`. It checks
that open descriptors retain their contents across the exchange and that
rolling back restores the original directory and file identities. A
[separate link test](../scripts/kernel/test_symlinkalias.py) compares
relative symlinks in different parents and checks held descriptors after
the last name disappears. The
[stock tool comparisons](../scripts/kernel/test_workstationapps.py)
use GNU `cp -a`, `tar` and `mv` to track hard-linked symlinks across copies,
archive extraction and a directory exchange. They also use rsync to check link
preservation and stale file deletion in a local mirror, and FFmpeg with the
lavfi test source to check every byte of a generated RGB frame. No host media files or devices are
required. The [tmux comparison](../scripts/kernel/test_tmuxapp.py)
starts a private foreground server, exchanges input with a detached shell
pane, checks the captured output and shuts the server down. Its Linux
reference requires `bwrap` with unprivileged user namespaces and `taskset`;
the guest uses the installed tmux and glibc C.UTF-8 character table.
The workstation suite validates unit files offline. The separate
[Arch check](#boot-and-check-the-arch-bootstrap) also boots systemd as PID 1.
It tests Niri configuration parsing separately from the
[nested session](#run-the-nested-jstack-desktop).
For example, to compare two mount-query paths, exercise shell job control
and check spawn and unnamed file behavior without the full run:

```sh
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_mountapps test_shellsessionapp test_spawnattr test_spawnhandle test_unnamed)
```

#### Run the nested Jstack desktop

After the regular kernel build, run this from the checkout on a Linux KVM
host with the Arch/Jstack packages below. Choose a **new** output filename.

```sh
python3 -B -Werror scripts/kernel/test_niri_session.py --screenshot form-desktop.png -v
```

The [session test](../scripts/kernel/test_niri_session.py) stages a private
image and runs it twice: in isolated Linux namespaces, then in a 3 GiB Form
guest. Each run starts its own Xvfb server, Mesa software renderer, Niri
compositor, Waybar with Jstack's workspace program, and Foot. A shell on
Foot's PTY runs the **packaged Jcode CLI**. An offline provider requests a
real compile, assemble, link and execute job, and checks the tool response.
The shell runs the generated program again. The probe, unlike the supervisor,
is ordinary application code, not a verified build.

The test checks the focused window's title, changes workspaces through Niri
IPC, checks that the painted workspace label changes and returns to its
initial pixels, and asks Niri to quit. It compares the entire 1280×800 PNG
against Linux and saves the **guest** image. Controls remove the IPC endpoint,
change the shell result and freeze the panel's input. None can pass as a
successful session.

This is a reproducible headless session with fixed configuration, not a
login, an interactive display connection or a hardware driver test. It
uses no host desktop socket, user profile, credentials or external model.
It requires Niri, Foot, Waybar, grim, Xvfb, Mesa with softpipe, and the Jstack
agent and workspace helper in addition to the workstation dependencies.

#### Other workstation cases

The image and workstation tests use the installed applications, not test
replacements for their programs. The workloads have specific boundaries:

* [Foot](../scripts/kernel/test_foot_surface.py) starts a real shell on a PTY.
  A test Wayland server checks two titles and compares the dimensions and RGB
  checksums of two different frames with Linux. Both runs disable speculative
  shared-memory pooling. [Nano](../scripts/kernel/test_editor_pty.py) edits
  and saves a file through a PTY. [Neovim](../scripts/kernel/test_nvim_image.py)
  edits a writable project copy with Lua, reopens the file and compares its
  buffer with bytes read by a child process. [tmux](../scripts/kernel/test_tmux_session.py)
  runs an interactive Bash pane, accepts typed commands and captures the
  results. Its detached control clients use regular files for stdio because
  the guest does not grant arbitrary console descriptors over SCM_RIGHTS.
* [Openbox](../scripts/kernel/test_openbox_image.py) runs in the guest
  with its own Xvfb display. After Openbox signals that it has started,
  an Xlib client switches workspaces and checks that its window actually
  disappears and reappears. The Linux control
  uses a private network, PID and mount namespace. Neither run attaches to
  the host display.
* [Niri](../scripts/kernel/test_niri_image.py) validates good and bad KDL and
  its IPC client queries a controlled socket for the installed Jstack workspace
  organizer's dry run. [Fish and the Waybar battery helper](../scripts/kernel/test_jstack_status.py)
  run on the guest, with synthetic AC and battery data for the latter. These
  tests also check the [Waybar workspace helper](../scripts/kernel/test_jstack_workspace.py)
  changes its active indicator on a synthetic Niri event stream. The IPC
  fixtures do **not** run the compositor or power-management drivers.
* [D-Bus](../scripts/kernel/test_session_bus_image.py) permits and rejects
  calls under a private bus policy. [systemd-socket-activate](../scripts/kernel/test_socket_activation.py)
  passes a listening UNIX socket to a service on fd 3. A ping/pong exchange
  checks activation; the service rejects a wrong LISTEN_PID. This does not
  boot systemd as PID 1. [FLAC](../scripts/kernel/test_audio_image.py)
  round-trips PCM data and rejects damaged input, without an audio device.
  [Lynx](../scripts/kernel/test_browser_jobs.py) fetches a local site, renders
  links and forms, and handles a 404. The stock WebKit JavaScriptCore shell
  runs typed-array and promise jobs without JIT. Neither check establishes
  that a full graphical browser runs. In a separate trial, headless Firefox
  exited in the guest before producing a screenshot of a local HTML page.
* [libalpm](../scripts/kernel/test_alpm_transaction.py) installs, upgrades and
  removes a package in a disposable root. The [OCI workload](../scripts/kernel/test_oci_bundle.py)
  extracts a layer with bsdtar and checks the configuration generated by
  `runc spec --rootless`. A second test extracts a trusted application layer
  in one guest and uses GNU find and cpio there to export a bootable image.
  A fresh guest runs the extracted program through a symlink and cannot
  access the first guest's conversion tools. This is **not** a container
  runtime or a test of Linux namespace isolation.

These cases expect GNU cpio, binutils, the Arch CPython 3.14 layout, C.UTF-8,
Wayland protocols and scanner, Liberation Mono, xterm terminfo, libalpm and
Xlib headers, bubblewrap with user namespaces, WebKitGTK 6.0’s jsc shell,
the named programs and Jstack packages. They use local fixtures rather than
copying a user profile or reaching an external service.

The [application cases](../scripts/kernel/test_machine.py)
cover Git, Make, GCC, a parallel Ninja/C++ build, offline Cargo/rustc, CPython
subprocesses, unnamed temporary files, timers and sockets, SQLite transactions
across processes, and Node loopback. One case rebuilds the compiler twice, then the builder and
supervisor inside the VM, and compares the returned artifacts byte-for-byte.
Another runs Form on [two migrated theorem inventories](LEAN-REFERENCE.md#port-a-theorem-inventory).
The KVM guest returned the same proof frames as Linux (49,000 bytes for
`XpsTiming`, 206,504 for `ResidentAgenda`). With an incorrect indexing
witness the guest rejected the proof and preserved the last good frame.
For a larger check, [export the matched inventories](LEAN-REFERENCE.md#port-a-collection)
and recheck all the generated sources in one guest without Lean.

The Pages test compares Linux, TCG and KVM proof frames for
[Pages](../scripts/kernel/Pages.form). On both guest backends it requires
rejection of three edits without replacing the last good frame: carrying the borrowed
tag instead of the file tag (`pgPublishedFields`), replacing OR with AND
(`pgJoinedRights`), and marking W plus X as W alone (`LeafPairCases`).
On the host, even after re-pinning the edited source, changing the required
file-tag mask to zero and supplying only a proof that `pgPublish` equals
itself fails at `ArchResult_pgPublish`.

Jcode imports/exports disposable memories and runs a real shell tool to
compile, link and execute a Form program. The [two-turn provider](../scripts/kernel/ToolService.form)
is a deterministic loopback fixture, **not** model inference or a remote API.
It sends the final reply only after the shell reports a successful build
and the expected [probe](../scripts/kernel/Probe.form) output. The test
also changes that output and checks that no reply is accepted. To run
just this case with KVM and an installed `~/.local/bin/jcode`:

```sh
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_machine.FormApplications.test_jcode_tool)
```

The [Jstack image test](../scripts/kernel/test_jstack_image.py) starts
`/usr/bin/jcode` through the installed symlink, launcher scripts and packaged
binary inside a newc image. It imports one synthetic memory with
`HOME=/persist` and a private `--volume`, then boots a fresh VM with that grant
and exports the same record. A third VM without the grant sees neither
`/persist` nor the memory. The positive and negative tool jobs use a
throwaway home, with no credentials or external connection.
To run just the Jstack cases after building:

```sh
(cd scripts/kernel && python3 -B -Werror -m unittest -v test_jstack_image test_jstack_status test_jstack_workspace test_niri_image)
```

The [dispatch compiler](FORM-LANGUAGE.md#dispatch-by-numeric-key) produces a
bounded 512-entry lookup and a logical classifier from the same declaration.
[RouteLaw](../scripts/kernel/RouteLaw.form) proves uniqueness of the number
and tag for each key. [SyscallPolicy](../scripts/kernel/SyscallPolicy.form)
checks the ordered key/tag inventory of the same tree that `DispatchLaw`
equates with the classifier, then independently fixes the compatibility keys.
[SyscallRefusal](../scripts/kernel/SyscallRefusal.form) connects the zero
lookup result to the caller's error path under explicit read, comparison
and arithmetic assumptions. [RouteProbe](../scripts/kernel/RouteProbe.form)
checks all 512 slots against an independent table and tries out-of-range
words. In guest mode it also issues real syscalls, checking `getpid`,
`ppoll` and exact refusal of unlisted, x32 and high-bit numbers. These runs are
regressions, not a proof of the semantics of every handler.

For page tables, the [bit ranges](../scripts/kernel/Pte.form) determine the
[masks](../scripts/kernel/PageMasks.form). The [page walker](../scripts/kernel/Pages.form)
uses ten [pure word functions](FORM-LANGUAGE.md#pure-word-functions) from
[Leaves](../scripts/kernel/Leaves.form). They encode and decode entries,
mark demand-zero and past-EOF pages, change protections and reset pages.
`pgFileEntry` sets the file tag (bit 52),
`pgViewEntry` also sets the borrowed tag (bit 53), and `pgPublish` carries
forward only the file tag from the old entry. `pgDetachView` proves that
replacing a borrowed view this way agrees with a private file entry at all
64 bit positions.

In the word model, [LeafWriteNX](../scripts/kernel/LeafGuard.form) proves
that for every masked frame and every key admitted by the
[page policy](../scripts/kernel/Permissions.form), a writable entry has the
no-execute bit set. `LeafFileSafe`, `LeafViewSafe` and `LeafPublishSafe` rule
out simultaneous write and execute for the composed entries. With the
narrower `ViewRights` policy, `LeafViewReadOnly` rules out writes. Grouped
`finite_cases` branches must cover the policy in order.
[LeafProbe](../scripts/kernel/LeafProbe.form) exercises the executable
functions on all eight raw protection values, including the two excluded
by policy, and checks publication with noisy prior entries.

When ELF segments share a page, the native `pgJoined` word ORs the request
with the three software rights bits that `pgDecode` extracts from the old
leaf. Preflight checks the **union** with `PageAllowed`. Publication calls
`pgJoined` again, relying on the serialized edit to keep those rights stable.

`LeafPairCases` checks all 36 ordered pairs of individually admitted keys.
Given a matching decode for the old leaf, `LeafJoinCases` proves that 28
pairs yield an admitted key and a W^X-safe publication on a masked frame.
For the other eight, publication would allow both write and execute, and
no admitted key matches the union (6 or 7). `LeafEntryJoin` and `LeafViewJoin`
supply the decode for ordinary entries and `ViewRights` views respectively,
allowing a different frame after detachment. These word proofs do not verify
the entire loader policy or guarantee execution of emitted x86 code.

The [loader test](../scripts/kernel/test_machine.py) `test_load_page_join`
splits Probe's ELF segment just after the entry byte on the same 4 KiB page.
RX plus R prints `FORM PROBE PASS`. Changing only the second segment's flags
to RW makes the loader refuse the executable (status 126). Neither segment
alone requests W+X.

Other checked interfaces include [deferred fills](../scripts/kernel/Deferred.form),
[accounting](../scripts/kernel/Charges.form), [interval timers](../scripts/kernel/AlarmLaw.form)
and [output ordering](../scripts/kernel/BurstLaw.form). Policy and layout
sources produce proof definitions alongside executable constants or membership
procedures. These are theorems of the stated models, assuming such things as
faithful copies, fresh zeroing and serialized non-wrapping updates. They do
**not** prove x86 lowering, hardware behavior, all traps, Linux equivalence or
machine-level isolation. The release gates remain open.

### Compare this workload

```sh
taskset -c 3 python3 -B scripts/kernel/test_machine.py --benchmark 24
```

Choose an available CPU on other machines. The harness records affinity,
kernel version, hashes and quartiles. It alternates Linux and direct KVM,
checks exact program output and times the same tools and source. One run
at `30efcdb1` on [the XPS](INTEL-SDM-COVERAGE.md#machine-targets), Linux
`7.3.6-arch1-2`, logical CPU 3:

| Median | Linux | Form Kernel (KVM) |
| --- | ---: | ---: |
| Counter loop, TSC ticks/iteration | 6.86 | 6.86 |
| Integer mix, TSC ticks/iteration | 6.60 | 6.60 |
| `getpid` loop, TSC ticks/iteration | 352.69 | 161.87 |
| Warm Make → Form → as → ld → run, million TSC ticks | 31.21 | 17.14 |
| Eight builds including launch and teardown, ms | 64.13 | 58.00 |

24 launch pairs, 216 timed loop blocks and 168 timed builds per side. Wall
time includes the warmup build. The median for the eight-build job was
9.55% lower under KVM. The middle half of wall times ranged from 62.75 to
64.98 ms on Linux and 56.59 to 59.80 ms on KVM. An earlier run at
`cce6c3ee` measured medians of 61.98 and 56.75 ms respectively.

The two compute loops were nearly unchanged. Linux uses the host
filesystem; the VM uses disposable RAM files and a narrower ABI. This does
not equate durability or establish a universal speedup. TSC ticks are not
core cycles. Remeasure your actual workload rather than extrapolating.

## Fixed resident service

**Development with public test inputs only.** One fixed x86-64 guest takes
new batches after boot. Up to 16 logical accounts share one CPU and a reused
CPL3 worker arena. The workload is a bounded byte accumulator, not arbitrary
native code or a POSIX host. The [paired service](SERVERLESS.md) instead
preloads two jobs. Neither guest authenticates clients or persists balances.

The following `resident` commands, protocol, proofs and ELF witness apply
only to this fixed service, not to the Linux application supervisor above.

## Reproduce

Run unprivileged in a trusted Linux x86-64 checkout with pinned `./form` and
Lean/Lake, Bash, GNU binutils and coreutils, cc, glibc, Python 3.11+ with SQLite and
ctypes, `prlimit` and `qemu-system-x86_64` with firmware and TCG. Allow
procfs, pidfds, sealed memfds, subreaping, executable JIT memory and private
executable scratch.

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/kernel/build.sh
```

[The build](../scripts/kernel/build.sh) links the C controller and boot/trap
assembly with four [Form objects](../scripts/kernel/objects.py): Ready (the
selector), Invoke, Dispatch and Reset. Each must pass its Form `@image` row
claim and match the entire independent Lean ELF object. Lean checks the
[emitted ISA contracts](../FormLang/Architecture/KernelArtifact.lean) under
their preconditions. [Porting](../scripts/PortCode.form) the Ready, Invoke
and Reset statement witnesses is a separate comparison, not a source of
linker inputs or a proof of x86 lowering.

The build checks `.lake/serverless/resident.elf` against the
[exact witness](../FormLang/Architecture/ServiceResidentWitnessElf.lean)
and builds `.lake/build/bin/residentCheck` for streaming prediction.
Expect 105,928 ELF bytes, SHA-256
`17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657`.
Never regenerate a witness to make a mismatch pass. The [audit](../scripts/kernel/Audit.lean)
rejects `FormLang.Sys.Core` in the resident proof imports and checks declared
families, including private helpers, for missing/stale modules and axioms
outside `propext`, `Classical.choice` and `Quot.sound`.

Run shared gates sequentially. `scripts/check-service-proofs.sh` checks
proofs without booting. `scripts/check-resident.sh` rebuilds and tests the
machine, accounts, sockets, package and optical media. The wider
`scripts/check-serverless.sh` includes it. `scripts/check-kvm.sh` requires
KVM with no fallback. [Package and media](#package-and-media) checks exclude
[calibration](#measure). None installs a service or authorizes a release.

## Try two disposable accounts

Use fresh scratch accounts. These databases and anchors share a filesystem
so **the example cannot prevent rollback of both stores**. Four batches
share a guest. A new guest then recovers one account. Never reinitialize real
state to resolve a mismatch.

```bash
(
set -euo pipefail
umask 077
private=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/resident.XXXXXXXX")
export FORM_ANCHOR_ROOT="$private/anchors"
mkdir -m 700 "$FORM_ANCHOR_ROOT" "$private/accounts"
for slot in 0 1; do
  python3 -B scripts/serverless/ingress.py "$private/accounts/$slot.db" --init-fuel 32
done
python3 -B scripts/kernel/service.py "$private/accounts/0.db" "$private/accounts/1.db" <<'JSON'
[{"epoch":0,"input":41,"program":"01"},{"epoch":0,"input":0,"program":"02"}]
[{"epoch":0,"input":41,"program":"01"},{"epoch":1,"cancel":true}]
[{"epoch":1,"input":7,"program":"ff0102"},null]
[{"epoch":2,"bitset":"101001"},{"epoch":2,"hamming":["ab55","a0ff"]}]
JSON
python3 -B scripts/kernel/service.py "$private/accounts/0.db" <<'JSON'
[{"epoch":1,"input":7,"program":"ff0102"}]
[{"epoch":3,"input":255,"program":"01"}]
JSON
printf 'Demo state only: %s\n' "$private"
)
```

| Batch | Slot 0 | Slot 1 |
| --- | --- | --- |
| First boot, 1 | result 42 | result 255 |
| 2 | rejected (spent epoch) | cancelled |
| 3 | invalid, all three bytes charged | no submission |
| 4 | result 3 | result 7 |
| Restart, 1 | rejected (spent epoch) | not opened |
| 2 | result 0 | not opened |

Final epoch/fuel pairs: `4/21` and `3/15`.

## Requests and admission

- **Trusted CLI:** [service.py](../scripts/kernel/service.py) takes one
  database path per slot, selected by the supervisor. Each line is an ASCII
  JSON array in slot order, ≤16384 bytes including LF. `null` skips a slot.
  EOF drains. Each process loads durable balances, not a VM checkpoint.
- **Client socket:** [serve.py](../scripts/kernel/serve.py) takes a private
  account root and authorized UIDs. Supply an exclusive, prebound Linux
  `AF_UNIX/SOCK_SEQPACKET` listener on fd 0 with access controls and bounded
  backlog. The connecting credential selects `UID.db`. Require stable UIDs,
  protected paths, one writer and no delegation of connected sockets. Send
  one ASCII JSON record ≤1024 bytes. Keep the write side open for one
  best-effort reply. A second record or EOF observed before submission
  rejects. Later abandonment does not interrupt a shared batch.
- **Backpressure:** at most 32 accepted clients, `floor(32 / account count)`
  per UID and one ready request per slot per turn. The 2 s selection deadline
  is checked between batches. SIGTERM, SIGINT or 50 minutes ends admission,
  finishes the active batch and drops the queue. Guardian lease: one hour.
- **Commands:** use the exact unused epoch starting at zero. No increment
  beyond `2^64 - 1`. Supply an unsigned byte `input` and 0–256 hex-encoded
  `program` bytes. `00` does nothing, `01` increments and `02` decrements
  modulo 256. Other opcodes stop with `invalid`. `cancel` spends an unused
  epoch. It does not interrupt a running job. [Translation](../scripts/serverless/endpoint.py)
  also accepts `bitset` (0–255 bits) and `hamming` (two equal-length hex
  strings, ≤31 bytes each) at one guest operation per bit.

### Charge before service

Keep `FORM_ANCHOR_ROOT` on independently protected, durable, nonrollback
storage **outside account restores**. Keep identity, lock files and paths
stable. Each grant consumes one epoch, a rate token and the full program
length in fuel, even for invalid opcodes. Cancellation and empty programs
consume zero fuel. Malformed requests, stale epochs, insufficient balances
and failed rate checks do not buy service.

The supervisor locks lanes for the session. For each grant it publishes
[old/new anchors](../scripts/serverless/anchor.py), commits SQLite, then
settles and syncs the new anchor. Before sending even the mask it checks
retained bytes, predictions and reread settled accounts at the stored rate
high-water mark. The [rate bound](../FormLang/Sys/KResidentRate.lean) is
`8 + floor(d / 10^9)` grants per settled owner slice if **all** later charged
samples are within `d` ns above the first. Endpoints alone do not suffice.
Clock rollback does not mint tokens.

**A batch is not atomic across owners.** A crash can charge some without
replying to any. An uncertain result ends the session. Recovery accepts
only an authorized snapshot matching identity, balance and rate. Otherwise
restore the matching database offline. Loss of a reply is not a refund or
permission to replay. Trust local locks, durable publication, clock, digest
comparisons and independent anchors.

## Guest protocol and proof scope

Start with [the machine driver](../scripts/kernel/machine.py),
[online model](../FormLang/Architecture/ServiceResidentOnline.lean) and
[boot and service contract](../FormLang/Architecture/ServiceResident.lean).
The following results concern this image and its modeled interfaces.

1. The guest emits `FORM16` and LF. The host supplies a nonzero u64 nonce,
   nonzero u16 account mask and u64 epoch/fuel pairs in ascending slot order,
   all little-endian. READY echoes the nonce. Each batch carries a u16 mask
   and, for each selected owner, a u16 length then ≤268 bytes. Zero mask
   requests DONE. An accepted admission is distinct from mere packet parsing.
2. [The private predictor](../scripts/kernel/Predict.lean) checks a framed
   header and account book, then each proposed batch, retained copy and
   settlement. Private messages use u16 byte lengths. The [book](../FormLang/Sys/KResidentReviewRows.lean)
   adds a presence bit in a byte and, when present, u64 biased timestamp and
   credit per owner. Provisional predictions do not authorize transmission.
   The normal driver requires confirmed debits. No evidence goes on the wire.
3. A cyclic sweep serves each submitted slot in that batch. The host checks
   every 35-byte reply (nonce, sequence, owner, tag, value, epoch, fuel) and
   echoes its first 17 bytes as ACK. NEXT and DONE carry the cumulative count.
   Shutdown requires EOF and clean exit. [Sanitization](../FormLang/Architecture/ServiceResidentAt.lean)
   covers the selected packet, worker arena and staging before ACK. All rows
   are empty before the next batch. It does not cover physical remnants.
4. [Raw input](../FormLang/Architecture/ServiceResidentRaw.lean) permits
   online, waiting, rejected and stopped receipts for `16 × horizon < 2^64`.
   A line error wins over ready. A million misses on a bounded byte refuses.
   Waiting for the first mask byte may last indefinitely. A wake requires
   IRQ delivery and does not promise arrival. Neither waiting nor an online
   cut means cleanup ran.

### Charges from received bytes

[Charge.execute](../FormLang/Architecture/ServiceResidentCharge.lean)
uses only transferred bytes. An incomplete batch adds nothing. A complete
one issues its first decision. Each good ACK permits the next. Even failure
on the first reply byte counts the current decision. [A wrong or partial ACK](../FormLang/Architecture/ServiceResidentAbort.lean)
leaves earlier and current replies, not later replies or NEXT. A missing
NEXT does not undo a batch. These are guest decisions, not durable records.

[Grant.verify](../FormLang/Architecture/ServiceResidentReviewPlan.lean)
derives paid histories from accepted private evidence. For matching plan
bytes [Grant.execute_checked](../FormLang/Architecture/ServiceResidentReview.lean)
gives an issued prefix per owner. At completed stop all 16 epoch/fuel rows
match the checked book before erasure. [Restart](../FormLang/Architecture/ServiceResidentRestart.lean)
tracks a supplied principal across slot changes. Gaps can contain abandoned
payments: before settlement either authorized endpoint may recover, after
settlement only the successor. [Reuse](../FormLang/Architecture/ServiceResidentReuse.lean)
threads actual wiped RAM through completed visits with ready status `0x21`
and faithful reads. These checks cannot authenticate assignments, prevent
history forks or guarantee exactly-once delivery.

## From boot to a reply

Counts below are **projected instructions**, not cycles. Read each bound
from its stated starting point. The windows overlap.

- [First dispatch](../FormLang/Architecture/ServiceResidentRelay.lean)
  follows one schedule from the controller CALL, including ring setup,
  greeting, enrollment, first mask and packet intake, to cleanup OUT or the
  first scheduler probe. It can instead block or have unbounded prefixes.
  [Enrollment](../FormLang/Architecture/ServiceResidentEnrollLatency.lean)
  with `N` accounts and `j` status reads costs `1720 + 8j + 106N`, minimum
  `1960 + 234N`. An always-ready [first STOP](../FormLang/Architecture/ServiceResidentDoneFast.lean)
  through cleanup costs `22701 + 234N`. [Interrupted intake](../FormLang/Architecture/ServiceResidentDecline.lean)
  keeps earlier publications and the failed row's received prefix with
  zero tag. The failure branch takes 20532 more steps through OUT.
- [Selection](../FormLang/Architecture/ServiceResidentGate.lean) from cursor
  15 to first owner `i` takes `56 + 16i` including RET and guard but not
  CALL. The guard clears only the selected ready flag on step 17.
  [Packet checks](../FormLang/Architecture/ServiceResidentPacket.lean) take
  15, 24 or 27 steps on scheduled frames. [Admission](../FormLang/Architecture/ServiceResidentIssue.lean)
  tracks the actual occurrence even for repeated owners. From guard entry
  to decision takes 34–127 steps. On payment the selected epoch advances one
  instruction before fuel changes. No other account changes.
- [Transfer](../FormLang/Architecture/ServiceResidentTransfer.lean) skips
  staging for refusal or cancellation. Payment takes 127 through debit then
  12 more for empty code or `13 + 5n` for `n > 0` bytes. It uses the reached
  RAM, not a fresh guest. [Reset](../FormLang/Architecture/ServiceResidentReclaim.lean)
  from `0x11e713` through readback takes 4126 steps. Word `i` clears on tick
  `20 + 11i`, all 256 by 2825. A separate [dirty readback](../FormLang/Architecture/ServiceResidentReclaimFailure.lean)
  at first bad index `i` refuses in `5i + 4`. That is not a reachable fault
  on the certified path.

### Live answer and packed slot clearing

[Dispatch.answered](../FormLang/Architecture/ServiceResidentAnswer.lean)
uses those same admissions. At `0x11ea01`, `(0,0)` encodes invalid in six
steps and `(1,v)` with `v < 256` a result in nine. Malformed pairs instead
reach `0x11e77c` in four or six without changing RAM. The bypass paths start
at the clear loop. From `0x11e80a`, [offset 0 clears](../FormLang/Architecture/ServiceResidentAnswerTiming.lean)
at tick 2 and offsets `1 + 2i`, `2 + 2i` at `6 + 5i`, `8 + 5i` for `i < 135`.
The 271-byte slot is clean by tick 678, not earlier if the last byte was
dirty. Every prefix preserves neighboring slots across shared words, staging,
accounts and nonce. Sequence changes only at tick 681 modulo 2^64.
The [35-byte reply and 17-byte ticket](../FormLang/Architecture/ServiceResidentAnswerAtWire.lean)
are ready at `0x11e848`.

### Sending the 35-byte reply

Given startup and an approved nonempty dispatch whose relay reached the
scheduler CALL, [Dispatch.transmitted](../FormLang/Architecture/ServiceResidentTransmit.lean)
pairs each issued CPU with its [chronological slot](../FormLang/Architecture/ServiceResidentTransmitIndex.lean),
not just its owner. This works for repeat owners. Both UART ports come from
the preceding trace. From `0x11e848` the code sends nonce, sequence, owner,
tag, value, post-epoch and fuel in order, with little-endian words.

For any status stream, the [first exit](../FormLang/Architecture/ServiceResidentTransmitOutcome.lean)
reaches ACK setup at `0x11ea31` with all 35 bytes, or the failure epilogue
at `0x11e77c` with a strict prefix. [Success costs](../FormLang/Architecture/ServiceResidentTransmitLimits.lean)
`8 × status reads + 209` projected steps (489–280000209); failure costs
8–280000205. A first-poll error beats ready in 8 steps. A million quiet
polls on the first byte take 8000003. Neither needs a fairness assumption.
Every [cut](../FormLang/Architecture/ServiceResidentTransmitReplay.lean) resumes with
exactly the remaining steps. Replay needs only the statuses already read.
[Memory, sanitized slots, accounts and the ticket](../FormLang/Architecture/ServiceResidentTransmitSent.lean)
are preserved throughout. [Controls](../scripts/kernel/Check.lean) cover owners
0 and 15, resumption, port changes and faults.

### Checking the 17-byte ACK

[Dispatch.acknowledged](../FormLang/Architecture/ServiceResidentEcho.lean)
starts each ACK on the CPU reached by the corresponding send. It uses the
same status cursor and the receive tape offered at launch. The
[intervals](../FormLang/Architecture/ServiceResidentEchoSeparate.lean) for
different occurrences do not overlap, even when an owner repeats. The
reader compares the eight-byte nonce, eight-byte sequence and one-byte
owner in order. A short read or the [first mismatched field](../FormLang/Architecture/ServiceResidentEchoCases.lean)
ends the attempt at `0x11e77c` without clearing the owner bit.

On success the [penultimate instruction](../FormLang/Architecture/ServiceResidentEchoVisibility.lean)
clears the bit. The final branch goes to `0x11e541` if another owner remains,
otherwise to `0x11eb05`. [Every prefix](../FormLang/Architecture/ServiceResidentEchoAlternative.lean)
preserves the sanitized slots, accounts and bytes already sent. Replaying
[the reply and an ACK prefix](../FormLang/Architecture/ServiceResidentEchoDuplex.lean)
requires agreement only on the statuses and data already consumed.
These are per-occurrence instruction paths, not proof of physical delivery
or continuous execution of the controller between occurrences.

[Success](../FormLang/Architecture/ServiceResidentEchoClock.lean) costs
`8 × polls + 148 + 3 × delayed helper bytes` (284–136000175 instructions).
At most nine bytes use the helper. [Refusal](../FormLang/Architecture/ServiceResidentEchoReject.lean)
costs 9–136000169. A first-poll line error costs 9; silence on the first
byte costs 8000004. [Both extremes](../FormLang/Architecture/ServiceResidentEchoSharp.lean)
have symbolic execution witnesses, including a wrong last byte after
17 million polls.

### A reply through release or cleanup

[Dispatch.dialogue](../FormLang/Architecture/ServiceResidentRefusal.lean)
uses the same issued schedule. For [each occurrence](../FormLang/Architecture/ServiceResidentRefusalSeries.lean),
start at its published CPU, status and receive cursors, and prior output.
The [runner](../FormLang/Architecture/ServiceResidentRefusalRun.lean) counts
one instruction at a time, with no extra step between TX and ACK.
[Release](../FormLang/Architecture/ServiceResidentRefusalMatch.lean) occurs
exactly when the send completes and the reader consumes a matching ticket
on that same status stream. This is a byte comparison, not authentication.

Either failure takes two instructions starting at `0x11e77c`, nine through RET,
then 20,523 through the [mapped wipe and failure OUT](../FormLang/Architecture/ServiceResidentRefusalEnd.lean).
The return preserves the RAM at the failure, not a reset copy. At
[any cut](../FormLang/Architecture/ServiceResidentRefusalPrefix.lean),
replay needs only the consumed status and receive intervals. The original
suffix resumes on the same state. At most 52 million statuses and 17 input
bytes have been read, and the new output is a prefix of the 35-byte reply.
During cleanup the [frozen RET state](../FormLang/Architecture/ServiceResidentRefusalView.lean)
is the input to the wipe. The store history gives the **current** RAM;
all 10,243 clears precede the first probe.

| From reply entry | Minimum projected instructions | Maximum |
| --- | ---: | ---: |
| ACK and release | 773 | 416,000,384 |
| Refusal through OUT | 20,542 | 416,020,912 |

The [bounds](../FormLang/Architecture/ServiceResidentRefusalClock.lean) need
no fairness assumption. A [first line error](../FormLang/Architecture/ServiceResidentRefusalMinimum.lean)
attains the refusal minimum; first-byte silence costs 8,020,537.
[Both maxima](../FormLang/Architecture/ServiceResidentRefusalSharp.lean)
use one status stream with every byte ready on its millionth poll. A wrong
last owner byte triggers the longer cleanup path. These are local input
choices after publication, not boot reachability or wall-clock bounds.

### Selecting again from the acknowledged CPU

[Dispatch.successors](../FormLang/Architecture/ServiceResidentAdvance.lean)
pairs every issued reply with its next scheduler call **within that batch**.
[Look up by position](../FormLang/Architecture/ServiceResidentAdvanceAligned.lean),
not by owner: the same owner can appear in later batches. The
[clock](../FormLang/Architecture/ServiceResidentAdvanceClock.lean) starts at
publication. The final ACK branch enters selection without an extra tick;
a failed send or ACK instead takes the return and wipe above.

The [caller](../FormLang/Architecture/ServiceResidentAdvanceRun.lean) checks
the 175 linked selector bytes at CALL, applies the scheduler's explicit
cache and translation preparation, and takes the RET address from the
stack. The [leaf proof](../FormLang/Architecture/ServiceResidentAdvanceLeaf.lean)
confines writes to six save cells and the ring cursor.

* With another request pending, [the next owner](../FormLang/Architecture/ServiceResidentAdvancePosition.lean)
  lies 1–15 probes ahead modulo 16. Its flag stays set until the last
  guard instruction. Reaching `0x11e5ad` costs `43 + 16 × probes` steps
  after ACK. [Admission](../FormLang/Architecture/ServiceResidentAdvanceNext.lean)
  can resume from that CPU using the live accounts.
* A [drained batch](../FormLang/Architecture/ServiceResidentAdvanceDrained.lean)
  takes 16 probes and 286 steps, preserving the cursor. At `0x11eb26`
  the payload is `NEXT` followed by the eight-byte little-endian sequence.
  The clock stops before sending it.

[Every cut](../FormLang/Architecture/ServiceResidentAdvancePrefix.lean)
resumes with exactly the remaining steps. Selection preserves the wire
cursors, output, cleared slot and account words. Replay needs only the
input consumed so far. The [bounds](../FormLang/Architecture/ServiceResidentAdvanceBounds.lean)
from publication are 832–416,000,667 steps to another guard or
1,059–416,000,670 to the NEXT writer. These are per-occurrence projected
instructions, not elapsed time or a continuous session trace. The selector
and guard overlap existing control charges; do not add them twice.

### Sending NEXT after the last acknowledgment

[Dispatch.notified](../FormLang/Architecture/ServiceResidentNotify.lean)
uses the same schedule for the reply, ACK and any NEXT. The
[indexed row](../FormLang/Architecture/ServiceResidentNotifySeries.lean)
keeps the original probe, receipt and successor. With work pending, the
[extended clock](../FormLang/Architecture/ServiceResidentNotifyClock.lean)
still ends at the next guard. When the selector finds no work, this clock
continues from its returned CPU without another tick or a fresh tape.

On the [approved path](../FormLang/Architecture/ServiceResidentNotifyScheduled.lean)
the writer loads the four linked marker bytes and the live eight-byte
sequence, then reaches the mask reader at `0x11e428`. It preserves the
receive cursor. A failed write keeps the emitted prefix, jumps directly
to the nine-step epilogue and takes the 20,523-step
[refusal wipe](../FormLang/Architecture/ServiceResidentNotifyErase.lean).
[Every prefix](../FormLang/Architecture/ServiceResidentNotifyAll.lean)
resumes with its exact remaining budget. Replay requires agreement only
on consumed samples. During the wipe the CPU view is the frozen input;
the ordered store history describes the changing RAM.

[From publication](../FormLang/Architecture/ServiceResidentNotifyBounds.lean),
a drained success takes 1,232–512,000,747 projected instructions.
The [longest refusal](../FormLang/Architecture/ServiceResidentNotifyMaximum.lean)
takes 512,021,272, including cleanup: the last NEXT byte times out after
11 were emitted. These local extrema preserve earlier tape history. They
are not hardware timings or a proof of one continuous run across batches.

### Reading the next mask and closing a session

[Dispatch.renewed](../FormLang/Architecture/ServiceResidentRenew.lean)
indexes the replies and their returned CPUs on one approved schedule.
After a complete NEXT, the projection reads the next mask from the same
input cursor. A permitted nonzero mask reaches the
[search loop](../FormLang/Architecture/ServiceResidentRenewSearch.lean)
with the live account bank, scheduler cursor and clean staging area.
Authorization here is relative to the live allowed mask. This result
stops at search, before intake of the next batch.

On the [last indexed reply](../FormLang/Architecture/ServiceResidentRenewSession.lean),
the approved suffix contains STOP and a 12-byte DONE with the total
number of entries, even when owners repeat. The projected terminal state
exists **if and only if** the idle reader gets a wake for each quiet
low-byte poll. At that state the input, output and final status cursor
match the original schedule, and the successful wipe has reached OUT.
From this publication through OUT, [the minimum](../FormLang/Architecture/ServiceResidentRenewCharge.lean)
is 21,973 instructions, exactly when there are 78 status reads. With `p`
reads, successful shutdown costs at most `8p + 21383` instructions.
A projected wake does not bound physical interrupt latency.

[Every defined prefix](../FormLang/Architecture/ServiceResidentRenewPrefix.lean)
on arbitrary tapes has a replayable view, including a missing wake or
indefinite silence. Neither case implies cleanup. A terminal refusal or
success has [erased RAM and registers](../FormLang/Architecture/ServiceResidentRenewErase.lean)
within the cleanup scope below. These are results from each publication,
not a continuous execution from boot across multiple batches.

### Which owners may start another batch?

[Dispatch.permitted](../FormLang/Architecture/ServiceResidentPermit.lean)
tracks the header's enabled mask through every indexed service, including
repeated owners. The same value reaches R15 after ACK and NEXT. This
checks permissions relative to the loaded header; it does not establish
who supplied it.

Starting at a drained publication, [packet search](../FormLang/Architecture/ServiceResidentPermitSearch.lean)
is reachable exactly when the response, ACK and NEXT complete, both mask
bytes are read with the required wakes, and the requested set is a
nonempty subset of the enabled owners. The two bytes come immediately
after that ACK. One unapproved bit excludes search at every clock, even
when other requested bits are allowed. If both bytes arrive, that
[refusal](../FormLang/Architecture/ServiceResidentPermitFail.lean)
costs nine more instructions than the accepting mask path and 20,523
for cleanup. The approved [last row](../FormLang/Architecture/ServiceResidentPermitClosing.lean)
requests zero, so it cannot start another batch.

The [earliest search](../FormLang/Architecture/ServiceResidentPermitPrice.lean)
is 1,268 projected instructions from publication, exactly at 66 status
reads. It retains the [registers](../FormLang/Architecture/ServiceResidentPermitRegisters.lean),
[account bank and cursors](../FormLang/Architecture/ServiceResidentPermitState.lean)
needed for intake. This is not a physical latency bound.

### Refilling the next batch without a reset

For a drained [dispatch occurrence](../FormLang/Architecture/ServiceResidentRefill.lean),
the live publication clock now continues to the next scheduler CALL or
through teardown. [Reaching the CALL](../FormLang/Architecture/ServiceResidentRefillOffer.lean)
is equivalent to finishing NEXT, reading an authorized nonzero mask and
accepting its packet frames at the original tape offsets. STOP cannot
enter the packet reader. The [first selection](../FormLang/Architecture/ServiceResidentRefillPick.lean)
starts after the last served owner and wraps within 16 probes. The bank,
sequence, timer and scheduler position come from the returned CPU, not a
new installation. Framing alone does not guarantee that a request will
be funded or that its successor sequence will fit.

[Every defined cut](../FormLang/Architecture/ServiceResidentRefillPrefix.lean)
can be replayed on tapes that agree only over the consumed intervals.
Intake may overwrite previous packet slots; it keeps the execution stage
clear and the accounts intact. A scrub snapshot denotes its frozen input,
with ordered stores describing the live RAM. On the packet side of the
permission check, at most 4,320 data bytes and 4,320,000,000 status samples
are read. [Within 34,560,090,532 projected instructions](../FormLang/Architecture/ServiceResidentRefillBound.lean)
the reader reaches the CALL or finishes failure cleanup. That bound starts
**after** the mask check, not at publication: the low byte may still wait
forever. From publication, a successful CALL takes at least [1,421 steps](../FormLang/Architecture/ServiceResidentRefillTime.lean).
These are fixed 64-bit projection results, not hardware times or a proof
of continuous execution across arbitrary batches.

### Selecting from a refilled batch

[Repeat.atIndex](../FormLang/Architecture/ServiceResidentRepeat.lean) starts
at the reply publication that drained a scheduled round. On the same clock,
[the next admission decision](../FormLang/Architecture/ServiceResidentRepeatService.lean)
is reachable exactly when the stream completes NEXT, supplies an allowed
nonzero mask and its frames, and the next sequence number fits. This is a
decision, **not** a promise to run the guest: malformed, canceled and
unfunded requests can all end here. The low mask byte can still wait
forever, or stop making progress for lack of a wake.

From the returned CALL state, selection takes `40 + 16 × probes` steps with
1–16 probes. The two argument loads and CALL are already paid for. With
sequence space, [selection and admission](../FormLang/Architecture/ServiceResidentRepeatSpan.lean)
take 73–406 steps in total. At the maximum count the compare refuses
before admission. The extra 20,536 steps after selection include the
compare, failure edge, return and 20,523-step mapped wipe through failure
OUT. [Each defined prefix](../FormLang/Architecture/ServiceResidentRepeatCuts.lean)
protects the other accounts and can be replayed using only consumed input.
After CALL, the remaining projected steps need no further device inputs.
During cleanup the snapshot is the input to the wipe, not its current RAM.

The separate [batch replay](../FormLang/Architecture/ServiceResidentRepeatReplay.lean)
settles [exactly](../FormLang/Architecture/ServiceResidentRepeatVolume.lean)
`min(submitted, 2^64 − 1 − count)` entries in cyclic order. It charges no
service for an unrepresentable entry. This uses the controller's modeled
publication and completion between slots. It does not put all those slots,
subsequent guest runs or replies on the joined clock. The proof is about
the fixed 64-bit projection, not C reachability, hardware timing or
physical cache isolation.

### Publishing after the refill

[Resume.atIndex](../FormLang/Architecture/ServiceResidentResume.lean) uses
the boot and intake that produced the original dispatch. At a round-ending
reply it classifies every subsequent tape: early return and wipe, a new
reply attempt, or an unbounded or blocked first-mask wait. The new attempt
requires exactly the same successful refill and available sequence number
as the decision above. It does **not** require a successful ACK or enough
sequence numbers to finish the new batch.

[Controller execution](../FormLang/Architecture/ServiceResidentResumeDelivery.lean)
continues from the selected CPU. A refusal or cancellation goes straight
to the 681-step writer. A paid call stops at guest entry. Only a matching
[invocation and return](../FormLang/Architecture/ServiceResidentResumeJump.lean)
connect it to the second segment. This uses the projected guest charge
`steps + 3`, the reset entry view and the caller's raw table view after
4126 reset steps. The guest is not a single controller tick. The proof
checks the [first segment](../FormLang/Architecture/ServiceResidentResumePrefix.lean),
[return segment](../FormLang/Architecture/ServiceResidentResumeObserve.lean) and
[wire prefixes](../FormLang/Architecture/ServiceResidentResumeWireCut.lean)
separately, including word-by-word clearing and preservation of other accounts.

From the refill CALL target through [publication](../FormLang/Architecture/ServiceResidentResumePrice.lean)
the reference cost is 754–30913. A bypass costs at most 1086 and a paid
call at least 4994. Including the [wire attempt](../FormLang/Architecture/ServiceResidentResumeAccount.lean)
it is 1527–416051825, at most 416031297 on a good ACK. These bounds exclude
the preceding mask wait and intake. A [good ACK](../FormLang/Architecture/ServiceResidentResumeAck.lean)
requires the actual reply and ACK polls and matching bytes at the retained
cursor. It preserves the timer credit, settled accounts and pending tail.
Otherwise [failure OUT](../FormLang/Architecture/ServiceResidentResumeOutcome.lean)
follows cleanup. The tests use synthetic guest-entry and return inputs;
neither they nor these projected costs establish C reachability, physical
memory isolation or a deadline in seconds.

### Running the rest of a refilled batch

[Circulate.atIndex](../FormLang/Architecture/ServiceResidentCirculate.lean)
starts with the same boot and dispatch evidence as Resume. Once the live
mask and packet reads reach CALL, [batch](../FormLang/Architecture/ServiceResidentCirculateBatch.lean)
covers every scheduled reply until the first refusal, sequence exhaustion
or the entry to the NEXT writer. It needs neither a successful ACK nor
enough sequence numbers for the whole batch. Only a successful ACK
[passes the CPU, bank and cursors](../FormLang/Architecture/ServiceResidentCirculateLink.lean)
to another selection. No register or account table is reinstalled.

[Reaching NEXT](../FormLang/Architecture/ServiceResidentCirculateComplete.lean)
is equivalent to all of the following: the count plus the submitted
length fits in 64 bits, the reply and ACK polls succeed, and the 17 ACK
bytes for each entry match at the actual read cursor. The check says
nothing about unread bytes or who sent them. A failed exchange retains
the [published debit](../FormLang/Architecture/ServiceResidentCirculateDebit.lean);
a failed sequence comparison produces no new reply or debit. Both failures
lead to a scrubbed error OUT. The [per-owner result](../FormLang/Architecture/ServiceResidentCirculateIsolate.lean)
compares responses and balances at arbitrary publication prefixes given
equal starting credit and equal frames for that owner. It does not hide
the global sequence, schedule, timing or traffic.

[Every bill cut](../FormLang/Architecture/ServiceResidentCirculateAll.lean)
identifies the relevant selector, admission, service, response, wire or
terminal interval. Guest units are offsets within a certified reference
invocation. During teardown the view retains the scrub input; the store
trace describes the changing RAM. With `N` published rows, the
[projected charge](../FormLang/Architecture/ServiceResidentCirculatePrice.lean)
from CALL is at most `416031300 * N + 20835`. This counts at most one
terminal allowance. Including packet intake, the [16-slot bound](../FormLang/Architecture/ServiceResidentCirculateBudget.lean)
is 41,216,552,090. Neither bound includes the preceding mask wait or the
NEXT writer. The linked two-owner test continues from slot 15 to slot 0
and checks publication, clearing, matching and mismatched ACKs, a changed
instruction and the final selector miss. These are checks of the fixed
64-bit projection, not a hardware deadline or a C reachability result.

### Reusing the same resident across batches

[Roundtrip.atIndex](../FormLang/Architecture/ServiceResidentRoundtrip.lean)
starts at a drained occurrence of the dispatch above. If its exchange
fails, the machine takes the scrubbed error exit. Otherwise the returned
selector CPU enters NEXT. The continuation may use arbitrary inputs at the
absolute offsets of that publication. Once chosen, the status, data and
interrupt streams are shared across [every turn](../FormLang/Architecture/ServiceResidentRoundtripTurn.lean).
A turn sends NEXT, reads the new mask, and either stops, waits, or reads
packets and runs the next batch. Only another successful drain can start
another turn. No header, account, counter or CPU is reinstalled.

[One history](../FormLang/Architecture/ServiceResidentRoundtripHistory.lean)
covers all published rows, including a final failed exchange. Reconstructing
a bank at a batch boundary requires equality only on the 16 addressable slots.
[Fuel and epochs](../FormLang/Architecture/ServiceResidentRoundtripAccount.lean)
are checked against actual RAM at the two live endpoints. On every publication
prefix, [owner isolation](../FormLang/Architecture/ServiceResidentRoundtripIsolate.lean)
compares responses and balances for equal initial credit and equal frames
of that owner. It does not hide traffic, authenticate the caller, or protect
against rollback of this volatile state. On success the [output](../FormLang/Architecture/ServiceResidentRoundtripTraffic.lean)
ends in DONE with the cumulative serial, not the initial batch length.

The [finite horizon](../FormLang/Architecture/ServiceResidentRoundtripHorizon.lean)
follows from strict serial growth. From count `n`, at most `2^64 - n` turns
are possible including a final attempt. This is not a time bound: permanent
silence and a [missing wake](../FormLang/Architecture/ServiceResidentRoundtripIdle.lean)
are distinct non-exit cases. Each turn charges at most 41,312,552,167
projected units **outside** the variable mask and DONE clock. The
[cut theorem](../FormLang/Architecture/ServiceResidentRoundtripCut.lean)
locates each billed offset; guest units remain reference charges. The
linked regression continues the two-owner trace through NEXT, then checks
both STOP through RET and another packet CALL from the same reader, along
with a changed-opcode control. These are fixed 64-bit projection results,
not hardware timing, real-device erasure or C reachability guarantees.

### From the first byte to the last publication

[Bootstrap.execute](../FormLang/Architecture/ServiceResidentBootstrap.lean)
starts with the armed boot witness instead of an approved dispatch. The
initial pulse machine may wait indefinitely, park on a missing wake, or
reach a first stopping point. At that point it has either issued OUT with
[cleared CPU and RAM](../FormLang/Architecture/ServiceResidentBootstrapRelease.lean)
or reached the first scheduler CALL. The latter supplies the actual CPU,
stack, exterior overlay and absolute I/O cursors to the entire session.
The [consumed bytes](../FormLang/Architecture/ServiceResidentBootstrapInput.lean)
are precisely the header and first batch. Parsing this prefix does not
depend on later data and does not authenticate its sender.

The initial selector starts at cursor 15 with serial zero. For each
[publication position](../FormLang/Architecture/ServiceResidentBootstrapLocated.lean),
the selector input and the selected CPU hold the 16 balances obtained by
replaying **all** preceding entries from the header. A publication with a
failed ACK counts; an exhausted serial check does not. The same history
establishes [per-owner isolation](../FormLang/Architecture/ServiceResidentBootstrapIsolate.lean)
at every publication prefix, not secrecy of timing or wire traffic. On a
successful stop the [transcript](../FormLang/Architecture/ServiceResidentBootstrapTranscript.lean)
includes the banner, nonce, replies, NEXT messages and final cumulative DONE.

[Every billed offset](../FormLang/Architecture/ServiceResidentBootstrapCut.lean)
is covered without paying for the initial CALL twice. The
[bound](../FormLang/Architecture/ServiceResidentBootstrapBudget.lean) is
43,504,555,506 units plus 41,312,552,167 per later turn, **plus** the
initial mask and subsequent mask/stop costs. There are fewer than `2^64`
later turns; this does not bound the wait for a mask byte. Guest work is
charged at reference cost. Interleaved exterior pulses are modeled through
the initial CALL, not throughout later service. The ELF regression follows
a mixed pulse trace through that CALL, an owner-0 bypass, publication and
ACK with unchanged balances and owner 15 still pending. Separate fixtures
exercise subsequent batches and STOP. These are fixed 64-bit projection
checks, not hardware or C reachability claims.

### When does the resident reach OUT?

[Responsive.execute](../FormLang/Architecture/ServiceResidentResponsive.lean)
adds a conditional progress result to the unconditional classification.
It needs two properties of the status and interrupt tapes:

- Starting at every status offset, a sample eventually indicates RX data
  or a line error. There is no fixed limit on this delay.
- At each clean RX miss the interrupt supply offers enabled vector 32.
  No offer is required at other offsets.

A line error counts as a response, **not** a successful request. The
[first boundary](../FormLang/Architecture/ServiceResidentResponsiveStart.lean)
is finite. Every [executed pulse prefix](../FormLang/Architecture/ServiceResidentResponsiveTail.lean)
can continue from its live CPU with the remaining CPU ticks and any ordered
exterior events in that suffix. Both early failure and later service reach
[OUT with cleared RAM, flags and registers](../FormLang/Architecture/ServiceResidentResponsiveExit.lean)
as specified by the fixed projection. This is not a promise that an
external scheduler will provide those ticks.

If at most `C` successive status samples are clean RX misses, put
`P = 8*C + 8,000,035`. With `m` later turns, [the full service charge](../FormLang/Architecture/ServiceResidentResponsiveLedger.lean)
is at most `43,504,555,506 + 41,312,552,167*m + (m+1)*P + 96,000,085`.
Only the last turn can pay for DONE. Substituting `2^64-1` for `m` also
covers early exits. These are projected units, not elapsed hardware time.

[Counterexamples](../FormLang/Architecture/ServiceResidentResponsiveMissing.lean)
show why both conditions matter: even one clean miss can park without a
wake, and IRQ offers cannot fix permanent UART silence. Even responsive
inputs admit [arbitrarily long finite waits](../FormLang/Architecture/ServiceResidentResponsiveNoDeadline.lean).
The linked fixture tests two clean misses, selection at step 56, a line
error returning at 35, and a missing, disabled or wrong-vector second
wake blocking at step 19, all relative to entry into the mask reader.

### Which reviewed job paid for an actual publication?

[Conform.execute](../FormLang/Architecture/ServiceResidentConform.lean)
checks a private starting snapshot and an approved exchange schedule.
The resulting forecast is fixed **before** choosing the device tapes and
controller inputs. For a run that reaches the first scheduler CALL,
[compare](../FormLang/Architecture/ServiceResidentConformCheck.lean)
the forecast input with the actual receive data up to the smaller of the
forecast length and the absolute RX cursor. Status polls do not advance
that cursor. A failed comparison has a [first differing byte](../FormLang/Architecture/ServiceResidentConformMismatch.lean).
A passing comparison makes no assertion about unread bytes.

The [report](../FormLang/Architecture/ServiceResidentConformReport.lean)
recovers the header and the exact issued prefix of the forecast, including
response, serial and post-debit account. This covers a final publication
even if its transmission or ACK fails. It does not count unissued jobs.
[Each row](../FormLang/Architecture/ServiceResidentConformAuthorization.lean)
uses the grant at its owner's occurrence number, so repeated submissions
need no unique owner or unique payload. The same job fixes the selected
account, charged and published RAM values, price, ticket and cancellation
or guest reclaim. All 16 [pre-dispatch balances](../FormLang/Architecture/ServiceResidentConformPrefixes.lean)
reflect just the issued prefix; [other slots](../FormLang/Architecture/ServiceResidentConformForeign.lean)
are unchanged at publication.

A successful exit gives equality of the complete received bytes, sent
bytes and publication history. All 16 reviewed final balances are read
**before** scrub. Both exit statuses retain the CPU and RAM erasure result.
Approval alone neither guarantees successful delivery nor authenticates a
caller, a clock, a counter or durable storage. The proof is for the fixed
64-bit projection, not C or hardware reachability.

The linked mixed-owner fixture checks the stream predictor against actual
publication and ACK cuts, flips header, mask, packet and ACK bytes, and
checks shifted, truncated and unread suffix cases. This exercises byte
comparison; it does not present the synthetic packets as paid approvals.

### When does a reviewed conversation actually finish?

[Fulfill.execute](../FormLang/Architecture/ServiceResidentFulfill.lean)
starts with the same boot witness and private approval as Conform. It
fixes the forecast before the controller inputs. Offer its input bytes
followed by any suffix. On constant clean, ready status (0x21), any IRQ
tape works and the exact status count is the sum of the forecast input
and output lengths. No guest outcome or successful return is a premise.

For a delayed device, the [supply](../FormLang/Architecture/ServiceResidentFulfillSupply.lean)
is one successful poll walk through the scheduled operations, with an
enabled wake at the clean idle misses before each low mask byte. No
global fairness, future wake or uniform latency bound is assumed.
[Replacing unsampled status and later interrupts](../FormLang/Architecture/ServiceResidentFulfillFinite.lean)
preserves delivery. A failed poll, missing wake or changed consumed byte
need not satisfy this contract.

The [relay proof](../FormLang/Architecture/ServiceResidentFulfillExecute.lean)
handles every exterior pulse list at the exact handoff tick. An empty
schedule of batches sends DONE and exits directly. Otherwise the actual
first CALL continues through all batches, ACKs and NEXT markers without
reinstalling the CPU or resetting either tape. Every final run has a
[receipt](../FormLang/Architecture/ServiceResidentFulfillResult.lean):
exact publications, output and input length, per-occurrence review
evidence, the 16 final accounts at return, and a separate successful
scrubbed OUT. The accounts are not read back from cleared RAM.

The executable control checks one paid review, rejects altered initial
credit, a forged row and a changed retained copy, and checks predicted
ACK, STOP, DONE and unread-suffix boundaries. This is a development
check, not a hardware guest trace. Exterior traffic is joined through
the first handoff only. Later service uses the fixed 64-bit projection;
this is not an authentication, physical timing or C reachability claim.

### What can a checked device observe after the scheduler CALL?

[Fence.execute](../FormLang/Architecture/ServiceResidentFence.lean)
uses the same boot, input and service witnesses as Fulfill. Take the
ordered list of checked requests from the original pulse stream. Run
just those requests on the **incoming RAM**, without loading the ELF.
This is the reference for every exterior byte (outside the half-open
range [0x100000, 0x800000)) and every device reply. Page operations and
CPU ticks need not be present in that reference.

Through the first CALL or an early exit the device pulses are live.
After that handoff, [the cut relation](../FormLang/Architecture/ServiceResidentFenceCut.lean)
exposes the selector, admission, staging, reset, publication, reply,
NEXT, mask reader, resubmission and final selector paths. It uses the
actual acknowledged CPU for the next selection. A refused reply still
counts as a publication but cannot start another selection. During a
wipe the byte image includes the stores already issued, not just the
frozen input. A silent or parked reader is not a scrubbed exit.

At any of these cuts append a finite burst of checked reads and
writes. [Probes](../FormLang/Architecture/ServiceResidentFenceDeviceRun.lean)
proves that every reply and exterior byte matches the reference with
that burst appended, and every reserved byte keeps its value at the
cut. This permits comparing different service runs with the same
external requests and initial exterior, without equating private RAM.
On a successful or failed OUT the burst preserves all 13 fields of
[Cleared](../FormLang/Architecture/ServiceResidentWipeMemory.lean).

The executable control follows the 0x5a handoff byte through selection,
publication and ACK. It checks a denied straddling write, a denied read,
and a permitted exterior write whose 0x39 readback changes the comparison.
These are observations of the fixed model. They do not resume later CPU
work on the mutated snapshot, assign a machine state to each unit of a
guest reference charge, or establish physical device isolation.

### Which CPU executes each guest charge?

[Interrupt.execute](../FormLang/Architecture/ServiceResidentInterrupt.lean)
indexes the publications of that same boot by position, not owner. Even
a refused final reply has a position. A bypass has exactly zero service
charge. For a paid request [Charge](../FormLang/Architecture/ServiceResidentInterruptCharge.lean)
has a PC and CPU at offset k **iff** k is strictly below the billed
service. This covers staging, CALL, the live Invoke instructions, RET,
INT 129 and the 4,126-step reset. The total is between 4,163 and 16,960
reference units and at most 4,164 + 50 times the code length. It does
not count interrupt handlers, device latency or wall time.

[Visit](../FormLang/Architecture/ServiceResidentInterruptVisit.lean)
retains the selected device's actual zero, one or two continuing ticks.
A cut after k Invoke instructions includes all ticks at k, even two at
the same offset or at the pending RET. The token's remaining credit
plus the number already taken is three. The resumed CPU has live text,
private operand checks and inactive translation protections. On both
sides of each switch, at every charge and at the return,
[Observed](../FormLang/Architecture/ServiceResidentInterruptObservation.lean)
compares checked device bursts to the same incoming exterior as Fence.
This is a snapshot comparison, not continued execution after a device
write. A quiet continuation is possible, not a promise of future ticks.

The linked-byte control starts with synthetic post-shim registers and a
warm stack translation. Six steps, a zero cut and sixteen more agree with
22 direct steps on registers, stack slots, PC and an exterior sentinel.
It rejects continuing Invoke past the pending RET and catches a changed
second opcode. This checks the fixed 64-bit projection, not a physical
interrupt handler, C reachability or a guarantee of timer delivery.

### What if a timer expires before the next guest instruction?

[Expiration.execute](../FormLang/Architecture/ServiceResidentExpiration.lean)
keeps the actual paid row and both earlier switches. At a charged guest
cut, a raised timer retires instead of dispatching **iff** the plan has
already taken two deliveries. The first such cut is the second delivery's
offset, including coincident deliveries and the pending RET. This is an
alternative to the recorded suffix. The proof does not assert that a
timed-out invocation also returns, publishes or gets an ACK.

With a matching review, [Terms](../FormLang/Architecture/ServiceResidentExpirationTerms.lean)
identifies the reservation by its owner's position in the log. A cancel
skips the guest and uses 107 decision and 681 local answer steps. It
advances the epoch without spending fuel. Before erasure, a timeout
retains the paid debit, unrelated balances and the **previous** serial.
The 110 decision steps are separate from the bound of 33,353 for staging,
CALL, the interrupted guest prefix and failure cleanup. These are
reference counts, excluding handler cycles, scheduling and I/O latency.

Only the restored page-table view carries the mapped cleanup proof.
[Snapshot](../FormLang/Architecture/ServiceResidentExpirationSnapshot.lean)
compares live partial RAM and checked device replies with the same
incoming memory. The clearing stores finish after 10,254 CPU steps.
With faithful readback [cleanup can resume](../FormLang/Architecture/ServiceResidentExpirationResumption.lean)
from any defined prefix and reaches failure OUT at step 20,521. Arbitrary
readback may block after clearing or signal a scan fault instead. Any
OUT on this path has status 0x11 or 0x12 and a sanitized register file.

The linked-byte control supplies synthetic supervisor entries at credits
3, 2 and 1. It checks dispatch, retirement, remaining credit and interrupt
acknowledgement, and rejects wrong saved CS, a wrong root or a changed
opcode. This does not establish physical IRQ delivery or reachability of
the entry from C or the IDT.

### Can the guest keep executing after a device write?

[Burst.execute](../FormLang/Architecture/ServiceResidentBurst.lean)
starts at a live Invoke mark of the same paid visit, including either
side of a recorded timer return. [The runner](../FormLang/Architecture/ServiceResidentBurstRun.lean)
interleaves individual Invoke instructions with checked reads and writes.
It decodes and translates from the changed machine. At a split, the next
step uses the RAM left by the prefix, not a fresh copy of the ELF.

[Each prefix](../FormLang/Architecture/ServiceResidentBurstRegion.lean)
through the next recorded switch has the same PC, registers, flags,
caches and reserved bytes as the corresponding device-free span. This
includes the accessed and dirty bits written during translation. Live
instruction fetch, private operands and remaining timer credit still
check. Only CPU steps spend the remaining Invoke budget. A continuation
with no further switches blocks exactly when asked to go past the pending
RET. At the final RET the translated stack word still selects 0x200005,
and the live bytes there decode as INT 129.

[Two runs](../FormLang/Architecture/ServiceResidentBurstCompare.lean)
with the same initial exterior and same ordered checked requests have
identical device replies and exterior bytes, even if the guests or the
placements of the requests differ. This compares completed prefixes,
not timing or the existence of a reply from an arbitrary device.

The linked-byte control interleaves four requests with 22 Invoke steps.
It reads 0xa5, writes 0x5a at 0xfffff, rejects a straddling write and
reads back 0x5a. It also rejects an extra step at RET and a changed opcode.
The proof is for the fixed sequential projection. A burst does not carry
changed RAM through a later interrupt handler or controller loop. It
assumes checked device access, not physical filtering or C reachability.

### What if a timer fires after a device write?

[Weave.execute](../FormLang/Architecture/ServiceResidentWeave.lean)
uses the staged CPU of each paid publication, even when its later reply
is refused. A script can mix individual Invoke instructions, checked
device requests and timer deliveries. The first two deliveries can save
and resume the live machine. Each switch uses the current RAM and the
last restored user state. Devices cannot interleave *inside* a switch.

[Paid.resolve](../FormLang/Architecture/ServiceResidentWeaveResolve.lean)
proves that a pure scan of the script gives exactly the maximal continuing
prefix. It stops before stepping past the pending RET or delivering a
third timer, whichever comes first. Devices spend neither budget. Even a
denied access contributes its reply. Moving device actions without changing
the control sequence cannot change which control action stops first.

* [Normal exit](../FormLang/Architecture/ServiceResidentWeaveSuccess.lean):
  at RET the same CPU can return through INT 129 and the 11,283-step
  caller reset. The return address, reply registers and charged account
  agree with the original visit. Exterior writes survive. The adjusted
  comparison frame is a proof witness, not a memory rollback.
* [Expiration](../FormLang/Architecture/ServiceResidentWeaveClearing.lean):
  the third timer, even at RET, can instead retire that CPU. On the
  restored table path, faithful readback and 20,521 scrub CPU steps give
  status 0x11, clean registers and cleared memory. Further checked device
  requests preserve clearing. [Observation comparison](../FormLang/Architecture/ServiceResidentWeaveOutcomes.lean)
  also covers a partial scrub: the same initial exterior and ordered
  requests give the same device replies, not necessarily the same timing.

The linked-byte test starts with synthetic supervisor frames at credits
3, 2 and 1. It checks a write of 0x5a at 0xfffff, a denied crossing,
readback, EOI and dispatch versus retirement. Bad CS, root and opcode
are rejected. This fixed sequential projection does not show physical
interrupt delivery, DMA enforcement, C reachability or the later outer
reset and publication on changed RAM.

### Can the scheduler reuse the actual machine after that return?

[Rejoin.execute](../FormLang/Architecture/ServiceResidentRejoin.lean)
starts at a paid publication in the booted run. A replacement script
reaches the ordinary return and finishes the wire exchange exactly when
it executes the guest's instruction count and delivers fewer than three
timers. Device requests consume neither budget. Finishing the exchange
does **not** imply that its ACK succeeded.

* [Reset and publication](../FormLang/Architecture/ServiceResidentRejoinArrival.lean)
  take 4,813 or 4,816 modeled steps from the software return. Only the
  caller's page-table representation is restored, not a stale RAM image.
  [Every cut](../FormLang/Architecture/ServiceResidentRejoinObserved.lean)
  preserves the exterior writes and ordered device replies. All 271 bytes
  of the selected slot are cleared before the serial advances.
* [The exchange](../FormLang/Architecture/ServiceResidentRejoinReceipt.lean)
  starts from the new publication. On the original tapes its ACK decision
  agrees with the recorded one. The success branch retains both absolute
  cursors and the sent bytes. A short send or rejected ACK runs through
  the error OUT, including the actual scrub stores.
* [The remaining batch](../FormLang/Architecture/ServiceResidentRejoinResult.lean)
  runs from that ACK without supplying another schedule or bank. There
  are at most 15 more publications. No later selection or publication in
  **this batch** charges that owner again. The endpoint is ready for NEXT
  with a ledger history, or is a scrubbed error OUT, including on serial
  exhaustion. The 5,586–416,025,728 step bound covers reset through the
  current exchange only, not later work, waiting or hardware time.

The linked-byte regression starts at a synthetic post-call state, not
a proved hardware entry. It checks an exterior write and denied crossing,
distinguishes a stale snapshot, and follows owner 15 through restoration,
slot clearing and publication. These results cover a single substituted
visit in the fixed 64-bit projection, not reboot replay protection,
caller authentication, C execution or physical device enforcement.

### What happens to a charge if the ACK is lost or the VM reboots?

A publication counts **before** the first ACK byte. For a boot whose
consumed input agrees with a checked forecast on their common prefix,
[Live.at_row](../FormLang/Architecture/ServiceResidentCustodyRead.lean)
decodes the actual receive window up to that publication's absolute
cursor. Its ledger is exactly the published prefix, including the current
row. Neither successful transmission nor a future ACK is assumed.
[Live.account](../FormLang/Architecture/ServiceResidentCustodyAccount.lean)
reads the corresponding epoch and fuel in the projected publication RAM.
[Live.service](../FormLang/Architecture/ServiceResidentCustodyGate.lean)
ties that occurrence to its approved cancellation or guest work.

[Custody.execute](../FormLang/Architecture/ServiceResidentCustody.lean)
starts from a successful replay check for one principal. It supplies a
complete publication history, realizable with immediate UART readiness
on independently initialized projected boots. For arbitrary observed
prefixes, the debit is the sum of three amounts:

1. the principal's observed charges, in order across slot changes;
2. approved boot publications absent from those prefixes;
3. jobs debited on abandoned paths, including settlement before guest issue.

The same partition counts epoch advances, even for zero-fuel jobs.
At a restart boundary the preceding endpoint and the following starting
snapshot must agree. With that snapshot, [the next review rejects a
copied packet](../FormLang/Architecture/ServiceResidentCustodyStale.lean)
even if the principal moves to another slot.

**The guest alone cannot enforce this across reboots.** Two fresh
[volatile runs](../FormLang/Architecture/ServiceResidentCustodyRepeat.lean)
can repeat the same paid transcript. The separate replay checker rejects
the duplicate visit when that principal has a charge.

The [restart test](../scripts/kernel/test_service.py) stops a disposable
service after its first paid reply, before sending any ACK. Feeding only
that public header and batch to a fresh sealed TCG guest reproduced all
55 output bytes, including result 42, epoch 1 and fuel 7. Without an ACK
that guest issued no second reply and exited with status 35. In contrast,
the service reopened the two settled accounts in reverse order and
rejected both stale requests **before** sending a batch. At epoch 1 it
accepted new requests, one returning 42 and one charged as invalid.
[The Lean fixture](../scripts/kernel/Restart.lean) compares the captured
UART with both private visits and checks the issued records from RX
alone: one before the lost ACK and two on recovery through DONE.

This is not authentication, durable storage or a proof that the host
supplied the latest checkpoint. The supervisor and protected anchor
remain trusted.

### Can a restart record tell us who owns a slot?

**No, not in general.** On the first captured boot, principals 42 and 93
start with identical checkpoints. Interchanging their labels passes the
same checks but moves the one-unit debit to the other principal. On the
second boot their checkpoints differ, and retaining the old slot order
fails. [Roster.ambiguous](../FormLang/Architecture/ServiceResidentRosterAmbiguity.lean)
proves the general limitation: even given the starting directory, slot,
turn count, private bytes and a common publication prefix, a deterministic
choice of principal can be wrong when two checkpoints agree. Conversely,
[distinct checkpoints](../FormLang/Architecture/ServiceResidentRosterDistinct.lean)
force a unique assignment for the same header and initial book. This is
not a way to authenticate either input.

[Boot.apply?](../FormLang/Architecture/ServiceResidentRosterDefs.lean)
checks all enabled slots together against an externally supplied assignment
in slot order. A duplicate principal, absent or extra slot, unknown account,
wrong checkpoint or failed batch review rejects the whole boot. `Roster.run`
also accepts checked reservations abandoned between boots. It preserves
accounts outside the history and carries a single directory through each
[restart boundary](../FormLang/Architecture/ServiceResidentRoster.lean).

[Roster.execute](../FormLang/Architecture/ServiceResidentRosterJoint.lean)
fixes one complete forecast per checked boot. A cut chooses **one prefix
per boot for everyone**, not a different history for each account. For a
[projected publication](../FormLang/Architecture/ServiceResidentRosterPublication.lean)
the consumed bytes and RAM balance refer to the same checked payer.
`Joint.conserve` counts each participating principal once across all slot
changes. Starting fuel equals final fuel plus observed charges, omitted
forecast charges and debits on abandoned paths. Epoch growth counts the
same three kinds of work, including zero-fuel cancellations.

The [restart fixture](../scripts/kernel/Restart.lean) checks both accounts
against the same two UART captures. It separately tests a synthetic
abandoned debit for a third account not seated in either boot. These are
development checks of the fixed 64-bit projection. No directory, clock,
external identity or rollback protection is established by this checker.

## Cleanup and isolation

[Linked cleanup](../FormLang/Architecture/ServiceResidentScrub.lean) uses
returned RAM, not a reset copy. A third delivered timer interrupt can retire
a paid job instead of publishing it. Its debit persists until the wipe.
A REP iteration counts as one step. On ordinary RAM:

| Entry | Through last store | Through debug OUT | Status |
| --- | ---: | ---: | --- |
| Successful return | 10257 | 20524 | `0x10` |
| Refusal | 10256 | 20523 | `0x11` |
| Third tick | 10254 | 20521 | `0x11` |

All 10243 qword clears precede the 10240 probes. Three scalar stores are not
read back. A missing word can block OUT, a nonzero observation gives `0x12`.
At port `0xf4` the status is in RAX, RSP is `0x11b020`, the other 14 GPRs
are zero, ZF set, DF and IF clear. The projection stops there.

[Opening and terminal windows](../FormLang/Architecture/ServiceResidentOuter.lean)
and [cleanup traffic](../FormLang/Architecture/ServiceResidentBus.lean)
use sequential CPU steps, whole page walks and checked device requests.
Assume every reserved byte in `[0x100000,0x800000)` is excluded from device
access with no races or bypass. Equal initial exteriors and identical ordered
device requests give equal exterior bytes and replies. This does not model
arbitrary DMA inside the projected controller loop or prove physical filtering.

## Costs and calibration

[Answer accounting](../FormLang/Architecture/ServiceResidentAnswerRate.lean)
adds 681, 687 or 690 instructions per entry. The scheduler, gate, parser,
admission and answer together cost 1033–13975 per batch **plus the service
bill once**, excluding UART, startup and shutdown. Staging, guest invocation
and reset with readback cost 4163–16960 per paid job, zero for a skip. A `bitset`
or `hamming` job of `n` bits with answer `v` costs [22 + 21n + 17v](../FormLang/Architecture/ServiceResidentBitPrice.lean)
before RET. Fuel counts bytes, not this data-dependent time.
Including [reply TX](../FormLang/Architecture/ServiceResidentTransmitInvoice.lean),
the same components for `R` successful batches cost between `1522R` and
`min(4480017319R, 17319R + 8j)` plus service once, where `j` is the final
status cursor. Including [ACK execution](../FormLang/Architecture/ServiceResidentEchoInvoice.lean)
raises these bounds to `1806R` and `min(6656020119R, 20119R + 8j)` plus
service once. TX and ACK share the same `8j` allowance. Other UART work,
startup and shutdown are excluded.

For `R` batches the wire bound is `300 + 5166R` bytes. With clean status
within `B ≤ 1000000` polls per bounded transfer and `D` for the first mask
byte, the bound is `(299 + 5165R)B + (R + 1)D` polls. No finite idle bound
is assumed otherwise. [Calibration](../FormLang/Architecture/ServiceResidentInvoice.lean)
compares selected slices, not whole-system cost. [Fixtures](../scripts/kernel/Check.lean)
exercise mutations, fault paths, shared slot boundaries and sequence wrap.
They do not prove continuous C execution, hardware delivery or timing
privacy. Python, SQLite, Linux, QEMU, storage and authentication remain
trusted. See [platform assumptions](SERVICE-PLATFORM.md) and the
[release contract](RUNTIME-RELEASE.md).

## Package and media

### Export and verify

Run `/usr/bin/python3 -IBS scripts/kernel/test_package.py` with a short scratch path
outside the checkout. It compares two exports, rejects altered files, links, modes,
versions and references, then exercises one disposable UID with private stores and a
private local listener. Expect 42 twice at successive epochs, replay refusal, count 3,
clean TERM drain and final epoch/fuel 3/8. Matching self-built copies test consistency
only.

For a separate export, choose a trusted 0700 parent outside the checkout and canonical
absolute paths. The destination must not exist.

```sh
stage=$(mktemp -d)
env -i PATH=/usr/bin /usr/bin/python3 -IBS scripts/kernel/package.py \
  export "$stage/runtime" > "$stage/observed.json"
```

**Never approve from `observed.json`.** Keep a trusted `package.py` and the exact JSON
stdout of an independently accepted reference export outside the candidate, in
`$trusted`. The effective UID must own the runtime and single-link 0400/0444 reference.
Before any candidate import or entry require exit 0:

```sh
env -i PATH=/usr/bin /usr/bin/python3 -IBS "${trusted:?}/package.py" \
  verify "${stage:?}/runtime" "$trusted/reference.json"
```

[The verifier](../scripts/kernel/package.py) checks exact inventory, owner, modes (0555 directories and
checker, 0444 other files), no links, witness, hashes and whole report including kernel,
libc, Python, SQLite and tool versions. Neither command executes candidate code. Protect
paths, ancestors and mounts through shutdown. Read-only modes do not restrain the owner.
Changed versions need independent review. Equality establishes neither provenance nor
host authenticity.

The tested entry is
`/usr/bin/python3 -BES RUNTIME/scripts/kernel/serve.py PRIVATE_ACCOUNTS UID [UID ...]`
in an empty trusted directory with only `PATH=/usr/bin` and absolute `FORM_ANCHOR_ROOT`.
Apply the [socket and account requirements](#requests-and-admission), supervisor limits,
durable SQLite, rename and fsync. Keep anchors outside restores.

### Optical media

```sh
python3 -B scripts/kernel/media.py       # package and verify only
python3 -B scripts/kernel/test_media.py  # also rebuilds the ISO and boots both profiles
```

Add GRUB i386-pc and x86_64-efi, xorriso and mtools. A sealed source copy supplies one
Multiboot v1 ELF and one config for both El Torito loaders. Extraction checks bytes,
entry `0x100010`, four LOADs and no undefined symbols before atomic replacement of
`.lake/serverless/resident.iso`. Repeated local builds produced 2,404,352 bytes, SHA-256
`d430886c725012660b46e00e27a95938f994362e7f0418c6533156b580b08c19`. This is not a
cross-version pin.

QEMU boots only a sealed read-only virtual IDE CD, one TCG `pc` CPU, 128 MiB, private
COM1, no direct `-kernel`, NIC or passthrough:

* SeaBIOS `/usr/share/qemu/bios-256k.bin`: APIC and ACPI off,
  `-icount shift=5,sleep=off`, no serial prefix.
* Non-Secure Boot OVMF `/usr/share/OVMF/x64/OVMF_CODE.4m.fd`: APIC and ACPI on, normal
  TCG clock, disposable anonymous copy of adjacent `OVMF_VARS.4m.fd`, never host NVRAM.
  Allow at most 4096 bytes in 15 s before `FORM16`.

Both use a 45 s wall timeout, 30 s CPU and 2 GiB address-space limits without retries.
Require five synthetic rounds including replay, cancellation and invalid code, eight
predicted replies checked before ACK, 313 bytes sent and 372 returned, DONE, EOF and
exit 33. BIOS zero nonce exits 35. **Outside microvm admission:** no stopped-machine
inventory check. PCI, DMA, IDE and firmware enlarge the device surface. Loaders can
alter RAM or simulate replies.

## Measure

Add pkg-config, GLib and matching QEMU plugin headers.
`python3 -B scripts/kernel/measure.py` boots three independent disposable microvms with
a temporary [TCG plugin](../scripts/kernel/count.c), fresh nonces and predictors, not guarded admission.
For a complete public socket transcript including ACKs, run
`lake env lean --run scripts/kernel/Invoice.lean TO_GUEST FROM_GUEST`. The invoice
receives no counters. QEMU 11.1.4 reference totals:

| Session | Ready | Stage | Scrub | Invoke before RET | Wrapper | Sent/received bytes |
|---|---:|---:|---:|---:|---:|---:|
| Full, sparse, wrap (19 paid) | 1904 | 20751 | 78394 | 139040 | 57 | 5014/803 |
| Bit count 170, distance 113 | 530 | 2541 | 8252 | 15418 | 6 | 835/114 |
| Joint peak | 886 | 20688 | 66016 | 184608 | 48 | 4862/604 |

Ready costs 22 per call plus 16 per probe, including a 16-probe miss per batch. Stage
costs 12 if empty, else `13 + 5n`. Each paid job adds 4126 for the selected scrub and 3
for CALL/RET/INT.
[Invoke maximum](../FormLang/Architecture/ServiceResidentMeterMax.lean) is
`22 + min(45n,11516)` for `n ≤ 256`.
[Bit price](../FormLang/Architecture/ServiceResidentBitPrice.lean) gives
`2×22 + 503×21 + 283×17 = 15418`. At peak each of 16 jobs starts with input 255,
decrements 255 times then executes `ff`, invalid but charged 256. Total **272,246**
selected callbacks and 5466 session bytes. These are aggregate execution callbacks on
specific paths, not retirement, whole-VM cost, per-call validation, cycles or deadlines.
Polling, interrupts and offsetting deviations can escape comparison.
