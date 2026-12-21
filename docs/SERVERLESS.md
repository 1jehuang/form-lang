# Paired serverless kernel

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

**Development only. Do not deploy or use customer data.** This x86-64 QEMU image boots
two preloaded bytecode jobs, not arbitrary executables. Public ingress uses one job plus
a fixed sentinel. For repeated batches on one reused CPL3 arena and up to 16 accounts,
see [Form Kernel](RESIDENT.md).

## Run a local pair

Use a trusted x86-64 Linux checkout as an unprivileged user with pinned `./form`,
project Lean/Lake, Bash, GNU binutils and coreutils, cc, Python 3.11+ with SQLite
and ctypes, `prlimit` and `qemu-system-x86_64` with TCG. Linux must support procfs
child enumeration, pidfds, subreaping and sealed memfds. Run shared builds sequentially.

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/check-service-proofs.sh   # import check and proofs without a VM
scripts/serverless.sh             # build formcheck and boot paired.elf
python3 scripts/serverless/paired.py 41:1:01 0:1:02  # [42, 255]
```

The [import check](../scripts/kernel/Imports.lean) rejects dependencies on
`FormLang.Sys.Core` in the kernel and architecture sources. The paired build links
[nine Form objects](../scripts/serverless/objects.py): reset, dispatch, invoke and
[reserve, dispatch, finish](../scripts/kadmission/transition.form.in) for slot 0
of tenants 0 and 1. Lean supplies independent references for full ELF comparison,
not linker inputs. It also checks the emitted Form ISA words against
[statement contracts](../FormLang/Architecture/KernelArtifact.lean) under their
preconditions. This does not prove x86 lowering or boot.

`paired.py` takes two `input:gas:hex-program` arguments for trusted diagnostics. The
accumulator starts at an unsigned byte. `00` does nothing, `01` increments and `02`
decrements modulo 256. Other opcodes or insufficient gas invalidate the job. Gas and
code length are each capped at 256. [local.py](../scripts/serverless/local.py) is a
ctypes comparison, not isolation.

Try the operator-only newline JSON adapter with disposable state, never an existing
anchor root:

```sh
(
  set -eu
  unset FORM_ANCHOR_ROOT
  private=$(mktemp -d)
  python3 scripts/serverless/ingress.py "$private/account" --init-fuel 32
  printf '%s\n' '{"epoch":0,"input":41,"program":"01"}' '{"epoch":1,"cancel":true}' |
    python3 scripts/serverless/ingress.py "$private/account"
)
```

Expect `result` 42 then `cancelled`. One session accepts up to 1024 ASCII records, ≤1024
bytes each including LF. The supervisor alone chooses account paths, image, peer,
environment and checkout.

## Reserve before executing

* Provision each fresh `PRIVATE_ACCOUNTS/<uid>.db` with
  `python3 scripts/serverless/ingress.py PATH --init-fuel N`. Use the same service
  identity and absolute `FORM_ANCHOR_ROOT` at provisioning and runtime. Protect account
  and anchor directories (0700), databases (0600), ancestors, mounts and locks. Put
  anchors on **independent durable non-rollback storage** outside account restores. The
  colocated default is for disposable tests only.
* Start at epoch 0. One advisory lock spans reservation and execution. Every grant
  advances the epoch and consumes a rate token (burst eight, refill one/second),
  including empty jobs and cancellations. Fuel and gas equal full program length even on
  invalid opcodes. `"cancel":true` spends an unused epoch without fuel. It does not
  interrupt an active job.
  Stale epochs fail. After reservation, failure can lose a reply without refund.
* [Anchor protocol](../scripts/serverless/anchor.py): bind path, lane ID, epoch, fuel
  and rate state. Publish old/new, commit SQLite, then settle new/new before
  authorization. Recovery accepts only an exact endpoint of an unfinished transition or
  the settled state. Restore an authentic matching database offline, never reset, copy
  or restore anchors. Rolling back both stores is undetectable. `KReservation.safety`
  concerns the abstract protocol, not `flock`, fsync, rename or storage authenticity.

## Local sockets

From `scripts/serverless/`, supply Linux `AF_UNIX/SOCK_SEQPACKET` on fd 0: one
**connected** socket to `python3 endpoint.py PRIVATE_ACCOUNTS`, or an exclusive
**listener** with finite backlog to
`python3 supervisor.py PRIVATE_ACCOUNTS --workers 2`. Neither binds a public port.
`SO_PEERCRED` selects the connecting UID. Require stable, distinct, non-recycled UIDs
separate from the service. Never delegate connected sockets.

One ASCII JSON packet ≤1024 bytes, one reply. Reject duplicate fields, passed
descriptors, truncation and unknown accounts. In addition to raw and cancel requests,
the endpoint translates these jobs into one guest opcode and fuel unit per bit:

| Example | Bound | Result |
|---|---|---:|
| `{"epoch":0,"bitset":"101001"}` | 0..255 binary digits | 3 |
| `{"epoch":0,"hamming":["ab55","a0ff"]}` | equal strict hex strings, 0..31 bytes each, XOR low bit first | 7 |

Keep the write side open. A second packet or write-side close during checking or boot
can abandon this request, racing completion. A cancellation reply follows child cleanup,
not a refund. Workers (1..8, default 1) accept only with a free slot. Nonzero worker
exit or 50 s deadline stops the pool. `--requests N` drains after N accepts. Bound
aggregate sessions, CPU, memory, disk and I/O separately. No UID fairness guarantee.

## What a result establishes

1. [Paired runner](../scripts/serverless/paired.py) patches two fixed data slots in
   anonymous memory and seals the image before passing the **same descriptor** to
   checker and VM. Rebuild the compiled checker with the image after changes.
   [Linked checks](../scripts/README.md#paired-image) combine the ELF envelope with Lean
   checks of mappings, functions, dispatcher and reporting. Reserved calls use
   `--service-wire` (full gas, sentinel and three ticks each). `--wire` permits
   diagnostic gas. `--predict` returns decoded values only.
2. The [guardian](../scripts/serverless/guard.py) checks the paused VM over private QMP
   before continuing: one TCG CPU, 32 MiB, microvm, PIC/PIT, no local APIC, disk,
   network, PCI, USB or firmware DMA. This trusts QEMU's inventory. Checker and VM
   deadlines are 30 s and 10 s, VM address space 2 GiB. Keep guardians alive through
   shutdown: they retain locks until adopted descendants exit. Process-death tests do
   not cover simultaneous guardian loss or power failure. Sealed captures do not
   eliminate host-memory or swap exposure.
3. Release the result only on exit 33 and exact agreement with the predicted 119-byte
   UART transcript including ordered slots and DONE. The sentinel must return 255.
   [Proofs](SERVICE-PROOFS.md) distinguish successful untimed per-client observation
   from the fixed 42/255 boot projection. Its always-ready example costs 28,886 modeled
   steps through debug OUT, not wall time. Neither model establishes general physical
   execution or failure-path isolation.

Do not confuse per-byte host fuel with instruction budgets. For `n` submitted bytes,
[KInvoke](../FormLang/Sys/KInvoke.lean) bounds the guest by `19n+12` Form ISA
instructions and resets 256 words. The
[direct-map SysV model](../FormLang/Backend/X64Service.lean) bounds its wrapper through
RET by `95n+76` x86 steps. Neither is a physical address witness. The paired supervisor
separately [clears 1024 words](../scripts/kscrub/README.md#native-and-paired-checks) per
retired job, not the whole host or CPU.

## Socket activation

**Templates only.** After `scripts/serverless.sh` builds matching `paired.elf` and
`formcheck`, rehearse from the root with `/usr/bin/python3` (3.11+), a short private
temporary path and recent systemd tools (tested with 262). Nothing is installed.

```sh
python3 -B scripts/formservice/offline.py     # native verifier, no VM or archive output
python3 -B scripts/formservice/test.py        # offline unit verification and local activation
python3 -B scripts/formservice/test_review.py # deterministic archive, no overwrite on failure
```

[Activation](../scripts/formservice/test.py) rejects altered images, checker, code, writable pins and module
shadows. It exercises `systemd-socket-activate --seqpacket --inetd`, storage preflight,
a real result, replay rejection and guardian lock retention after TERM to the
supervisor. One test UID and a temporary reference do not validate PID 1, distinct
identities, mounts, namespaces, backlog, stop ordering or cgroups.

For an unsigned review copy after `scripts/check-serverless.sh`, run
`python3 -B scripts/formservice/review.py /path/to/new-review.tar` with a fresh name in
a trusted private directory outside staging. This boots a
[read-only snapshot](../scripts/formservice/snapshot.py) before writing a deterministic tar. Identical inputs
yield identical archives, not reproducible compiler builds. No state, keys, approval pin
or external verifier are included.

### Review the trust boundary

* [Service](../scripts/formservice/form-kernel.service): before any candidate import, `ExecCondition` runs
  separately trusted root-owned `/usr/libexec/form-verify-tree.py` under Python `-IB`.
  Protect `/opt/form-lang`, both units, ancestors and mounts through shutdown.
  Root-owned directories and checker are 0555, remaining files 0444, no hard links.
  `/etc/form-kernel/runtime.sha256` must be root-owned, read-only, the lowercase
  [fingerprint](../scripts/formservice/verify_tree.py) of an **independently accepted** reference plus LF.
  Never derive approval from the candidate. Integrity is not provenance.
* [Socket](../scripts/formservice/form-kernel.socket): root-owned `/run/form-kernel` 0755, socket
  root:form-clients 0660, backlog 16. Keep non-login `form-kernel` distinct from
  clients. Service-owned `/var/lib/form-accounts` and `/srv/form-anchors` are 0700,
  databases 0600. Provision with that same identity and anchor path. The separate mount
  must actually resist rollback. Preflight cannot establish durability.
* The two workers and descendants share cgroup v2 limits: 200% CPU, 128 tasks, 1536 MiB
  memory high, 2 GiB maximum, no swap. Bound storage and I/O separately. Checker,
  guardian, QEMU and stores trust each other.
* Quiesce socket and service together. TERM only the supervisor. Guardians drain
  descendants before unlocking. Never force-kill the group or time out a drain.
  Investigate stalls offline, confirm an empty cgroup before resetting the start limit.
  One start per loaded unit is not persistent across unloading or reboot. OOM or host
  loss can defeat cleanup.

## Additional gates

* `scripts/check-serverless.sh` includes the kernel race,
  [fixtures](../scripts/README.md), file-specific proofs,
  [Form Kernel package and media](RESIDENT.md#package-and-media), recovery, sockets, soak and
  [review archive](#socket-activation). Add RV64 system QEMU, GRUB,
  xorriso, mtools, SeaBIOS and OVMF. For focused checks use
  `env -u FORM_ANCHOR_ROOT python3 -m unittest discover -s scripts/serverless -p test_endpoint.py -v`
  or `env -u FORM_ANCHOR_ROOT python3 scripts/serverless/soak.py --boots 20 --seed 17`
  (serial fresh boots, not throughput).
* `scripts/check-kvm.sh` requires authorized `/dev/kvm`, verifies KVM with `kvmclock`,
  then exercises paired, [fault and spinner](../scripts/README.md#allocator-boot), related-job
  and resident fixtures without TCG fallback for KVM runs. PIC/PIT remain emulated. This
  does not authorize bare metal.

## Kernel race

`scripts/form-kernel.sh` also runs independently with both system emulators, no Rust
checkout or Cargo. `lake exe rv64boot OUTDIR` keeps `form-kernel.elf` and the other
[Form fixtures](../scripts/rv64/build.py) after canonical ISA and full boot ELF
comparisons with [Lean references](../FormLang/Backend/Rv64Main.lean). Only `store-zero`
uses the Lean backend to lower the checked Form ISA for virtual register 27.
[KRace](../FormLang/Sys/KRace.lean) allocates 512 words, rejects exhaustion, maps and
queues a token, skips a blocked task, writes the page, checks FIFO wrap/empty, unmaps
and tests idle. Require UART `AMPSCI`, interpreter agreement and calibrated retirement
counts. This is serialized policy, not Sv39 modification or a context switch. The x86
boot exercises a byte allocator and dispatcher, not this same workload.

The [translating handler](../scripts/formrace/handler.form) is a separate Form ISA
check. `scripts/check-kernel-compiler.sh` compares `./form` output with both
self-hosted frontends and checks it against the
[Form handler proof](../FormLang/KernelCompiler.form) and the
[byte gate](../FormLang/KernelAcceptBin.form).

[Score](../scripts/formrace/score.py) measures warm checks including startup, not
authoring. Lean lines at `4d4c2892` (reference statement / spec and proof support):
KCarve 8/100, KReady 11/196, KPipe 17/167, KMap 11/104. These exclude Form sources.
For a matched comparison fix tasks, failures, ISA and emulator, recording failed
attempts, time to first passing commit, proof assumptions and trusted glue. No Rust
ranking follows.

## Remaining release blockers

Review [platform gaps](SERVICE-PLATFORM.md) and
[release requirements](RUNTIME-RELEASE.md). Validate actual loading, preemption, reset,
failure paths and host limits on target hardware. Address DMA, multicore, devices,
FP/SIMD, storage, speculation and timing channels or exclude them explicitly. Require
reviewed workload and service policy, recovery, sustained load and adversarial tests,
monitoring, updates, independent review and explicit authorization.
