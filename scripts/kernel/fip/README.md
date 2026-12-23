# Form-isolated processes (FIP)

**One Linux x86-64 process, up to eight separately scheduled Form components.**
The components share one address space. A build-time checker limits what a
component can express, and runtime gates enforce ownership and authority on
each access. This is a statically linked userspace runtime, not eight Linux
PIDs, a driver framework, a kernel change, or a way to trust arbitrary ELFs.
Use it for development with trusted build inputs and public data. Run ordinary
programs (including the shell) **outside** the group.

## Run it

From the repository root on a trusted Linux x86-64 machine, using the
[Form Kernel prerequisites](../../../docs/RESIDENT.md#linux-applications):

```sh
bash scripts/kernel/build.sh form-kernel
k=$PWD/.lake/serverless/form-kernel
f=$PWD/.lake/serverless/form-fip
printf 'hello 42\n' | "$f" upper mask
printf 'hello 42\n' | "$k" --memory 256 --file /fip "$f" --stdin -- /fip upper mask
printf 'hello 42\n' | "$k" --memory 256 --file /fip "$f" --elf /usr/bin/cat /usr/bin/cat \
  --stdin -- /bin/sh -ec 'cat | /fip upper mask | cat'
```

All three print `HELLO ##` and a newline. The last command has ordinary
processes on either side of the shared group. Use `--kvm` or `--tcg` before
`--memory` to require a backend. The VM launcher snapshots stdin before boot.
For the standalone ELF only, run `bash scripts/kernel/fip/build.sh`. Both
builds use the same publisher. The runtime needs neither libc nor Python.

`form-fip [STAGE ...]` takes zero to six stages in order, between a source
and a sink. With no stages it copies stdin to stdout. `relay` passes through,
`upper`, `lower` and `rot13` transform ASCII letters, and `mask` changes ASCII
digits to `#`. Other bytes, including NUL, survive. The default `stage`
counts input bytes and emits the decimal count and a newline at EOF. For
example, `printf 'hello 42\n' | "$f" stage` prints `9`. An invalid roster
exits 64 without consuming input. An unrecovered component fault exits 1
after the group drains or exhausts its budgets. Prior sends and output
are **not** transactional.

## Isolation contract

* A turn starts on the slot's own 16 KiB stack. The actor gets a scalar
  continuation (initially 1), never a context pointer. Return a nonzero
  continuation to yield; return 0 to stop. Only the supervisor sets the
  current slot. Scheduling is serial, one turn per live slot per sweep.
  The CLI allows 1,048,576 turns per slot and no retries. The supervisor
  supports up to three restarts when configured by the trusted builder.
* Each slot has 32 private 64-bit words in a 512-byte record, one held
  buffer and a one-message inbox. There are sixteen 65,536-byte backing
  buffers, reserved up front. A successful send swaps two backing addresses,
  publishes length and sender, and revokes the old handle. The receiver
  takes the message by another swap, getting a fresh handle. **No payload
  copy on handoff.** Input, output, initializing storage, and processing
  data still cost work. The buffers are not raw pointers accessible to actors.
* Each nonzero handle is scoped to the current slot. Its serial advances
  by 16 from the slot ID and cannot wrap or reset on restart. Guessing a
  number grants no access to a different slot. A full inbox returns 0
  without consuming the handle. Retain the continuation and retry the
  send, not the transformation. An empty inbox returns 0. A **held**
  zero-length buffer instead carries EOF in the pipeline protocol.
* Only the source has stdin, only the sink has stdout. An edge bit allows
  sending only to the next live slot. Illegal destinations, stale handles,
  out-of-range accesses or failed I/O set a sticky fault: further gates
  are disabled. At the turn boundary the supervisor revokes pending and
  held messages and clears the actor's stack and private words. Other
  actors can continue. Delivery is not guaranteed if a peer stops.
* Turns are not preemptive. Gate loops have size limits but a blocking
  system call can stall everyone. A signal, machine fault, loader failure
  or runtime bug can still take down the whole group. This is not a
  hostile-tenant isolation guarantee, a proof of liveness, or a defense
  against timing/covert channels.

## Supply a different stage

[initial/](initial/) is a complete package. It capitalizes the first byte
if it is an ASCII lowercase letter, once per stream rather than per buffer.
The operator chooses the package and approves its digest **before** linking.
No package or certificate is loaded at runtime. From the repository root:

```sh
d=scripts/kernel/fip
out=$(mktemp -d)
bash "$d/build.sh" "$out" "$d/initial" \
  0b3132069396adb70975c90a63f1c0a232776c7f5e08912dfac4c554db2872bf
printf 'hello there\n' | "$out/form-fip" stage   # Hello there
```

To author one, copy `initial/`. Only three regular files of printable ASCII and
LF, each at most 64 KiB, are imported. `AppStage.form` defines only `runStage pc`. Use forward
branches and at most 128 non-comment body lines. Keep private state across
turns with these gates, listing callees in first-use order:

| Gate | Result or effect |
| --- | --- |
| `fipSelf` / `fipSender` | Current ID / sender of the held incoming message (0 if none) |
| `fipGet i` / `fipSet i x` | Read / write private word 0–31 |
| `fipHeld` / `fipTake` | Current handle / take from the inbox if not already holding |
| `fipNew n` | If not holding, acquire a zero-filled span of length 0–65536 |
| `fipLength t` | Length of the held span |
| `fipPeek t i` / `fipPoke t i x` | Read / write one byte in bounds |
| `fipSend t id` / `fipDrop t` | Move to a permitted peer / relinquish the handle |

`StageProof.form` imports the fixed [FpAdmission](FpAdmission.form)
interpreter, gives the exact continuation-passing plan `Plan_runStage`
and proves `confined_runStage`. The four lines of `Stage.profile` bind
that module's source closure, procedure signature and effects, flow, and
specific confinement proposition. Keep that interpretation fixed, adding
one `gateN` for each callee of arity N. No added trust, arbitrary imports,
raw memory, assembly, loops, I/O, or choice of a different safety property.
Changing `stage` replaces the count-specific behavior, not the safety policy.

For a local **review**, set `pkg` to the edited directory. This composes the
profile without touching the checkout. If the source closure is stale, Form
reports a computed SHA-256. Review the change before updating the module
line in **your package** and rerunning the check. Do not automatically
accept a hash supplied by a package or replace the operator's policy.

```sh
fip=$PWD/scripts/kernel/fip
form=$PWD/form
pkg=$fip/initial  # substitute your local package
review=$(mktemp -d)
cp "$fip"/*.form "$review/"
cp "$pkg"/AppStage.form "$pkg"/StageProof.form "$review/"
sed '/^module AppStage /,$d' "$fip/FipProfile.form" >"$review/FipProfile.form"
cat "$pkg/Stage.profile" >>"$review/FipProfile.form"
(
  cd "$review" || exit 1
  p=$(sha256sum FipProfile.form | cut -d' ' -f1)
  mods=$(awk '$1 == "module" {print $2}' FipProfile.form | paste -sd' ' -)
  "$form" --proof-frame AppStage.form stage.bin --architecture "2:$p $mods"
)
(cd "$pkg" && sha256sum -- AppStage.form StageProof.form Stage.profile | sha256sum)
```

The last digest identifies the package for `build.sh OUT PKG REVIEWED_SHA256`.
The proof frame alone is **not** admission. Only the complete build checks
the policy, architecture, linked bytes and entry veneer together. Rebuilding
this userspace ELF does not require rebuilding the kernel.

## What was checked

* [FipProfile](FipProfile.form) pins the default 18 modules. All 48 generated
  procedures have exact architecture-v2 flow plans, with nine additional
  loop cuts and 64 required law entries. The nine actor entries must pass
  the fixed `Admitted` interpretation of both sides of every branch. The
  [policy adapter](admit.awk) also checks the gate list, no backward actor
  branches, no direct effects, and an acyclic dispatch stack envelope
  (4,896 bytes here, assuming at most 120 eight-byte slots per frame).
* The independent laws apply to actual plans. They cover access guards,
  ownership transitions, activation and retirement, scheduling steps,
  and stage-specific behavior. [FpOwnership](FpOwnership.form) proves
  that finite prefixes of the modeled swaps preserve distinct backing
  addresses and retain pages from an initially distinct allocation.
  These are conditional results: they assume faithful branch, word,
  memory, call and I/O observers, disjoint initialized allocations,
  serialized access, and the stated loop and callee contracts. They are
  not one theorem about every possible x86 execution. Decimal formatting
  and end-to-end stream outputs are tested, not generally proved.
* [link.sh](link.sh) uses the pinned Form compiler, strict assembly emission,
  and the kernel's Linux machine checker on the same static ELF. It requires
  a linked proposition per generated row (786 here). It checks the exact
  remaining 87 bytes of startup, stack pivot, I/O and exit against
  [FpVeneer](FpVeneer.form), including both relative calls. Byte identity
  is not a proof of instruction semantics. Trust includes the checker and
  lowering, build scripts, quotation tools, SysV ABI, raw veneer, loader,
  operating system and hardware. Use a trusted, stable checkout and tools.
  The invariant is **not** extended to arbitrary native code by packaging it.

## Regression tests and measurements

After the normal build, with Python 3 and a C compiler (static libc for the
optional pipe benchmark). Test C is never linked into the published ELF.

```sh
python3 -IB scripts/kernel/fip/test/test_admission.py
python3 -IB scripts/kernel/fip/test/test_fip.py --kvm --tcg
python3 -IB scripts/kernel/fip/test/memory.py "$PWD/.lake/serverless/form-fip"
python3 -IB scripts/kernel/fip/test/test_fip.py --kvm --bench 11 --cpu 3 >timing.json
```

Omit unavailable guest backends; choose an allowed CPU. The negative suite
includes 70 paired code-and-plan changes, each repinned in scratch. The
same changes pass flow matching alone and fail an independent law. It also
tests hidden effects, policy and package changes, each raw byte, entry PC,
a generated instruction and the extent and permissions of writable storage.

Confinement does not require an actor to be bug-free. The
[late-write package](test/late-write/) passes the public stage checks and
runs with the normal supervisor. With empty input it exits cleanly. On
input `A`, it sends the buffer and attempts to overwrite the transferred
byte with `X`. The runtime faults the stage. The sink still outputs exactly
`A`, and the group exits 1. This is a **runtime** denial, unlike a direct
memory instruction, which would fail **build-time** admission.

A test-only supervisor uses the same runtime gates, but a different
pinned roster and a restart allowance. It checks a stale write after
sending `A`, a clean restart that sends `B`, a peer receiving exactly `AB`,
a spinner exhausting its budget, and an unauthorized stdout operation.
The record inspector checks pointer identity, full inboxes, serial exhaustion
and ownership cycles. See [measurements](MEASUREMENTS.md) for what the
benchmark compares and what it does not measure.
