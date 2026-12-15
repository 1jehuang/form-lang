# Independent Form serverless kernel: development only

**Do not use this image for production or customer data.** The paired x86-64
QEMU image runs two bounded bytecode jobs, not arbitrary binaries or Linux
applications. A job starts with a byte accumulator. Each byte is a no-op
(`00`), wrapping increment (`01`) or wrapping decrement (`02`). All other
values are invalid. The maximum length and guest gas are both 256. This is a
real request, dispatch and retirement path with a deliberately small language.

For new batches without a reboot, use the [resident kernel](RESIDENT.md).
It reuses one CPL3 arena across up to 16 logical accounts, with a generated
scheduler, an online Lean reply checker and durable host reservations.
The paired artifact and its admission contract below remain distinct.

## Prove before booting

Run `scripts/check-service-proofs.sh` for the proof-only gate. See
[the contract, cost results and remaining assumptions](SERVICE-PROOFS.md).
The commands below include runtime checks, not prerequisites for the proofs.

## Run locally

On a trusted Linux x86-64 host with the repository Lean toolchain, GNU
binutils, cc, Python 3 with SQLite, Bash, and x86-64 and RV64 system QEMU.
The host adapter also requires Linux pidfds, procfs, child subreaping,
`memfd_create` with sealing, and `prlimit`:

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/check-serverless.sh
python3 scripts/serverless/paired.py 41:1:01 0:1:02  # [42, 255]
private=$(mktemp -d)
python3 scripts/serverless/ingress.py "$private/account" --init-fuel 32
printf '%s\n' '{"epoch":0,"input":41,"program":"01"}' | python3 scripts/serverless/ingress.py "$private/account"
```

`scripts/serverless.sh` is the shorter build and boot check. `paired.py`
takes two input:gas:hex-program arguments. Its output is for the trusted
operator. `ingress.py` runs one lane per protected database and a constant
peer check. Never give a client control of the account path, image, checkout,
process environment or peer. Input is newline-delimited JSON, not a network
listener. Resubmit with the next epoch, not the same one. `{"epoch":1,
"cancel":true}` revokes an unused ticket, not a running process. A durable
charge precedes execution. Failure can lose a response, but does not refund
fuel or roll back an epoch. The adapter enforces a single in-flight call per
account via advisory locking and a durable 8-call burst with one token per
second, including empty calls and cancellations. One session parses up to 1024
records. Booting uses a 10-second QEMU deadline, 2 GiB address-space limit,
limited file descriptors and a bounded serial transcript. These are local
limits, not cluster-wide capacity management. A trusted supervisor must still
bound account and session creation, aggregate CPU, memory, storage and I/O.
A Linux guardian holds the lane lock until the checker or VM and adopted
children exit. Tests kill the ingress process during both stages. They do
not cover simultaneous loss of the guardian, storage rollback or power loss.
The supervisor must not kill the guardian along with the ingress process.
The patched ELF and per-stage receipt captures live in sealed anonymous memory files.
Inputs are sealed before use and output capture after child cleanup.
That avoids leaving a guest ELF behind on host death, not all host-memory,
swap or core-dump exposure.
The ctypes adapter `local.py` is a native differential harness, not isolation.

The serverless build produces `.lake/build/bin/formcheck` from the same Lean
source exercised by the interpreter. The runtime uses this compiled checker
and does not invoke Lake. Rebuild whenever the checked source or image changes.
Run `python3 -B scripts/formservice/test.py` after building to verify the
[service templates](../scripts/formservice/README.md) offline and launch the
supervisor from an isolated read-only staging tree. This does not install the
units or verify enforcement of their cgroup or mount policies by PID 1.
The review template also requires an independently protected, operator-approved
fingerprint before loading runtime code. The tests use a temporary reference,
not a signed release or operator authorization.

## Local endpoint, workload and durable state

`scripts/serverless/endpoint.py PRIVATE_ACCOUNTS` handles **one** already
connected Linux `AF_UNIX/SOCK_SEQPACKET` socket on stdin. It never binds a
listener. A trusted supervisor must accept connections, enforce a worker cap,
keep its own UID distinct from clients, and supply only protected directories.
`SO_PEERCRED` selects `<uid>.db`, never a user-controlled path. Reserve one
stable, non-recycled UID per tenant. Do not delegate sockets: identity is the
connecting process's credential, not the current sender's. Each request is
one ASCII JSON packet of at most 1024 bytes. The response is one JSON packet.
Descriptor passing, duplicate fields, oversized packets and unknown accounts
are rejected. A second packet (conventionally `cancel`) or a write-side close
while the checker or VM is running abandons that connection's request. Keep
the socket open for the reply. Cancellation can race completion. On `cancelled`
the guardian has drained the process tree, and the reservation stays spent.
This is separate from revoking an unused epoch with the first packet. The original stdin adapter is for trusted operators only.

`scripts/serverless/supervisor.py PRIVATE_ACCOUNTS --workers 2` instead
accepts a pre-bound listening `AF_UNIX/SOCK_SEQPACKET` socket on stdin. The
trusted service manager owns its directory, access permissions and finite
backlog. Give this process exclusive ownership of the listener. It accepts
only when a worker slot is free (1–8 workers, default 1), enforces a 50 s
worker deadline, and has no additional queue. A nonzero worker exit or
deadline failure stops the pool. `--requests N` drains after N accepts.
Neither UID fairness under connection floods nor an aggregate limit across
independent supervisors is guaranteed. The operator must set a service-wide
resource limit and keep the guardian lifecycle independent on shutdown.

`{"epoch":0,"hamming":["ab55","a0ff"]}` returns `{"status":"result","value":7}`.
This job counts differing bit positions between two equal-length binary
fingerprints. Both strings must be strict hex with no separators, from 0 to
31 bytes each. The host expands XOR bits least-significant first. The guest
accumulates the result, spending eight units per byte even for equal inputs.
[KDistance](../scripts/kdistance/README.md) proves the bound, exact count,
abstract charge and isolated low-body result under its entry conditions.
Tests cover all byte pairs in the host encoder and use the real authenticated
socket for maximum size, replay, malformed requests and fuel exhaustion.

The packet `{"epoch":0,"bitset":"101001"}` returns `{"status":"result","value":3}`.
Each of 0 to 255 supplied bits costs one fuel unit and becomes one NOP or
increment. The guest, not the host, computes the count. `KBitset.exact_count`
proves the encoding avoids wraparound. `X64.Guest.Low.count_isolated` proves
equal modeled responses for identical bit vectors despite differences in the
surrounding memories, epochs and tenant IDs, under the entry assumptions below.
Test against the actual endpoint and kernel with:

```sh
unset FORM_ANCHOR_ROOT  # throwaway test state only
python3 -m unittest discover -s scripts/serverless -p test_endpoint.py -v
```

Provision with `ingress.py PRIVATE_ACCOUNTS/<uid>.db --init-fuel N`. The
operator must set `FORM_ANCHOR_ROOT` to the same **independently protected,
non-rollback** absolute directory at provisioning and use. The colocated
`.form-anchors` default is for tests. Old unanchored databases are not
silently enrolled. An anchor binds the path, account ID, epoch, fuel and
rate state. It advances through a pending pair before SQLite commits, then
settles before authorization. `KReservation.safety` proves strictly increasing
authorizations and no fuel regain for the abstract protocol. The storage
assumptions in `scripts/serverless/anchor.py` are not proved. Restoring both
stores can still replay a request. Do not copy or reset anchor files to
recover access. Recover offline from an authentic matching database.

## Evidence and trusted boundary

* `KTrace.noninterference` and `KTrace.total` cover arbitrary finite histories
  of completed Form ISA guest/reset runs with trusted staging, private accounts,
  and untimed responses. `KAccess.guest_prefix` proves every guest data load is
  within the metered program and no stores occur. `reset_prefix` bounds scrub
  writes and rules out data reads. The per-PC certificates check a fixed finite
  compiled instruction list, then induct over unrestricted execution prefixes.
  Recheck time is dominated by reducing the concrete control flow, not by
  enumeration of guest inputs. `KInvoke.contract` bounds guest instructions
  by 19 per submitted byte plus 12 and proves the specified arena is cleared.
* `KAdmission.machine_safe` concerns the distinct protected slot lifecycle,
  not host authentication. The boot path uses one single-use slot per guest,
  gas plus one reserved unit, and checks a stale reserve after finish. The
  Form dispatcher saves a resumable token. Assembly handles CR3, trap frames,
  IRQ0, stacks and UART. The supervisor scrubs two contiguous private pages
  per retired job. CPU state and all host memory are not covered by that claim.
* [Static x86 translation evidence](../scripts/kpages/README.md) covers the
  pinned preboot image under `KBootPages.Walk`, including both CR3 selections.
  [Trap tests](../scripts/formboot/README.md) exercise sibling faults, return
  paths and a spinning job. Three delivered timer IRQs are not a wall-clock
  deadline. Neither test nor hash pinning proves x86 instruction refinement.
* `scripts/serverless/isolation.py` selects one TCG vCPU, no NIC, disk,
  PCI or USB, no firmware DMA, and disables memory merging. It retains
  legacy PIC and PIT with local APIC disabled. The fault and spinner gates
  use the same profile. For every paired invocation, the guardian starts QEMU
  paused, checks that same VM through a private QMP socketpair, then sends
  `cont` only for the expected accelerator, 32 MiB RAM, one CPU, exact device
  inventory, no disks or network, and disabled firmware DMA. No monitoring
  socket is published. Empty virtio transports are not attached devices.
  This trusts QEMU and its inventory reports. It does not prove IOMMU behavior,
  bare-metal isolation or runtime resistance to an administrator changing QEMU.
* [KBuffer](../scripts/kbuffer/README.md) proves per-job bounds and separation
  for a packed 256-byte buffer, including failure refunds. Its native executable
  tests are standalone. There is no user trap to call it in the paired image.
* `KWake.no_lost_wakeup` is a serialized Sys channel contract. It does not
  establish concurrent IPC correctness with interrupts enabled. The RV64
  exercises and x86-64 jobs are distinct workloads.

## Linked service gate

`check-serverless.sh` builds the paired image and checks it before testing
recovery. The same sealed descriptor is passed to the checker and QEMU. The
checker validates the image envelope, CR3s, job layout, nine function bodies
and initial dispatch records. The [linked reporting slice](../scripts/kreceipt/README.md)
checks 519 additional bytes across 12 spans. Reserved service calls use `--service-wire` to
predict the exact 119-byte UART transcript from the two bounded jobs. The
`--predict` diagnostic emits only the decoded values. Standalone `--wire` allows diagnostic gas profiles. `paired.py` requires
exit status 33, canonical fixed-width fields, exact slot order, the completion
banner, and byte-for-byte agreement with the independent Lean prediction. A checker rejection,
malformed transcript, wrong result or timeout fails the invocation. The
standalone page checker does not require request data to be a valid job.

* `Backend.X64.Service.execute` composes the safe guest run with the actual
  SysV argument and return conventions and decoder. No assumed safe body
  execution. `every_return` bounds the modeled wrapper including RET by
  `95 * length + 76` instructions and preserves the non-stack window.
* `PairedService.linked` identifies 370 invocation bytes and 100 reset bytes
  in a checked image. `PairedService.start_ok`, `same_receipt` and
  `predicted_return` connect the submitted input to the modeled wrapper for
  the ingress profile (gas equals length). Tests with shorter or longer gas
  exercise the interpreter but are not covered by that last theorem.
* `X64.Guest.Low.paired` relates the actual low user-address **body** to
  the shifted model for a permitted TLB hit. `every_return` proves the receipt
  and physical memory frame on return. This does not establish the live hit,
  instruction fetch, low-address wrapper, or preemption and resumption.
* `ServiceWire.resumed` connects the two low-address body results after
  finite interruptions to `Receipt.linkedPair` and the strict reader. It
  requires valid body entries, gas equal to length, live-state restoration,
  and the checked reporting path. It does not prove the handler implements
  those premises. `Receipt.checked_wire` assumes the serial device eventually
  becomes ready per byte. An abort and an invalid program both emit zero
  status and zero value. No timing or progress claim follows.
* `Service.noninterference` compares **untimed successful execution traces**
  with identical per-tenant input and initial account. It assumes supervisor
  staging and a valid private 1024-word reset entry. `Placement.raw_fails`
  documents why the low guest VA is not itself an x64 direct-map witness.
  `project` shifts the pointers and uses a private memory view. The physical
  equivalence of the live machine and that view is still an obligation.
* Use `python3 scripts/serverless/soak.py --boots 20 --seed 17` for the
  replayable peer-swap test. This measures serial fresh checker + QEMU boots,
  not concurrent throughput, long-lived guest reuse or a timing guarantee.

## Process and quota checks

The [related-job test](../scripts/kprocess/README.md) boots the same monitor
with a separate fixed parent/child fixture. It exercises private page clone,
generation-checked child publication, nonblocking wait, one-time reap, stale
PID rejection, owner-checked volatile storage and directed eight-byte packet
transfer. Process events use the bounded [Form UART driver](../scripts/kserial/README.md).
The pinned service image still uses the assembly UART loop. No network or disk is attached. This fixture does not add a
fork or storage syscall to the public service. `scripts/check-kvm.sh` also
runs it with hardware virtualization.

The [redo journal](../scripts/kjournal/README.md) checks a single authorized
store through ordered persistence phases and recovery using emitted objects
and temporary files. It assumes atomic commit markers and explicit persistence
barriers. It is not a guest disk driver or a substitute for the independent
account anchor. Local socket concurrency tests use distinct account roots
under the test UID, not identities from different real customers.

The [boot quota check](../scripts/kbootquota/README.md) exercises both
retirement orders against dirty memory and compares the linked service
assembly to the reviewed serialized quota lifecycle. The physical handler,
user transitions and timing are not derived from that lifecycle proof.

## Hardware-assisted acceptance (separate from production approval)

On a trusted local machine with access to `/dev/kvm`, run `scripts/check-kvm.sh`.
It rebuilds the paired image and checker, requires QMP to report KVM enabled,
checks the microvm inventory including the extra `kvmclock` device, then
uses KVM with no TCG fallback. The 20 paired boots use the same sealed
image, predictor, host limits and response oracle as the software tests.
The separate allocator fixture covers 12 ring-3 scenarios and the spinning
job's three delivered IRQs. PIT and PIC remain emulated in userspace.
This is single-vCPU virtualization, not bare-metal or deployment evidence.
The normal service remains on its restricted TCG profile without `/dev/kvm`.

## Additional hardware and staging evidence

* [Supervisor reset](../scripts/kresetlow/README.md) proves paired private-page
  erasure through the final POP for low supervisor addresses, conditional on
  the stated translation and handoff contracts. Both orders are simulated.
* [Owned map](../scripts/kowned/README.md) exercises serialized logical frame
  issue and revoke. [Partition separation](../scripts/kpartition/README.md)
  models interleaved whole calls and granted DMA windows, not an IOMMU.
* [Bounded RX](../scripts/krx/README.md) runs under TCG on anonymous pipes.
  It is not an enabled device interface in the paired service.
* `python3 -B scripts/formservice/test_review.py` checks reproducible packaging,
  staged operation and refusal to overwrite an existing review. The
  [offline archive](../scripts/formservice/README.md) is intentionally unsigned.

## Remaining release blockers

- [ ] Connect the modeled guest/ABI and reset proofs to actual loader state,
  supervisor handoffs, preemption, retirement and physical address placement.
  Include the actual accepted image and actual host-visible failure paths.
- [ ] Define the production workload ABI and implement useful sandboxed jobs,
  including data transport beyond the small packet ABI. Integrate the local
  ingress with a reviewed service manager, global resource limits and durable
  non-rollback storage. Validate end-to-end cancellation, saturation and
  recovery under the target infrastructure.
- [ ] Prove or explicitly disable additional resources: multicore scheduling,
  DMA, devices, storage, network, FP/SIMD and shared caches. Address timing and
  speculative channels with a reviewed threat model and accountable assumptions.
- [ ] Validate on target hardware, run sustained adversarial and load tests,
  verify update/rollback, monitoring, incident controls and independent review.
- [ ] Meet [release requirements](RUNTIME-RELEASE.md) with an approved target
  and evidence-bound artifact. No release, deployment or customer access until
  these conditions are discharged and explicitly authorized.
