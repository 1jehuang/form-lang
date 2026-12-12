# Independent Form serverless kernel: development only

**Do not use this image for production or customer data.** The paired x86-64
QEMU image runs two bounded bytecode jobs, not arbitrary binaries or Linux
applications. A job starts with a byte accumulator. Each byte is a no-op
(`00`), wrapping increment (`01`) or wrapping decrement (`02`). All other
values are invalid. The maximum length and guest gas are both 256. This is a
real request, dispatch and retirement path with a deliberately small language.

## Run locally

On a trusted Linux x86-64 host with the repository Lean toolchain, GNU
binutils, cc, Python 3 with SQLite, Bash, and x86-64 and RV64 system QEMU:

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
fuel or roll back an epoch. Linux `prlimit` is required. The adapter enforces a single in-flight call per
account via advisory locking and a durable 8-call burst with one token per
second, including empty calls and cancellations. One session parses up to 1024
records. Booting uses a 10-second QEMU deadline, 2 GiB address-space limit,
limited file descriptors and a bounded serial transcript. These are local
limits, not cluster-wide capacity management. A trusted supervisor must still
bound account and session creation, aggregate CPU, memory, storage and I/O.
The lock does not fence a VM orphaned by an uncatchable host crash.
The ctypes adapter `local.py` is a native differential harness, not isolation.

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
* `KWake.no_lost_wakeup` is a serialized Sys channel contract. It does not
  establish concurrent IPC correctness with interrupts enabled. The RV64
  exercises and x86-64 jobs are distinct workloads.

## Remaining release blockers

- [ ] Carry one invocation proof through x86-64 lowering and encoding, including
  ABI, byte ranges, loader, supervisor state, interruption and retirement.
  Include the actual accepted image and actual host-visible failure paths.
- [ ] Define the production workload ABI and implement useful sandboxed jobs,
  authenticated ingress, per-tenant concurrency and wall-time limits, bounded
  response queues, crash recovery, rate limits and cancellation in flight.
- [ ] Prove or explicitly disable additional resources: multicore scheduling,
  DMA, devices, storage, network, FP/SIMD and shared caches. Address timing and
  speculative channels with a reviewed threat model and accountable assumptions.
- [ ] Validate on target hardware, run sustained adversarial and load tests,
  verify update/rollback, monitoring, incident controls and independent review.
- [ ] Meet [release requirements](RUNTIME-RELEASE.md) with an approved target
  and evidence-bound artifact. No release, deployment or customer access until
  these conditions are discharged and explicitly authorized.
