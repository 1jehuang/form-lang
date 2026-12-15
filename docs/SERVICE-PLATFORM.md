# Paired SERVICE: x86 platform contract and evidence

**Physical deployment is blocked.** `service-xps388h-v1` is a development
check for one [freestanding paired image](STANDALONE-BOUNDARY.md). Even a
successful evidence run returns `ready: false`. There is no approval input,
firmware installer or physical boot path.

## Reproduce

From a trusted, stable checkout with Python 3:

```sh
python3 -B scripts/check-service-platform.py              # offline JSON, always exits 1
python3 -B scripts/check-service-platform.py --self-test  # offline controls, 0 on pass

# Only on the pinned Linux machine, with the Lean toolchain on PATH.
# If the unpatched template is absent, scripts/serverless.sh builds and tests it.
python3 -B scripts/check-service-platform.py --inventory
python3 -B scripts/check-service-platform.py --exercise > evidence.json
```

* The default report lists source digests and eight blockers. Each source
  observation is suppressed if its file is missing or changed. No host probe,
  Lean, generated code, guest or benchmark runs in this mode. The
  [normal proof gate](SERVICE-PROOFS.md) includes the offline self-test, which
  checks all pins, synthetic inventory drift, the original sample medians,
  malformed batches and the exact pass/fail boundary for both bodies.
* `--inventory` additionally compares live system reports and the existing
  `.lake/serverless/paired.elf` to the [reference](../config/service-platform-v1.json).
  It stages both fixed slots in memory and checks the staged hash. A mismatch,
  unavailable report or changed source fails the check. It does not boot a VM.
  `inventory.mismatches` maps each changed field to its expected and observed
  values. A discrepancy at preflight stops before builds, boots or timing.
* `--exercise` requires that match, runs the file-specific proof gate, builds
  `formcheck`, compares all 16 CPUs' cache reports and required flags to
  `Hardware.Xps388H`, boots both guests below, runs three native samples, then
  checks the inventory, source pins, checker and images again. Host drift at
  postflight adds `inventory_after` and fails the exercise. Diagnostics go
  to stderr. Live modes exit 0 only on `evidence_passed: true`. Review the
  output, including raw timings, rather than treating it as a certificate.
  The exercise requires working KVM, QEMU, GNU binutils, GCC, `prlimit`,
  procfs, sysfs, readable EFI variables and a writable private scratch area.
  It does not change CPU policy, firmware, boot variables or IOMMU settings.

## Reference and objective

The objective is correct results, retirement and isolation of a **pair** under
explicit machine preconditions. The linked case is A = increment 41, B =
decrement 0, gas 1 each. B is the ingress sentinel, not a second independent
public client. Only the two-slot dispatcher and fixed staged case are claimed
here. More general [Form lifecycle proofs](ARCHITECTURE-COVERAGE.md#native-service-lifecycle)
do not turn the binary into an arbitrary-tenant scheduler.

The observed reference is a Dell XPS 14 DA14260, board 0W09YJ A01, BIOS 1.8.2,
Intel Core Ultra X9 388H family/model/stepping 6/204/2, microcode `0x11d`.
Linux reported 16 processors, `SecureBoot=0` and `SetupMode=0`, three IOMMU
units and 28 PCI devices in 21 groups. The fingerprint covers PCI addresses,
class, vendor, device, revision and sorted group members, not serial numbers
or ephemeral group IDs. The profile pins the kernel, compiler, QEMU and CPU 0
frequency policy too. **Do not disable protections to reproduce the profile.**
A different profile needs review. These observations are not attestation,
proof of effective DMA permissions, or evidence that other cores are idle.

The contract uses Intel SDM revision 093 volumes 2 and 3A for the selected
instructions and mode transition, GNU Multiboot 0.6.96 sections 3.1 and 3.2
for header and handoff, and TI PC16550D SNLS378C for the modeled LSR/THR
interface. The precise restrictions are the Lean premises below. These
references do not assert implementation fidelity or that the XPS provides
that particular UART, legacy timer routing or a debug exit device.

## Proved, conditional on the models

Start at [ServicePlatformConsole.execute](../FormLang/Architecture/ServicePlatformConsole.lean).
It gives one paired witness with shared post-traffic RAM, linked code,
Form results and a queue observation. The component theorems quantify over
allowed inputs and device choices. This is **not** one continuous instruction
trace through reset, firmware, every interrupt and every call.

1. [ServiceDma](../FormLang/Hardware/ServiceDma.lean) models a finite sequential
   list of effective requester translations with no bypass, including reads.
   Every accepted operation excludes protected bytes in both directions.
   With the same requests and environments, memories equal outside the
   protected region give identical replies and remain equal outside it.
   `write_exclusion_insufficient` exhibits disclosure despite empty write
   ownership. The modeled handoff covers the interval from ordered loading
   until entry, not arbitrary device interference throughout execution.
2. [ServicePlatform](../FormLang/Architecture/ServicePlatform.lean) starts with
   arbitrary initial RAM, applies the four staged `PT_LOAD` spans, and admits
   that traffic protecting `[0x100000,0x800000)`. Reapplying the loader is
   the identity on surviving memory, without assuming zero-filled holes.
   `isolated` covers either tenant from the specified cold CPL3 state after
   any translation-only history, including cache hits, faults and A/D updates.
   A successful modeled read/write translation below `KBASE` cannot name a
   peer-private byte. This is not a theorem about every physical access.
3. [ServiceModeSwitch](../FormLang/Architecture/ServiceModeSwitch.lean) checks
   the first 57 bytes at `0x100010` through the far jump. Assume flat 32-bit
   protected CPL0 entry with paging off, legal control/MSR operations,
   PAE, long mode and NX support, successful stable fetch and descriptor
   accesses, and no intervening event. The projection computes IF/DF clear,
   CR4 = 32, CR3 = `0x103000`, LME/NXE in the EFER write, PG/WP/TS in CR0,
   and transfer to `8:0x100049`. `ServicePlatform.enter` checks the actual
   descriptor words, target mapping and its first four bytes. Neither the
   identity of the loader nor the legality of every hardware transition is proved.
4. [ServicePlatformCode.linked](../FormLang/Architecture/ServicePlatformCode.lean)
   ties every paired Form action to its generated procedure and exact bytes at
   the loaded physical address. [ServicePlatformRun](../FormLang/Architecture/ServicePlatformRun.lean)
   reconstructs both jobs and three credits per slot. Every modeled native
   execution for those jobs retires with 42 and 255 respectively. The separate
   loaded trace includes restores, voluntary yields, both guest paths, private
   scrub, dispatch and receipts. The immediate-ready witness bounds selected
   slices at 24,855 instructions, not all boot, interrupt, or I/O work.
   Form logical job memory is distinct from the x86 byte memory.
5. [ServicePortLog.read_cursor](../FormLang/Architecture/ServicePortLog.lean)
   derives the first-ready cursor from the decoded row instructions. Both
   52-byte rows and the monitored 15-byte DONE suffix share one LSR stream.
   Assuming THRE within every `B` consecutive samples, all matching modeled
   [device attempts](../FormLang/Architecture/ServicePlatformUart.lean) from
   an empty queue produce the exact 119 bytes after 119 to `119*B` status
   reads. A matching attempt sequence exists. Without readiness, any timeout
   prefix of this stream is refused at **every** status. A successful release
   requires the exact transcript and status 33. The bounded monitor does not
   implement a timeout in the assembly loop. Queueing is not wire delivery.
6. Separately, [ServiceIrq](../FormLang/Hardware/ServiceIrq.lean) requires a
   pending timer in each `P` observations, enabled while pending, no lost latch
   and no `D+1` consecutive eligible bypasses. Without fairness, starvation
   is possible. Given distinct ordered service charges for vector 32 while
   unfinished, [ServicePlatformRun.timer](../FormLang/Architecture/ServicePlatformRun.lean)
   proves both slots retire over a `6*(P+D)` observation window. The
   [six-call witness](../FormLang/Architecture/ServiceTickWitness.lean) uses
   alternating callers and separately supplied normalized frames with
   `P=1, D=0`. These are sampled decisions, not physical edges, CPU cycles
   or elapsed time. Physical routing and charging remain premises.

## Observed, not proved

On December 15, 2026 UTC the integrated check passed the transitive axiom
audit of 736 SERVICE proof roots, the separate pilot audit, file comparisons
and mutation tests. Both template and staged image have 105,836 bytes. The
[guest check](../scripts/service-platform/guest.py) uses fresh disposable
accounts and anchors. It runs real ingress, the SERVICE checker and the
normal guardian with TCG and KVM (userspace IRQ chip, no fallback). Each
launch compares both consumers' sealed image identity and digest. Prelaunch
QMP checks include the accelerator, one vCPU, 32 MiB and device inventory.
Both produced identical canonical 119-byte transcripts, status 33, result 42
and sentinel 255. Both refused a replay without another launch. This tests
neither crash durability nor bare-metal boot. The checker, OS, toolchain,
emulator and the trusted checkout are not independently verified by hashes.

The only performance comparator is the [original three runs](../scripts/service-platform/xps388h-v1-samples.json)
of the same two user-mode bodies on this reference. No optimality claim is
made against other binaries or machines. The [harness](../scripts/service-platform/sample.py)
checks linked symbol sizes and bytes against the template before timing
(`form_invoke`: 370 bytes at file offset `0x19050`, `form_reset`: 100 at
`0x1cb0`). It pins only the process to CPU 0 and measures warmed batches with
`CLOCK_MONOTONIC_RAW`. Each process measures 51 batches per body, 4,096 calls
each. The invocation uses 64 repetitions of `[1,0,2,1]` on 224 and checks 32,
unchanged program and guards. The reset dirties 1,024 words once per batch,
then repeatedly scrubs the hot arena and checks zeroes and guards at the end.

| Batch duration in ns | Original median | Maximum accepted | Integrated run |
| --- | ---: | ---: | ---: |
| invoke256 | 1,790,039 | 2,237,548 | 1,740,116 |
| reset1024 | 2,260,427 | 2,825,533 | 2,253,667 |

Each figure uses the median of three process medians. Either result more
than 25% above its reference fails, with no fastest-run selection, retries
or automatic baseline updates. This is an empirical drift alarm. Contention,
frequency, temperature and harness overhead can affect it. It measures
neither whole-service latency nor worst-case time. A passing result is not
evidence of a speedup.

A later check on the same host refused the comparison before launching either
guest: `cpu0.energy_performance_preference` was `performance` instead of the
reference `balance_power`. This is environment drift, **not** a measured
slowdown. No power policy or baseline was changed to make the check pass.

## What remains to establish

The eight physical blockers are deliberately independent of these successes.

| Boundary | Still required |
| --- | --- |
| One CPU | Quiesce secondary cores and siblings through boot, wake and reset, or prove a concurrent model. |
| Boot trust | Authenticate firmware, loader and image. Establish the actual memory map, entry preconditions and continuous fetch, privilege and fault refinement. |
| DMA | Establish all effective read and write domains with no bypass from early boot through teardown, including peer transfers. |
| Interrupts | Validate routing, timer progress, ordered charges, nesting, faults, NMI and firmware intervention. |
| Device ownership | Provide exclusive devices and authenticated request, response and failure handling. Replace the emulator-only port `0xf4` completion. |
| Resets | Establish recovery, durable accounting, rollback prevention and erasure before reuse, including device buffers. |
| Timing and speculation | Review timing, shared resources and transient execution. The bitset work count can disclose population. |
| Review | Review the entire artifact, reference worlds, observers, competitors and unresolved assumptions independently. |

See [proof scope](SERVICE-PROOFS.md) and [release criteria](RUNTIME-RELEASE.md).
No SERVICE entry has been added to the runtime policy registry.
