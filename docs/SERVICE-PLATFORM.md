# Paired SERVICE: guest boundary and platform checks

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

**The guest is freestanding. The service is not.** Use [SERVERLESS](SERVERLESS.md)
for the Linux entry point and [service proofs](SERVICE-PROOFS.md) for the Lean
contracts. These are development checks. Do not use customer data or boot this
image on physical hardware. Even passing evidence leaves `ready: false`.

| Image | Work per boot | What remains outside |
| --- | --- | --- |
| `paired.elf` | Two preloaded jobs. Public ingress pairs one request with a fixed sentinel, not another client. | Linux authenticates, reserves, stages, launches and accepts the result. |
| [Mailbox pilot](SERVICE-PROOFS.md#volatile-mailbox-pilot) | Startup probes, embedded calls and a six-frame serial window on one reused arena. | A trusted peer, volatile state only. No release command uses this fixture. |
| [Form Kernel](RESIDENT.md) | New batches on one fixed ELF, with slot reuse and shutdown. | Host authentication and durable reservations. See [kernel operations](RESIDENT.md#package-and-media). |

## Standalone boundary

1. Trusted Linux ingress maps peer credentials to an account and holds the
   lane lock. It commits epoch, fuel and rate state using SQLite and a
   separate protected anchor **before execution**. A lost reply is not a
   refund. Never roll the anchor back with SQLite. The host epoch is not
   the guest's single-use slot epoch.
2. [paired.boot](../scripts/serverless/paired.py) fills two little-endian
   259-word arrays at file offsets `0x8000` and `0x12000`: byte input,
   length, gas and 256 zero-padded opcode words. Ingress requires full gas
   (length ≤ 256) and B = decrement 0 with gas 1. The host seals a private
   memfd. The [checker](../scripts/kpages/check.py) verifies the loader
   envelope and runs `formcheck --service-wire` on the staged bytes.
   The unpatched template itself does not pass `--service-wire`. `--wire`
   alone permits other gas values and is diagnostic only. The guardian
   bounds each process and passes the same sealed image to a fresh
   VM as `-kernel`. Neither the checker nor the native `form.so` harness is
   the guest.
3. [boot.S](../scripts/formboot/boot.S) enters via Multiboot v1, not reset.
   The [lifecycle hooks](../scripts/serverless/lifecycle.inc) initialize two
   257-unit rows and reserve `gas + 1` per job at epoch zero. At ring 3 the
   [shim](../scripts/serverless/payload.inc) yields via `INT 128`, calls
   `form_invoke`, publishes its result and exits via `INT 129`. These are
   local gates, not Linux syscalls. Retirement resets and checks 1,024
   private words, settles the row at epoch one and tests stale rejection.
4. No selected job means DONE, not receive. COM1 polls for transmit
   readiness. The host requires exit status 33 **and** the predicted
   119 bytes: two ordered 52-byte records followed by `FORM BOOT DONE\n`.
   B must return 255. A fresh request requires another launch.

To inspect the pinned template, use `readelf -hlW`, `nm -n` and `objdump -D`
(the console is in `.data`). Expect ELF32 i386 `EXEC`, four `PT_LOAD`s and
`GNU_STACK`, no interpreter, dynamic segment or undefined symbols. The
Multiboot header is at file `0x1000`. Decode `_start` at `0x100010` as i386,
then `8:0x100049` as x86-64. The zero-next branch at `0x100331` targets
`0x101044`. Debug OUT at `0x101068` writes 16 on success or 17 on failure
to QEMU port `0xf4`. A following HLT is neither a receive loop nor a
physical shutdown guarantee.

## Offline checks

Run from a trusted checkout. The [platform checker](../scripts/check-service-platform.py)
needs only Python 3 for these modes. Neither probes the host.

```sh
python3 -B scripts/check-service-platform.py --self-test
python3 -B scripts/check-service-platform.py  # JSON report, intentionally exits 1
```

The self-test checks source pins, simulated inventory drift, the sample
medians and refusal thresholds. The report suppresses an observation if its
source is missing or changed. Review drift before changing any pin.

To test the [single-boot boundary](../scripts/check-standalone-boundary.py)
without QEMU, use Linux x86-64, Bash, pinned `./form` and Lean, GNU binutils
and coreutils, Python 3.11+ with SQLite, procfs, sealable memfds and private
scratch space:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build formcheck FormLang.Backend.X64 FormLang.Sys.KGuest \
  FormLang.Sys.KAdmissionX64 FormLang.Sys.KScrub FormLang.Architecture.BootDispatch
scripts/check-standalone-boundary.py
# Alternatively, inspect an existing unpatched template instead of relinking:
scripts/check-standalone-boundary.py .lake/serverless/paired.elf
```

The default [rebuilds and links the nine Form objects](../scripts/serverless/objects.py)
in a temporary directory, checking the emitted ISA contracts and full object
references. Both modes check the original
SHA-256 and linked landmarks, then use disposable accounts and real admission
for two requests and two rejected replays. Expect two checked launch requests
and answers 42 and 43. **Zero boots**: the interceptor supplies synthetic
status and receipts. This tests neither the guardian nor storage durability.

## Collect reference evidence

Only on the [pinned Linux profile](../config/service-platform-v1.json), with
an existing unpatched template. `scripts/serverless.sh` builds it if needed
and **runs native code and QEMU**. In addition to the offline prerequisites,
use the pinned compiler and QEMU, working KVM, pidfds, `prlimit`, sysfs and
readable EFI variables. Keep the checkout stable and reports private.

```sh
python3 -B scripts/check-service-platform.py --inventory
python3 -B scripts/check-service-platform.py --exercise > evidence.json
```

* `--inventory` checks both original and staged hashes and compares host
  reports without booting. The reference is a Dell XPS 14 DA14260, BIOS
  1.8.2, Core Ultra X9 388H, microcode `0x11d`. It pins kernel, tools,
  CPU policy, EFI state and PCI/IOMMU topology, not effective permissions.
  Inspect `inventory.mismatches`. `performance` instead of `balance_power`
  on CPU 0 is environment drift, not a slowdown. **Do not disable protections
  to match the reference.**
* `--exercise` refuses preflight drift before builds or launches. It adds
  the [file proof gate](SERVICE-PROOFS.md#development-gate), `formcheck`,
  CPU cache/flag comparisons, [real ingress](../scripts/service-platform/guest.py)
  on TCG and KVM (userspace IRQ chip, no fallback), then native samples.
  Each VM must pass prelaunch inventory, consume the checked descriptor
  and return 42/255. Ingress must reject replay without relaunch. Sources, checker,
  images and host are rechecked. Inspect `inventory_after` if present.
  Live modes exit 0 only for `evidence_passed: true`, not release approval.

The [sampler](../scripts/service-platform/sample.py) verifies linked body
bytes against the template. On CPU 0 it times 51 warm batches of 4,096
calls per body per process with `CLOCK_MONOTONIC_RAW`. `invoke256` runs
`[1,0,2,1]` repeated 64 times on 224 and checks 32. `reset1024` dirties
once per batch then repeatedly scrubs the same hot arena. Both check guards.
Compare the median of three process medians to the [original samples](../scripts/service-platform/xps388h-v1-samples.json).

| Body | Baseline ns/batch | Maximum accepted (+25%) |
| --- | ---: | ---: |
| invoke256 | 1,790,039 | 2,237,548 |
| reset1024 | 2,260,427 | 2,825,533 |

Either excess fails. No retries, fastest-run selection or automatic updates.
This detects drift in two user-mode bodies, not service latency, worst-case
cycles or optimality against other machines or binaries.

## Physical release blockers

The [XPS verification map](XPS-VERIFICATION.md#separate-decision-physical-service)
separates software work from the physical evidence needed for each row.
These blockers concern the paired guest, not the returning EFI probe.

`service-xps388h-v1` targets correct results, retirement and isolation for a
pair. It references Intel SDM rev. 093 volumes 2 and 3A, GNU Multiboot
0.6.96 sections 3.1 and 3.2 and TI PC16550D SNLS378C. Neither the inventory nor the
[model](SERVICE-PROOFS.md#machine-assumptions) establishes physical fidelity.
All eight blockers require independent evidence:

| Boundary | Required before release |
| --- | --- |
| One CPU | Quiesce other cores and siblings through wake and reset, or prove concurrency. |
| Boot trust | Authenticate firmware, loader and image. Verify memory map, continuous fetch, privilege transitions and faults. |
| DMA | Mediate all masters, reads and writes without bypass from boot through teardown. |
| Interrupts | Validate routing, progress, ordered charging, nesting, faults, NMI and firmware intervention. |
| Devices | Own the devices, authenticate traffic and replace emulator-only debug exit with bounded completion and failure handling. |
| Resets | Recover durable epochs and reservations without rollback. Scrub before reuse, including buffered traffic. |
| Observers | Review [permitted disclosures](SERVICE-PROOFS.md#observer-policy), contention, clocks, caches, SMT and speculative execution. |
| Review | Independently review the whole artifact, allowed environments, comparisons and [release criteria](RUNTIME-RELEASE.md). |
