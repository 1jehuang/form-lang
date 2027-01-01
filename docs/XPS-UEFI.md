# XPS: a returning Form EFI probe and a separate OS event relay

**These are two applications with a shared scanner, not a firmware-to-Linux
handoff.** Native Form verifies both linked programs under the
[architectural and service contracts](XPS-VERIFICATION.md#where-the-software-proof-stops).
The Linux and virtual firmware runs below are observations. They do not
establish a physical Dell firmware return, silicon conformance or release
readiness.

For the separate interactive application with MP Services, graphics and
read-only NVMe, see [Form Workbench](XPS-WORKBENCH.md).
For the separate supervisor boots, see the [diskless Arch console](XPS-ARCH.md)
and [external-media Linux comparison](XPS-LINUX.md).

## Reproduce

Run from a trusted checkout on x86-64 Linux as an ordinary user. The
checked-in native checker is the only proof checker required.

```sh
sha256sum -c bootstrap/form.sha256

# Optional individual declarations. No image execution or guest launch.
./form --check scripts/xps/Layout.form
./form --check --kind rows FormLang/XpsPage.form
./form --check FormLang/XpsScanCall.form
./form --check FormLang/XpsLoadedOs.form
./form --check FormLang/XpsInstall.form
./form --check FormLang/XpsEfi.form

# Fresh PE, ELF twin and relay. All native byte receipts and controls.
# Despite its historical name, this includes BOTH callers, without running them.
python3 -B scripts/xps/check.py --scanner-only

# Repeat the proofs, then run synthetic fixtures, Linux, Form Kernel on
# TCG, and two disposable OVMF VMs. No XPS or KVM needed.
python3 -B scripts/xps/check.py --portable
```

The [gate](../scripts/xps/check.py) needs Python 3, Bash, Clang,
`lld-link`, GNU binutils with PE support, `cc` and zlib headers.
`--scanner-only` neither collects a host map nor reads a firmware image.
Guest runs additionally need mtools, QEMU x86-64 and
`/usr/share/edk2/x64/OVMF.4m.fd`. They build [Form Kernel](../scripts/kernel/build.sh)
and its launcher in a private temporary tree. Only public synthetic
records enter a guest. OVMF uses a disposable read-only FAT image, no
host disk, network or persistent variable store. The gate checks the EFI
file before and after both boots. No mode installs the probe or changes
boot settings.

For the CPU and topology comparison **alone**, use
`python3 -B scripts/xps/hardware.py` on the reference XPS with all 16
logical CPUs available. It temporarily binds its own thread and restores
its affinity, reads public Linux CPU/cache, DMI, EFI width, PCI and group
metadata and exercises private user-space buffers. It needs GNU binutils
and private executable scratch space, not KVM, a firmware map, MMIO,
raw storage, an EFI call, a reboot or a change to the boot menu. It is
not a generic eligibility checker: unexpected reference state is an error.
The reference XPS reported `embedded_cpuid_passed: 16` and
`external_cpuid_refused: 16`. Both results concern CPU predicates only.
The former is not an observation of firmware entry, memory reservation,
keyboard, panel or interrupt support. The latter pertains to the external
test transport, not the self-contained RAM console.

The **separate reference-machine mode**, `python3 -B scripts/xps/check.py`
with no flag, additionally collects private Linux observations, runs KVM
as well as TCG and checks the [XPS CPU profile](INTEL-SDM-COVERAGE.md#xps-388h).
It requires the reference environment, access to all 16 logical CPUs,
readable DMI, EFI platform size, Linux firmware memory intervals, cache
and PCI/IOMMU topology, and working KVM. There is no KVM fallback. Do
not confuse a portable run with a repeat of that measurement.

## What the application does

[Probe.form](../scripts/xps/Probe.form) checks bounded system and boot
services table headers, including CRCs. After validation it calls
`GetMemoryMap` once into its own 64 KiB buffer. For a valid map it
reports the CPU signature, row count, descriptor stride and eligible page
count using `OutputString`, then returns. A failed call is not retried.
The probe never exits boot services, allocates a described page or
dereferences a physical address from the map.

[Map.form](../scripts/xps/Map.form) accepts an aligned, complete version-1
snapshot with 1 to 1,024 descriptors, each at least 40 bytes, and rejects
zero-length, misaligned, overflowing or overlapping physical ranges.
Descriptor order is irrelevant. [XpsPage.form](../FormLang/XpsPage.form)
selects type 7 with the runtime bit clear, clipped to `[1 MiB, 4 GiB)`.
The low 32 bits of the result give the least eligible 4 KiB page number.
The high 32 bits count **all** eligible pages, not a contiguous extent.
Zero means no eligible page. All ones means invalid input. Even a successful
answer is a snapshot, not authorization to use memory.

[Handoff.form](../scripts/xps/Handoff.form) is a **separate** unprivileged
ELF entry, not a service called by EFI. It reads one length-prefixed map
of 48-byte rows and requires EOF. It calls the linked `mapSummary` and
rejects a bad frame, invalid map or empty result without writing a reply.
For a positive result it opens a fresh nonblocking, non-semaphore `eventfd`,
checks `poll` before the write, after it and after a full read (not ready,
ready, not ready), compares the word, closes the descriptor and writes the
eight bytes read to stdout. The gate checks the direct jump to `mapSummary`.

## Portable verification on December 19, 2026

Both normal gates passed on freshly linked artifacts. The isolated inputs
matched commit `c14c84e7`, including its pinned checker. The eight
[native receipt counts](XPS-VERIFICATION.md#reproduce-the-scanner-receipt-without-booting),
architecture profiles, EFI, shared text and relay hashes matched between
`--scanner-only` and `--portable`. This run used public data only. It did
not repeat the private XPS or KVM measurements below.

* The native test double completed **150 EFI entries**. The public
  five-row frame yielded `0x0000000400000100`. Form checked all 64 reply
  bits against the observed Linux response (231,864 actions, 823 declarations,
  477 theorems). The altered observations and wrong witness were refused.
* The same relay passed ten cases on Linux and ten on Form Kernel under
  TCG, including the 1,024-row limit, truncation, extra bytes, overlap
  and empty selection. Both ABI probes passed.
* Each TCG/OVMF VM printed one report followed by the boot manager menu.
  The 256 and 384 MiB runs both reported CPUID `0x663`, 105 rows and
  stride 48. Eligible pages rose from **53,147 to 85,915**, exactly 32,768
  additional pages. This is evidence of a virtual firmware return only.
* The EFI file (6,144 bytes), shared text, relay (85,352 bytes), OVMF
  and ABI probe reproduced the hashes below. The checker and guest
  kernel differed from the earlier run. Their SHA-256 values here were
  `8ee14df0cfb05dfef1e1a2232416866dedeba1465e16384dc12545fa0530b3c8`
  and `f408b34fed6009b4d74c89cddac78eb4f8ccd80f832aa9b2468d00d0792151d9`,
  respectively.

In six additional Linux observations outside the portable gate, the
same relay hash processed the public five-row frame. These used a
private pipe or temporary file and limits in the individual child only:

| Input or condition | Observed status and stdout |
| --- | --- |
| Twelve separately drained pipe writes followed by EOF | 0, exact eight-byte word |
| Only descriptors 0, 1 and 2 available (`RLIMIT_NOFILE=3`) | 1, no output |
| `RLIMIT_FSIZE` of 1, 3 or 7 bytes on file-backed stdout | 1, exactly the corresponding reply prefix in each case |
| Same file limit of 8 bytes | 0, exact eight-byte word |

The short writes illustrate why exit 1 does not imply an empty output.
They do not establish general kernel behavior or service progress.

## Evidence on the reference laptop

Run on December 18, 2026, on a Dell XPS 14 DA14260, Core Ultra X9 388H,
BIOS 1.8.2, microcode `0x11d`. The observations below are not requirements
to downgrade firmware or change any protection.

* The [Linux harness](../scripts/xps/native.py) ran 320 leaf cases on each
  of CPUs 0 through 15, **5,120 calls** in total. It restored its original
  CPU affinity. The [EFI test double](../scripts/xps/fixture.c) exercised
  198 entry calls, including bad tables, failed services, shuffled maps,
  overlapping records and the exact buffer and descriptor limits.
* Of those entries, 48 used the same 21 intervals from `/sys/firmware/memmap`
  at strides 40, 48 (reversed) and 64 on each CPU. The harness converted
  inclusive Linux ends to lengths, `System RAM` to type 7, all other types
  to 0, and runtime bits to 0. This does **not** recover original EFI attributes
  or measure free RAM. All 48 native packed words agreed. Native Form
  checked the minimum and **430,991 distinct eligible pages** on these
  rows.
* The host fed the reversed 21 rows through a pipe to the Linux relay. Its
  eight-byte reply matched the native scan. The generated Form proof checked
  all 64 bits, not just the population. The temporary proof source and
  frames contain private values. Neither physical ranges nor the packed
  reply are included in the JSON report or sent to a guest.
* The [hardware harness](../scripts/xps/hardware.py) checked 60 CPUID/sysfs
  cache records, seven L2 groups, 46 physical and 48 linear address bits,
  128 feature keys and 512 actual `VPADDQ` calls against the checked
  [lane program](../scripts/xps/Lanes.form). The 2,048 slot checks and
  21,260 page walks used **private synthetic tables**, not the active CR3.
* All 784 ordered PCI-function pairs matched the reported partition of
  28 functions into 21 groups, four shared, with three reported IOMMUs.
  This is a read-only inventory check, not a test of DMA permissions.
* The same relay ELF passed ten public cases on each of Linux, Form Kernel
  on KVM and Form Kernel on TCG. These include the five-row fixture, the
  1,024-row limit, truncation, surplus input, bad lengths, overlap and an
  empty selection. The [ABI probe](../scripts/kernel/Probe.form) also
  passed on all three, including a page boundary, poll, fork and pipe.
* QEMU 11.1.4 with OVMF printed one report followed by the firmware boot
  manager menu in each VM. Both accelerators reported 105 descriptors of
  48 bytes. Adding 128 MiB added exactly 32,768 eligible pages in each case.

| OVMF execution | CPUID.1:EAX | 256 MiB pages | 384 MiB pages |
| --- | ---: | ---: | ---: |
| KVM, host CPU | `0xc06c2` | 53,147 | 85,915 |
| TCG, virtual CPU | `0x663` | 53,147 | 85,915 |

These SHA-256 values are from the **December 18, 2026** LLVM 21 and
portable LLVM 23 runs, not pins for a new build. Portable mode used
the public five-row receipt, ran 150 EFI fixture entries, 20 relay cases
and two ABI checks, and repeated both TCG firmware observations.

| Input or result | SHA-256 |
| --- | --- |
| `form` | `d59cd88e9c1a629da63174a502d3b2dda41a3a8e747229365b39b2cb37d16733` |
| OVMF | `8985ccc0468b62b941acc9162a9088f28b9d5679fffb6c4f31e828d6442b0476` |
| EFI application | `2be92d5c2bea9a14675db3e041c539b34dcd967413ac7e5215356d0e6bf6fba5` |
| Executable text | `8e0870e3038dda7413d9e4e3a32bcd7d3443ce886a7230695c5a79a84e858658` |
| Event relay | `493afec1259c3f3c0429c541da189303970af7582198f9958e3c6798ff43258a` |
| Form Kernel ELF | `883ebce0372ef7f0f76ef6fa1b2cbe1e0ab57eb4424c34be96b13a88b8c31426` |
| ABI probe | `ea6aaa8251912a6399f44c720fe3960edb1a1bc48762963b067ea29b527b8768` |

## Native Form proofs

The [verification map](XPS-VERIFICATION.md) explains the exact model,
preconditions, branch proofs, entry observations and linked-code inventory.
In particular:

* **Scanner and selector.** [`XpsMap`](../FormLang/XpsMap.form) proves
  termination and the two scanner loops. [`XpsExact`](../FormLang/XpsExact.form)
  separates valid empty and positive summaries from all 13 rejection
  paths. [`XpsLeafBound`](../FormLang/XpsLeafBound.form) proves register
  execution and equivalence to the reflected selector over scanner
  arguments. [`XpsScanCall`](../FormLang/XpsScanCall.form) supplies the
  actual nested execution to the callers. The gate checks **1,069 and
  243 bytes** together, not just a selector object hash.
* **OS entry.** [`xrLoaded`](../FormLang/XpsLoadedOs.form) and
  [`xrRelayTotal`](../FormLang/XpsOs.form) cover **1,171 bytes**, from
  `_start` to syscall 60. This includes short input reads, exact EOF,
  the scanner result, counter transaction, close, stdout and the five
  [exit cases](XPS-VERIFICATION.md#os-reply). Poll and transfer failures
  are explicit. No automatic retry or rollback is promised.
* **EFI entry.** [`xpEfiTotal`](../FormLang/XpsEfi.form) covers **1,867
  bytes** and the gate independently quotes the 37 bytes of the installed
  NUL-terminated banner. It checks both table validations and CRC loops,
  map acquisition, scan, quotient, CPUID-dependent output, decimal digits,
  bounded CHAR16 stores, [status forwarding and return](XPS-VERIFICATION.md#returning-efi-application).
  The observation is an attempted string and a returned status, not a
  guarantee of visible screen output.
* **Resources.** [`xpInstall`](../FormLang/XpsInstall.form),
  [`xlSeal`](../FormLang/XpsSites.form) and [`xsSeal`](../FormLang/XpsFrames.form)
  check operation and address facts, seven PC-relative instructions,
  ten local frame bounds and stack paths. Reserve at least 352 bytes
  below incoming RSP for the relay or 456 for EFI, **plus** space for
  external service and asynchronous activity where applicable.
* **Rows.** [XpsFold](../FormLang/XpsFold.form) accounts for overlap even
  for ignored ranges. [XpsTrace](../FormLang/XpsTrace.form) proves existence
  for guarded input histories in any order and correctness of every
  successful trace. [XpsBridge](../FormLang/XpsBridge.form) turns a checked
  ordered [receipt](../FormLang/XpsSnapshot.form) into the corresponding
  scan in reverse order, including every skipped row.
* **Buffer.** [XpsBuffer](../FormLang/XpsBuffer.form) proves cursor progress,
  exact end and full-width reads at offsets 0, 8, 24 and 32 given a stable,
  mapped buffer, exact division, stride at least 40 and no pointer wrap.
  The gate checks the [UEFI field layout](../scripts/xps/Layout.form).
  It does not prove that a firmware pointer is mapped or valid.
* **Event.** [XpsEvent](../FormLang/XpsEvent.form) proves that
  `count * 2^32 + first` is at most `2^64 - 2`, so it cannot be the
  all-ones sentinel. For a nonempty scan `pageHandoff` constructs a
  successful modeled transfer. `pageDelivered` proves that every such
  transfer decodes to the original fields and leaves the counter at zero.
  This assumes a fresh, exclusive ordinary counter, successful full-width
  operations, and no intervening writer, reuse or cancellation. It is not
  a proof of `poll`, scheduling or [kernel eventIO](../scripts/kernel/Event.form).
* **Readback.** [XpsReply](../FormLang/XpsReply.form) proves the numeric
  value of concatenating the fields. `pageReadback` combines the checked
  row receipt, positive count and separately encoded reply. `xReadbackSound`
  exposes the round trip and decoded summary. The [producer](../scripts/xps/snapshot.py)
  supplies proof terms, not axioms. Correct observation, normalization,
  byte order and transcription of the inputs are still required.
* **CPU, paging and devices.** The [hardware profile](../scripts/kernel/XpsHardware.form)
  requires 40 word-result proofs and 11 checked flows. The three raw
  routines (CPUID, conditional XGETBV, VPADDQ) are separate trusted
  interfaces in [XpsRaw](../scripts/kernel/XpsRaw.form), with a checked
  reply layout and a fixed instruction and effect record. The diagnostic
  requires the pinned architecture-2 assembly sets for this profile and
  [device grouping](../scripts/xps/XpsDevices.form). It checks the entire
  assembly inventory and hashes of all four outputs, then the complete
  shared object before loading it. The reference toolchain, these reviewed
  hashes and the correctness of the observations remain trusted.
* **External transport exclusion.** The integer predicate for the external CPUID tests in
  the pinned [test entry](../scripts/kernel/EfiEntry.form) is compared with
  an independent reference on a synthetic passing case and its 192
  one-bit neighbors. Synthetic inputs never authorize vector operations.
  The diagnostic carries ECX from leaf 1 into the vendor query, as the
  loader does, and repeats each sample while pinned. Both carriers require
  RDRAND, the extended features leaf, NX and SYSCALL. The entry records
  the vendor match separately. [Carrier selection](../scripts/kernel/EfiStation.form)
  requires that match only for the fixed-length external transport.
  For each sampled leaf `0x40000000`, [xeVeto](../scripts/kernel/XpsVeto.form)
  uses a differing EBX, ECX or EDX bit to rule out the equal path in the
  [checked plan](../scripts/kernel/XpsQueryPlan.form) for any remaining
  inputs, assuming sound equality branches. The projected features and
  veto are checked in Form; changing the theorem's subject to the TCG
  signature must fail. The correspondence to EFI's assembly is a reviewed
  comparison, not a proof of firmware execution. No CPU result authorizes
  installation. This is separate from the returning scanner.
* **Group boundary.** The
  [group policy](../scripts/xps/Isolation.form) forbids split grants and
  admits the intersection of the requests of all members. `dPrivate` and
  `dReadFrame` protect unrequested locations from changes and direct reads
  **if every transaction is mediated** under stable identities without
  aliasing, stale traffic or bypass. The [pinned procedure profiles](FORM-LANGUAGE.md#checking-a-system-against-an-architecture)
  check source closure, calls and effects. They do not prove raw machine
  instructions or hardware enforcement.

## Independent checks and controls

The native gate compares **3,200 shared bytes** in PE `.text` and both
ELF `.formcode` sections. Execution modes compare the loaded Linux twin
as well. Separate checks bind the full selector object, four adapter
spans, their direct targets, the OS tail jump, load records and the one
PE data relocation. Exact literal receipts are checked by `form` with an
empty `PATH`. A proof frame is the checked term-action stream, not an
independent verifier or an execution trace. The [frame limits](FORM-HOST.md#limits-and-trust)
are separate from the scanner's 1,024-row limit.

* A negative proof must fail at the intended declaration, not merely
  produce some error. [Scanner controls](../scripts/xps/scan.py) flip 12
  scanner bytes and four selector bytes, shift four symbols, truncate a
  quote and assert a false sentinel equality. The selector edits fail at
  `linkedScanner`, before the final port theorem.
* [Caller controls](../scripts/xps/clients.py) change seven relay and nine
  EFI bytes, both ends of the banner, a local allocation and displacement,
  a PC and a long displacement. They also test an incorrect decimal
  place, `SHR 31` instead of `SHR 32`, and a service-status branch changed
  to success. Seven damaged ELF records or load bytes are rejected. The
  [image gate](../scripts/xps/check.py) separately mutates the PE headers,
  code, pointer, banner, relocation and adapter bytes. No mutated executable
  is run.
* In execution modes, the [snapshot checker](../scripts/xps/snapshot.py)
  requires matching native declaration transcripts from the object and
  frame jobs. It checks all 64 observed reply bits. Replacing the encoding
  witness by the nonempty witness must fail at `delivered`. Other controls
  change three input claims, either result field, the first or last reply
  bit, a descriptor offset and seven reflected instruction variants. Observation,
  normalization, byte order and correct transfer into a certificate remain
  external obligations.

## Remaining boundary

The [architectural assumptions](XPS-VERIFICATION.md#where-the-software-proof-stops)
include faithful instruction and ABI semantics, correct installation,
stable mapped memory, private stack, returning services and no unmodeled
interference. Neither guest runs nor term checking prove a physical
CPU, kernel, firmware, live address translation, interrupt handling,
DMA isolation or timing. There is no established Dell EFI-to-OS map
handoff. An actual firmware observation is outside these checks.

The separate [platform exercise](SERVICE-PLATFORM.md#collect-reference-evidence)
passed the pinned proof, guest, replay-refusal and drift checks. Its verdict
was still **`ready: false`** with all [eight physical release blockers](SERVICE-PLATFORM.md#physical-release-blockers).
Neither these proofs nor the tested programs establish correctness of
arbitrary software on this laptop.
