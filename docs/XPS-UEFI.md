# XPS: from a returning Form UEFI application to an OS event

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

**The XPS ran the scanner and event relay under Linux. Only OVMF ran the
EFI application against firmware. The laptop did not reboot.** Native
Form proves the linked scan loops under restricted x86 semantics, the
reflected selector and the modeled counter transfer. The observations and
guest runs do not certify the laptop for release.

## Reproduce

From a trusted checkout on x86-64 Linux, as an ordinary user:

```sh
# Proofs only. No native fixture or guest launches.
./form --check scripts/xps/Layout.form
./form --check FormLang/XpsPage.form
./form --check scripts/xps/Device.form
./form --check scripts/kernel/XpsQuery.form
./form --check scripts/kernel/XpsWalk.form
./form --check scripts/xps/Handoff.form
lake build FormLang.Experiments.XpsClip

# Fresh links, native scanner proof, Lean replay and mutation controls.
# No image execution, guest, firmware or host snapshot.
python3 -B scripts/xps/check.py --scanner-only

# Public fixtures, Linux and Form Kernel on TCG, two OVMF returns.
python3 -B scripts/xps/check.py --portable

# Reference XPS: real Linux observations, KVM and TCG, four OVMF returns.
python3 -B scripts/xps/check.py

# Separate repository-wide term audit, including the static XPS proof roots.
python3 -B scripts/test-term-replay.py
```

The [gate](../scripts/xps/check.py) uses the checked-in `form`, the
[pinned Lean toolchain](../lean-toolchain), Python 3, Bash, Clang, `lld-link`,
GNU binutils with PE support, `cc` and zlib headers. `--scanner-only`
stops after linking and [checking the scanner](XPS-VERIFICATION.md#reproduce-the-scanner-receipt-without-booting).
The two modes that run guests also need mtools, QEMU x86-64 and
`/usr/share/edk2/x64/OVMF.4m.fd`. The full run also needs the
[XPS CPU profile](INTEL-SDM-COVERAGE.md#xps-388h), access to all 16 logical
CPUs, readable Linux DMI, EFI platform size, firmware memory intervals,
cache and PCI/IOMMU topology, and working KVM. There is no fallback to
emulation on KVM failure. Portable mode needs neither an XPS nor KVM.

The guest modes build the [Form Kernel](../scripts/kernel/build.sh) and its
launcher in a private temporary tree, not the developer's published tree.
Only synthetic descriptors go to guests. OVMF sees a disposable read-only
FAT image, no host block device, no network and no persistent variable
store. The gate checks the EFI file before and after the runs. No
mode installs the application or changes boot settings.

## What the application does

[Probe.form](../scripts/xps/Probe.form) checks bounded system and boot
services table headers, including CRCs. It calls `GetMemoryMap` once into
its own 64 KiB buffer. On success it reports the CPU signature, row count,
descriptor stride and eligible page count using `OutputString`, then
returns. A failed call is not retried. The probe never exits boot services,
allocates a described page or dereferences a physical address from the map.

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
  at strides 40, 48 (reversed) and 64 on each CPU. Linux inclusive ends
  were converted to lengths, `System RAM` to type 7, all other types to 0,
  and runtime bits to 0. This does **not** recover original EFI attributes
  or measure free RAM. All 48 native packed words agreed. Native Form and
  a separate Lean `Confirmed` check accepted the observed minimum and
  **430,991 distinct eligible pages** on these rows.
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

The full LLVM 21 and portable LLVM 23 runs agreed on the following
SHA-256 values. Portable mode used the public five-row receipt, ran 150 EFI
fixture entries, 20 relay cases and two ABI checks, and repeated both TCG
firmware observations.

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

* **Linked scanner.** [XpsMap](../FormLang/XpsMap.form) proves termination,
  full-width bounded descriptor reads, the packed result and all 13 rejection
  branches. [XpsExact](../FormLang/XpsExact.form) separates an invalid input
  from a valid result, including zero. [XpsCases](../FormLang/XpsCases.form)
  adds four exact returns to the [1,069-byte receipt](XPS-VERIFICATION.md#first-proof-the-shared-scanner).
  It covers `clip`, `overlaps` and `mapSummary`. The leaf uses the reflected
  Form ISA and exact object comparison, not a new x86 instruction proof.
* **Selector and scan.** `pageSelected` and `pageExecuted` reason about
  the actual `@image` under the [forward ISA interpretation](../FormLang/XpsImage.form).
  [XpsFold](../FormLang/XpsFold.form) rules out overlap even for ignored
  ranges. [XpsTrace](../FormLang/XpsTrace.form) proves existence for
  guarded input histories in any order and correctness of every successful
  trace. At each step the summary gives the least page and distinct count,
  both bounded by `2^20`. [XpsBridge](../FormLang/XpsBridge.form) turns
  a checked ordered [receipt](../FormLang/XpsSnapshot.form) into the
  corresponding scan in reverse order, including every skipped row.
* **Buffer.** [XpsBuffer](../FormLang/XpsBuffer.form) proves cursor progress,
  exact end and full-width reads at offsets 0, 8, 24 and 32 given a stable,
  mapped buffer, exact division, stride at least 40 and no pointer wrap.
  The gate instantiates the theorem with the actual [UEFI layout](../scripts/xps/Layout.form).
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
  requires 30 XPS word-result proofs and ten reused page results. The
  [group policy](../scripts/xps/Isolation.form) forbids split grants and
  admits the intersection of the requests of all members. `dPrivate` and
  `dReadFrame` protect unrequested locations from changes and direct reads
  **if every transaction is mediated** under stable identities without
  aliasing, stale traffic or bypass. The [pinned procedure profiles](FORM-LANGUAGE.md#checking-a-system-against-an-architecture)
  check source closure, calls and effects. They do not prove raw machine
  instructions or hardware enforcement.

## Independent checks and controls

The native object job checks the Linux readback proof with `PATH` empty. The
gate also exports the same declarations and gives only the action frame
to [Lean replay](../scripts/TermReplay.lean). That snapshot receipt replayed
489,274 actions, 909 declarations and 512 theorems, including imports.
Substituting the nonempty proof for the encoding proof failed at the final
`delivered` declaration. This is separate from the Lean map calculation,
the earlier audit of 124 hosted roots (118 distinct frames) and the
[linked scanner receipt](XPS-VERIFICATION.md#reproduce-the-scanner-receipt-without-booting).
Replay checks these terms, not equivalence of the two checkers. The concrete
proof must fit the [host limits](FORM-HOST.md#limits-and-trust), which are
independent of the scanner's 1,024-row input limit.

Native negative controls change three input claims, either output field,
the first or last reply bit, and a descriptor offset. Seven mutated leaf
programs fail at `pageSelected` even with the independent row pin omitted.
The full run also refuses four changed CPU reports and a split PCI group.
Mutation controls do not run changed executable code.

The gate compares **3,200 bytes** across PE `.text`, the two ELF
`.formcode` sections and the loaded Linux test double. The PE check permits one data
relocation, none in text. **330 of those bytes** also have independent
Lean references. Matching assembly errors in both links would otherwise
escape a simple equality check.

* [XpsPage](../FormLang/Experiments/XpsPage.lean) proves exact clipping,
  finite-word guards and decoding. The entire 984-byte `form_page` object
  must match the Lean export, including the 243-byte function.
* [XpsStack](../FormLang/Experiments/XpsStack.lean) runs the leaf to `RET`
  on a low supervisor stack under explicit permitted identity-translation
  hits. It does not assume the kernel high direct map.
* [XpsABI](../FormLang/Experiments/XpsABI.lean) checks the entry, map,
  console and clip adapters (21, 31, 14 and 21 bytes). The integer and
  aligned-stack model checks arguments, shadow space, saved registers and
  return paths. `inspect` and the two services must honor their contracts.
  The gate checks both direct call targets and tests rejection at every
  adapter byte using private copies, never executing a mutation.
* [XpsClip](../FormLang/Experiments/XpsClip.lean) witnesses the nested
  leaf run and both returns, checks the packed fields and connects them to
  [XpsMap](../FormLang/Experiments/XpsMap.lean)'s fold. `Confirmed` checks
  the supplied rows, disjointness, no duplicate pages, count and minimum.
  The [exporter](../scripts/xps/emit.lean) audits all five modules, including
  private helpers, for only `propext`, `Classical.choice` and `Quot.sound`.

## Remaining boundary

The [scanner contract](XPS-VERIFICATION.md#assumptions-and-limits) assumes
a legal call, stable readable memory when the header permits reads, a
private stack and no interference. It does not prove the [two callers](XPS-VERIFICATION.md#two-callers-two-contracts).
The linked OS receive loop and event syscalls, EFI table validation, CRC
and formatting, actual address translation, interrupts, concurrency, device
behavior, loader and firmware trust remain open. A real Dell firmware
observation would require a separately authorized, attended boot and return test.

The separate [platform exercise](SERVICE-PLATFORM.md#collect-reference-evidence)
passed the pinned proof, guest, replay-refusal and drift checks. Its verdict
was still **`ready: false`** with all [eight physical release blockers](SERVICE-PLATFORM.md#physical-release-blockers).
Neither these proofs nor the tested programs establish correctness of
arbitrary software on this laptop.
