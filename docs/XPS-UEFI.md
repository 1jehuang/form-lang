# XPS: a returning Form UEFI application

**The XPS ran the code under Linux. OVMF ran the EFI application. The
laptop did not reboot.** The two links have identical executable bytes,
but the Linux test double is not Dell firmware. This is a development
check of the path into Form and back out, not a boot of the Form kernel.

## Reproduce

From a trusted checkout on x86-64 Linux, as an ordinary user:

```sh
# Proofs only. No native fixture or guest launches.
./form --check scripts/xps/Layout.form
./form --check FormLang/XpsPage.form
lake build FormLang.Experiments.XpsClip

# Native fixture plus two emulated OVMF guests. No XPS or KVM required.
python3 -B scripts/xps/check.py --portable

# On the reference XPS: native per-CPU checks plus four OVMF guests.
python3 -B scripts/xps/check.py
```

The [gate](../scripts/xps/check.py) uses the checked-in `form`, the
[pinned Lean toolchain](../lean-toolchain), Python 3, Clang, `lld-link`,
GNU binutils with PE support, `cc`, zlib headers, mtools, QEMU x86-64 and
`/usr/share/edk2/x64/OVMF.4m.fd`. The full run also needs the
[XPS CPU profile](INTEL-SDM-COVERAGE.md#xps-388h), access to all 16 logical
CPUs, readable Linux DMI, EFI platform size and firmware memory intervals,
and working KVM. It does not fall back to emulation on KVM failure.

The gate builds in a temporary directory. The guest sees a disposable
read-only FAT image, no host block device, no network and no persistent
variable store. It checks the EFI file on the FAT image before and after
the runs. Neither command installs the application or changes boot settings.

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
  or measure free RAM. All 48 native packed words agreed. Lean checked the
  observed minimum and **430,991** distinct pages on those normalized rows
  via stdin. The report does not store the physical ranges.
* QEMU 11.1.4 with OVMF printed one report followed by the firmware boot
  manager menu in each VM. Both accelerators reported 105 descriptors of
  48 bytes. Adding 128 MiB added exactly 32,768 eligible pages in each case.

| OVMF execution | CPUID.1:EAX | 256 MiB pages | 384 MiB pages |
| --- | ---: | ---: | ---: |
| KVM, host CPU | `0xc06c2` | 53,147 | 85,915 |
| TCG, virtual CPU | `0x663` | 53,147 | 85,915 |

The full LLVM 21 run and portable LLVM 23 run produced the same PE and
text digests. The portable run exercised 150 fixture entries and repeated
the two TCG observations. Each JSON report includes these SHA-256 values:

| Input or result | SHA-256 |
| --- | --- |
| `form` | `48655824dc586aeb6f85e1acbff5db930dd4bb6fbdfbd47418a3d44ac0532f2c` |
| OVMF | `8985ccc0468b62b941acc9162a9088f28b9d5679fffb6c4f31e828d6442b0476` |
| EFI application | `2be92d5c2bea9a14675db3e041c539b34dcd967413ac7e5215356d0e6bf6fba5` |
| Executable text | `8e0870e3038dda7413d9e4e3a32bcd7d3443ce886a7230695c5a79a84e858658` |

## What is proved

The gate compares **3,200 bytes** across PE `.text`, the separately linked
ELF `.formcode`, and loaded Linux memory. The PE check permits one data
relocation, none in text. **330 of those bytes** also have independent
Lean references. Matching assembly errors in both links would otherwise
escape a simple equality check.

* [XpsPage](../FormLang/Experiments/XpsPage.lean) proves exact clipping,
  finite-word guards and decoding. Native Form checks the reflected ISA
  and [layout offsets](../scripts/xps/Layout.form). The entire `form_page`
  object must match the Lean export, including the 243-byte function.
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

The fold proof is not a machine-code proof of the descriptor scan. Table
reads, CRC and formatting loops, CPUID, the loader, actual translations,
interrupts and firmware behavior remain outside the end-to-end proof.
The next software step is to connect the linked scan and its failure paths
to the fold. A real Dell firmware observation would require a separate,
explicitly authorized, attended boot and return test. Neither VM success
nor a matching CPU signature establishes that result or closes the
[physical release blockers](SERVICE-PLATFORM.md#physical-release-blockers).
