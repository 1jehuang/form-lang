# Resident optical media: development compatibility check

**This is a load test outside the admitted `microvm` profile.** It asks whether
GRUB can start the unchanged resident from a virtual CD and whether that boot
can serve several public jobs. It is not an installer, a service entry point,
an approved artifact or an instruction to boot a physical machine.

From the checkout root, after the ordinary checked build has finished:

```sh
python3 -B scripts/kernel/media.py       # package and verify only
python3 -B scripts/kernel/test_media.py  # full check, includes packaging
```

Packaging needs `.lake/serverless/resident.elf`, Linux memfds, GNU `timeout`,
GRUB (i386-pc and x86_64-efi), binutils, xorriso and mtools. The test also needs
`.lake/build/bin/residentCheck` (the streaming `Predict.lean` executable),
`prlimit`, QEMU and both virtual firmware filesets below. Missing
prerequisites fail the check. Neither command builds the guest, regenerates
its witness, starts a tenant service, installs anything or needs privileges.

## What goes on the CD

`media.py` reads the source through `machine.sealed`, which enforces the size
and SHA-256 pinned to the checked witness. It gives the packaging tools a
private byte copy, not the source path. `grub-mkrescue` supplies the i386-pc
El Torito entry. `grub-mkimage` supplies x86_64 `BOOTX64.EFI` on a separate
FAT boot image made by mtools. The latter searches the CD for the same ELF.
Both loaders use `/boot/grub/grub.cfg`: `multiboot /boot/resident.elf`, then
`boot`. There is no alternate payload, initrd or extra guest argument.

Before atomic publication, `xorriso` reports bootable BIOS and UEFI entries
and extracts the config and ELF. Both must match byte for byte. `grub-file`
checks Multiboot v1, `readelf` checks entry `0x100010` and four LOADs, and
`nm -u` must be empty. The source is checked again. Tests reject a changed
source without replacing the ISO, flip one byte each in the packaged ELF and
config, and check source contents, inode and change time across two builds.

Observed locally with GRUB 2.16, binutils 2.47, xorriso 1.5.8.pl02 and
mtools 4.0.50:

| File under `.lake/serverless/` | Bytes | SHA-256 |
| --- | ---: | --- |
| `resident.elf` | 105928 | `17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657` |
| `resident.iso` | 2404352 | `d430886c725012660b46e00e27a95938f994362e7f0418c6533156b580b08c19` |

UTC, `SOURCE_DATE_EPOCH=1704067200`, normalized ISO dates and ownership,
a fixed FAT serial and explicit EFI configuration avoid the rescue tool's
wall-clock UUID and random FAT ID. Repeated local builds were identical.
The ISO hash is an observation, not a pin across tool or loader revisions.

## Boot profiles

The test reads back the verified output and passes a write-sealed memfd copy
as a raw, read-only IDE CD at index 2 (secondary master). Only the CD is in
the boot order. **No `-kernel`** or direct ELF handoff. On QEMU 11.1.4 the
`pc` alias was `pc-i440fx-11.1` (i440FX + PIIX). Both runs use TCG, one vCPU,
128 MiB RAM, PICs, PIT, virtual RTC based at 2024-01-01 with `clock=vm`, COM1
on a private Unix socketpair, and ISA debug exit at `0xf4`. User config,
default devices, USB, HPET, memory merging, guest core dumps, display,
monitor, NICs and reboot are disabled. No KVM, disk, host share, external
socket listener, physical device or passthrough is attached.

* **SeaBIOS 1.17.0**: `/usr/share/qemu/bios-256k.bin`, `qemu64,-apic`, ACPI off,
  `-icount shift=5,sleep=off`. No serial prefix was accepted.
* **EDK II OVMF 202611**: `qemu64` with APIC and ACPI, normal TCG clock.
  The instruction-counted variant sometimes stalled before DVD selection.
  Twelve consecutive cold starts passed with the final OVMF profile.
  Flash unit 0 is `/usr/share/OVMF/x64/OVMF_CODE.4m.fd` read-only, not the
  Secure Boot variant. Unit 1 is a fresh, fixed-size, writable **anonymous
  memory copy** of `OVMF_VARS.4m.fd` from that directory. It is discarded,
  and the template must compare unchanged. No host NVRAM is used.

| Virtual firmware input | Observed SHA-256 |
| --- | --- |
| `bios-256k.bin` | `b7dea28b1ab93d43f427232f5f6ab07c828fd97765d9b1daaf1b1712b39946e2` |
| `OVMF_CODE.4m.fd` | `cbabb20bb33d960f9106e0d76cd0668000ffc5bbcc2de3717eb4db7806532801` |
| `OVMF_VARS.4m.fd` | `5d2ac383371b408398accee7ec27c8c09ea5b74a0de0ceea6513388b15be5d1e` |

QEMU has a 45 s wall limit with a 2 s kill grace, a 30 s CPU limit and 2 GiB
address-space limit. The driver bounds waits and terminates the process group
on failure. There is no retry or fallback. These are test deadlines, not
timing guarantees. Firmware and loader output is untrusted. On OVMF only,
the driver scans at most 4096 prefix bytes in 15 s before the first `FORM16\n`.
It passes the **actual** banner to `Machine`, with no further filtering.
Here the 419-byte prefix included OVMF DVD messages and GRUB's headless
`no suitable video mode found` diagnostic. The guest uses COM1, not video.
An overlong prefix is a negative control.

## Observed resident transcript

No operator accounts, database, paths or tenant data are sent. `Machine`
uses a fresh nonzero session nonce and two synthetic slots with `(epoch,fuel)`
2: `(0,8)` and 11: `(4,5)`. It checks `FORM16\n`, `READY`, each 35-byte
record **before** its 17-byte ticket ACK, `NEXT` after every round, and
`DONE` with sequence 8 after a zero mask against a separate `residentCheck`
socketpair. The test also checks the following order and exact results.
Inputs are `slot:epoch/hex code/decimal argument`. Replies are
`slot:(tag,value,next epoch,fuel)` in dispatch order.

| Round | Inputs | Replies |
| --- | --- | --- |
| 1 | `2:0/0101/40` | `2:(3,42,1,6)` |
| 2 | replay round 1, `11:4/02/0` | `11:(3,255,5,4)` `2:(0,0,1,6)` |
| 3 | `2:1/0101/40`, cancel `11:5/01/0` | `11:(1,0,6,4)` `2:(3,42,2,4)` |
| 4 | invalid `2:2/ff/0`, `11:6/01/254` | `11:(3,255,7,3)` `2:(2,0,3,3)` |
| 5 | `2:3/02/0` | `2:(3,255,4,2)` |

Both boots exchanged 313 host-to-guest and 372 guest-to-host resident bytes,
including the drain. Both required EOF on both streams, predictor success and
QEMU status 33. A separate BIOS zero-nonce control exited 35, not success.

**Limit:** the PC platform retains a larger device surface including PCI,
legacy DMA, IDE and firmware configuration interfaces even with `-nodefaults`.
There is no stopped-machine inventory admission here. Extraction does not
establish runtime identity: untrusted firmware or loaders could modify memory or
simulate a transcript. These observations do not qualify the ISO, GRUB,
firmware, isolation, erasure, hardware, or a deployment for real workloads.
