# Can Form boot Arch userspace on this XPS?

**Not a drop-in replacement. Keep the installed kernel and recovery path.**
For interactive use, try [Niri in KVM](NIRI-DESKTOP.md) or the separate
[diskless EFI Arch console](XPS-ARCH.md). This page describes the
external-media differential boot test. It is separate from the
[returning scanner](XPS-UEFI.md), the [UEFI workbench](XPS-WORKBENCH.md)
and the standalone [Form Native](XPS-NATIVE.md) kernel.

## What passed on the XPS 14 DA14260

The 26-case virtual EFI comparison found no incompatibilities in the
tested cases. The [protocol tests](#hardware-protocol-code-in-the-comparison)
produced the same 85 ordered results on Linux EFI and Form EFI under TCG,
and on Form KVM. All three ran the same observer ELF. Its 84 Form modules
operate on private RAM, not physical devices. The separate UEFI checks
covered 26 standalone handoff scenarios and five returns to firmware.
The direct disk test **rejected** `rw` on a disposable virtual disk as
expected. No test booted Form on the physical laptop or used the installed
Arch root as a guest boot disk.

Four separate checks answer different questions about daily use:

* **Can I keep a Form project?** The [Btrfs session](XPS-STORAGE.md) saves a
  file-backed guest volume on clean exit. A fresh VM reopened and checked a
  guest-written proof. Killing a later session after guest sync preserved the
  previous commit. This is not an installed root or physical NVMe access.
* **Can Form drive the radio?** Not yet. [SC/WH replay](XPS-WIFI.md) used
  all eight calibration variants from the installed firmware, but guest RAM
  stood in for the registers and the test supplied interrupts and replies.
  Form still needs exclusive device ownership, live DMA isolation, hardware
  initialization and recovery, association and protected traffic.
* **Can a guest reach the web?** In a [separate KVM job](XPS-HTTPS.md),
  guest curl verified TLS and received HTTP 200 from `example.com`. Linux
  supplied DNS and TCP and kept control of Wi-Fi. The optional
  [Niri import](NIRI-DESKTOP.md#optional-page-import-and-audio) queues the
  result of a separate job without giving the desktop a TCP grant.
* **Can I work in Jcode?** In [Foot on Niri](NIRI-DESKTOP.md#checks), the
  packaged Jcode used its Bash tool to build and run a probe. The guest
  replayed that session. Two other cold boots tested exporting a note,
  saving it to a test volume and finding it by keyword after reimport.
  A fixed guest service requested the build. No online model, provider
  sign-in or personal home directory was involved.

## Why a successful comparison still rules out installation

[EfiEntry.form](../scripts/kernel/EfiEntry.form) checks RDRAND, NX and
SYSCALL and records the exact `TCGTCGTCGTCG` match on CPUID leaf
`0x40000000`. [Carrier selection](../scripts/kernel/EfiStation.form)
still requires that identity for **every external transport**, including
the initrd and disk cases below. Only the separately bounded embedded
image can proceed without it. That image supplies both the supervisor
and the Arch files in RAM. It has no disk fallback or persistent volume.

To check just the reference hardware without running a VM or an EFI image,
use `python3 -B scripts/xps/hardware.py` from a trusted checkout. The
[diagnostic](XPS-UEFI.md) requires the reference CPU and PCI topology and
access to all 16 logical CPUs. It pins only its own thread temporarily.
On the Dell XPS 14 DA14260 **all 16** logical processors satisfied the
embedded CPUID predicate, and the diagnostic checked a signature mismatch
in Form on **each of 16** for external media. A zero process exit
means the observations and expected refusals checked out; the JSON still
reports `drop_in: false` and `physical_boot: false`.

The installed Arch system also uses a writable Btrfs root. The direct disk
path still rejects `rw`; it imports a bounded tree into volatile memory.
The [writable-root test](#writable-root-on-a-disposable-namespace) instead
saves a small tree on a second virtual namespace. It needs an initramfs
and cannot boot the installed system as writable. A working VM does not
supply hardware support for the physical NVMe controller, Intel graphics,
I²C touchpad, Wi-Fi, audio, suspend or multicore power management.

## Hardware protocol code in the comparison

The `protocols` case builds a freestanding library from
[XpsIo.form](../scripts/xps/XpsIo.form) and checks the same code bytes in
both guests. It does **not** connect any of those routines to the laptop.
No handwritten assembly driver, bundled firmware or host kernel module is
part of this library. The independent C caller supplies memory images,
including private RAM for the SC, LPSS and VT-d register windows. It checks results and
writes the ordered records. It is a test, not part of the proof.

| Units | Implemented boundary | What a physical caller still owes |
| --- | --- | --- |
| CoreMap, CorePark, CoreWake, CoreSuspend | Parse LAPIC and x2APIC IDs; coordinate up to 64 CPUs; arm, cancel or resume against a private ACPI wake record | Trusted ACPI tables, CPU topology, acknowledgements, device drain, actual sleep entry and wake |
| CoreIdle | [S0 idle coordinator](../scripts/xps/CoreIdle.md) with LPS0 FADT admission, fresh quiescence evidence, park, cancellation and checked wake | Trusted snapshots, device isolation and restoration, real AP control, wake synchronization and interrupt delivery. No physical sleep or residency claim. |
| NvmIdentify, NvmIo, NvmAdmin, NvmDoor | NVMe 1.4 Identify, feature and queue commands, 64-bit LBA and one/two-page data transfers, 64-entry SQ/CQ pairs, phase wrap and doorbell calculation | Exclusive ownership, controller enable and reset, coherent DMA, register access, ordering and fault recovery |
| Dmar, Vtd | [Select a segment-zero DRHD and stage five pages of legacy VT-d tables](XPS-DMA.md) for seven exclusive NVMe buffer pages | Verified topology and ownership, device quiescence, installation, invalidation, fault handling and revocation. No live translation is enabled. |
| PadBus, PadHid, PadReport, PadRequest, PadMotion, PadSession | [Session](../scripts/xps/PadSession.md) from descriptor request through reset, report layout, interrupt reads and cursor deltas on EFI or [LPSS](../scripts/xps/PadBus.md) | Slave and register discovery, bus ownership, transport, timing, IRQ, mode selection and a matching device |
| PadSynaptics, PadConfirm, PadContacts | Exact 853-byte `06CB:D01D` descriptor, [Input Mode 3 write and readback](../scripts/xps/PadConfirm.md) and parallel contact frames | Actual I²C transport, truthful current reply, physical switching and fresh input |
| VtdPort | [Install a cold legacy VT-d root](../scripts/xps/VtdPort.md) with status checks and global invalidations | Exclusive quiescent handoff, coherent memory, ordering, fault monitoring and teardown. Not the SC unit. |
| PadPort, PadLink | [LPSS register transport](../scripts/xps/PadBus.md) and [06CB:D01D activation](../scripts/xps/PadLink.md) through Input Mode 3, motion and button release | Qualified pin routing and timings, exclusive D0, ordered mapping, IRQ, real reports and recovery |
| IntelBlt, IntelCopy, IntelQueue, IntelBand | Linear XRGB8888 clear or copy batch plus Xe execution and synchronization records | Certified engine and memory, queue, submission, fences and scanout |
| WlanData, WlanBuffer, WlanRx, WlanDeliver | Data-frame conversion, UEFI network buffer accounting and an Intel AX210 receive path for one ordinary unicast frame | Firmware, transport, association, security, duplicate filtering and radio. Ethernet-like services alone do not imply Wi-Fi. |
| Intel SC/WH radio | [Probe NVM, stop, then load a fresh runtime](XPS-WIFI.md#runtime-prefix-after-nvm) through TX antenna command reclaim | Exclusive D0 ownership, BAR mapping, DMA isolation, hardware synchronization, live firmware, RF policy and networking |
| WlanDomain, WlanUnit | [SC-only scalable root](../scripts/xps/WlanDomain.md) and [queued invalidation and activation](../scripts/xps/WlanUnit.md) for a handed-off cold unit | Exclusive dmar2 ownership including idle NVMe, verified cache visibility and physical invalidation. No bus-master grant. |
| XgGrant through XgDrive, XgDomain | [Kioxia XG10](XPS-XG10.md) controller, queue and read protocol and a [storage-only root](../scripts/xps/XgDomain.md) | Caller-supplied cold-state evidence, DMA grants and completion. No physical read, unlock or write. |
| DualRoot, DualUnit | [Shared scalable root](../scripts/xps/DualRoot.md) and [cold activation](../scripts/xps/DualUnit.md) for the two requesters on dmar2 | The entire unit must be handed off first. Both endpoints stay stopped with bus mastering disabled. |
| XgLeaseMap, XgLease | [One authorized XG10 read](../scripts/xps/XgLease.md) after joint activation, explicit consumption, normal shutdown and confirmed revoke | Independent owner supplies fresh evidence and performs any PCI command change. SC stays stopped. The RAM fixture does not authorize hardware access or release. |
| XgMediation | [Private owner](../scripts/xps/XgMediation.md) for the same lease, two command changes in a RAM header with exact readback | No PCI mapping or physical command. Separate grant and revoke rights, fresh confirmations, protected history and containment still required. |
| XgRetire | [Detach the XG10 translation after a mediated stop](../scripts/xps/XgRetire.md), publish the change and require a fenced completion | Fresh owner evidence and physical drain. Nothing unpins memory or enables the radio. |
| SdwId | [Identify the five SoundWire endpoints](../scripts/xps/SdwId.md) on links 0, 2 and 3 using ordered READ responses | A real Cadence adapter, stable device assignments, deadlines, routing and physical playback |
| HdaRoute, HdaPcm, HdaRings, HdaStream | Direct analog codec verbs, command/response ring accounting, 48 kHz stereo PCM16 periods and the register sequence for one output stream | Qualified codec path, controller setup, DMA, register access, timing, interrupts and actual output |

The following compositions run on memory supplied by the test caller:

* **S0 idle, not S3.** [CoreIdle](../scripts/xps/CoreIdle.md) consumes
  one-shot owner tickets for RUN, PARK, IDLE and RELEASE. A pending wake or
  changed event count cancels entry. After commit, even a failed wake cannot
  use the abort path to bypass fresh topology. Only the complete AP and
  device release barriers allow thaw. No firmware or live device is called.
* **S3 suspend.** The ACPI 6.6 subset uses a 276-byte FADT and an idle
  version-3 FACS with 64-bit wake support. It excludes reduced hardware
  and Low Power S0 Idle. Extend the zeroed CorePark state to 80 bytes.
  Give `pcArm` five words: FADT pointer, **private** 64-byte FACS copy,
  FACS physical address, separate wake-page address, and length (1–4,096).
  The BSP writes the extended wake vector and OSPM flag in the copy only
  after park, epoch and drain checks. `pcWake` checks the armed record and
  topology; `pcCancel` is for abandoned entry before actual sleep. Neither
  authorizes writing a live FACS. ACPI namespace evaluation, physical
  backing, wake code, synchronization and device restoration remain open.
* **Blitter.** `xqBand` takes a private page, a seven-word queue record
  and one or two linear surface descriptions. It prepares a 72-byte
  clear or 48-byte Xe3 fast copy and a 152-byte exec/wait/signal packet.
  Publish only on return 152. On error the used length is zero even if
  the scratch batch changed. See [IntelCopy](../scripts/xps/IntelCopy.form)
  for the Linux v6.18 command and cache assumptions and
  [IntelQueue](../scripts/xps/IntelQueue.form) for the v6.14 Xe ABI.
  These bytes were compared, not submitted to a GPU.
* **AX210 fixture, not the XPS radio.** `iwrDeliver` checks the Linux v6.12 AX210 MQ v3 receive
  descriptor subset and station/BSSID pair before converting an unpadded,
  unfragmented FromDS data frame to Ethernet. It assumes a trusted,
  associated link and an immutable receive buffer with trailers removed.
  No firmware or radio was loaded or used.

The 346 integer SysV procedures operate on borrowed, stable, backed buffers.
See the individual modules for the preconditions, encodings and failure
results. The Form plans bind the implemented branches and effects. The 392
laws cover specific observations, not arbitrary hardware behavior. The
machine checker discharges 10,533 linked propositions over 160,457 bytes,
separate from the 11,065 work rows. The caller verifies those bytes again
after the final link. For the negative tests run
`python3 -B scripts/xps/test_platform_io.py`. The suite rejects 84 source
changes against approved plans, 462 paired source and plan changes against
independent laws, and 63 linked-byte changes. Only the expected declaration
or machine proposition failing counts. A hash mismatch alone is not a pass.

## Desktop processes in both guests

The normal comparison boots three separate desktop archives on each
kernel. Each must read back its own pixels, exit successfully and report
completion in order. None connects to an existing display.

* **Wayland:** a client and a minimal compositor in separate processes use
  the packaged client/server libraries. The client creates a memfd after
  fork, transfers it over the Unix socket, commits a shared-memory buffer
  and waits for release and a frame callback. The server checks all 2,048
  pixels of a 64×32 Pixman rendering.
* **X11:** the packaged Xvfb runs on a private 320×200, 24-bit screen with
  TCP and GLX disabled. After the server signals readiness, a libxcb client
  creates a window, paints two rectangles and checks all 768 pixels of the
  32×24 window. The tester supplies public US keyboard definitions only.
* **GTK3 on X11:** a [GTK client](../scripts/xps/desktop_gtk.c) shows a
  window, invokes a button action and checks the signals and all 2,048
  pixels both before and after the change. This checks widget dispatch,
  not a physical click. The paired guests take identical **plain** newc
  bytes. The observed 137-entry, 61,354,496-byte input needed no dummy
  entries or file padding. [Archive.form](../scripts/kernel/Archive.form)
  page-aligns the in-memory data of regular files of at least 128 KiB
  when the bounded allocation can accommodate the gaps. It keeps the
  packed layout if the slack would take the allocation over its limit.

These are software renderers, not evidence of accelerated display output,
a full desktop session, working input hardware or general compatibility.
Building these guests requires Clang and Arch packages `wayland`, `pixman`,
`libxcb`, `xorg-server-xvfb`, `xorg-xkbcomp` and `xkeyboard-config`. GTK also
uses `gtk3`, `pkgconf`, `noto-fonts` and ICU 78 including `icupkg` and `genrb`.
The [guest packager](../scripts/xps/gtk_locale.py) retains an explicitly
checked 85-resource English data set, not every installed locale. It
checks the source, inventory, package bytes, SONAME and exported data.
A distribution update can require review. No guest library is loaded by
the packager, and it does not rewrite the host's ICU data.

## Reproduce without a host reboot

From a trusted checkout on x86-64 Arch, as an ordinary user:

```sh
python3 -B scripts/xps/compare.py
```

Allow time for a full checked kernel build. This needs a private executable
temporary directory (optional `JCODE_SCRATCH_DIR`), the usual build tools,
Python 3, GNU binutils, mtools, zstd, mkfs.btrfs with `--rootdir`,
`--subvol` and `--compress`, QEMU x86-64 with TCG, OVMF at
`/usr/share/edk2/x64/OVMF.4m.fd` and public Arch binaries. This profile uses
`/usr/lib/modules/$(uname -r)/vmlinuz` and pins the tested systemd-boot
EFI binary by content in `boot_volume.py`. An upgrade requires review, not
fallback to an unrelated image. No host ESP, existing initramfs, root
device, user files or installed units are copied. No root privileges,
host mounts, KVM, persistent firmware variable store, pass-through, network or
host share are required. The scratch filesystem must support sparse files
with a logical size of 4,096,805,658,624 bytes. This is not a request
for that much free space: the test only populates small parts of the image.
The allocation control also needs the installed `mount`, `umount`,
`fallocate` and `stat` executables for the Linux **guest**. The NVMe
control reads only the matching installed `nvme-keyring`, `nvme-auth`,
`nvme-core` and `nvme` module files for its private early archive.
Driver loading, device lookup and switching roots happen inside QEMU.

* Exit **1**: JSON lists differences from a working Linux control.
* Exit **2**: a prerequisite, verification step or measurement failed.
* Exit **0**: only the listed guest comparisons passed.

All three JSON outcomes keep `physical_boot` and `drop_in` false and list
`drop_in_blockers`. The comparison does not probe the host's CPUID, flash
or physical drives. A separate direct-boot control uses the same checked
EFI image and private snapshot-backed NVMe medium for four boots without
systemd-boot. Three controls each change just one property: suppress the
TCG CPUID signature, remove the 8042 keyboard controller, or supply a
second MADT with a valid checksum. In each case OVMF must report
`Unsupported` for that entry with no Form output. With the original
machine configuration the ABI observer must match Linux. A timeout,
crash, different failed entry or missing positive control is not evidence
of refusal. All four boots use TCG, not KVM.

## What runs

The separate `uefi_workbench` checks boot a returning EFI application on
one or four vCPUs without requiring the TCG CPUID signature. The
`firmware` case runs its ACPI, CPU roster, display band, NVMe packet and
GPT controls on both kernels. The external supervisor guard still applies.

The `handoff` case runs 17 memory-only controls on both kernels. The
separate `uefi_native` tests check preboot cancellation and the RAM
console after ExitBootServices, including PS/2 pointer input, direct NVMe reads, HDA output
to a file-only audio backend, and hardware refusals. That kernel has no
Linux ABI. Its device results do not grant the supervisor access to
physical storage or audio.

In the Linux/Form pairs each side gets fresh files and a single-vCPU Q35 VM per boot.
The default for the paired EFI initrd tests is 1,536 MiB. A second display case uses 2,560 MiB to move the
video aperture. For the paired initrd cases, OVMF starts systemd-boot
on a disposable emulated NVMe namespace. The FAT partition contains one Boot Loader Specification Type #1
entry. The paths, options, boot manager and newly constructed RAM disk are
identical between the pair. Only `/vmlinuz-linux` changes. The second GPT
partition stays empty. The entry selects `/init`, not a physical root. This
checks the handoff, not support for every Linux command-line option.

Except for the plain GTK carrier, the main RAM disk is fresh newc compressed with the packaged
`zstd` tool in a single, checksummed, dictionary-free frame. The report
records both digests and sizes. The Form loader checks the carrier first,
then bounds the window, block lengths, entropy tables and match history.
It expands into a disjoint area and checks the output size, frame checksum
when present, and the independently packaged SHA-256 of the original newc
before updating the Multiboot descriptor. Plain newc is still accepted.
Each input and expansion is limited to 64 MiB. This does not implement
concatenated frames, dictionaries or arbitrary distribution initramfs
formats. The flow proofs bind the implementation to its plans. They do
not establish equivalence to all RFC 8878 streams.

One uncompressed early newc member can precede the compressed archive.
`EarlyFrame.form` walks declared record extents, not occurrences of magic
bytes in file contents. It bounds the names, count, trailer, padding and
remaining frame before `RootBoot.form` copies any prefix. The expanded
receipt covers the early records **without** their trailer or padding,
followed by the entire late archive. This is for disjoint paths, not a
general overlay. The early test data are ordinary files, not CPU firmware.
Only single-link regular files are allowed in the early member: removing
the trailer must not merge two independent sets of hard links. The media
test changes the link count to zero and two, and separately changes
lengths, alignment, frame bounds and the expanded digest while retaining
a valid carrier digest.

The main newc archive can contain groups of regular files with the same
(device major, device minor, inode) tuple. The [index](../scripts/kernel/NewcName.form)
requires matching modes and link counts, exactly the declared number of
members and at most one nonempty body. The [namespace](../scripts/kernel/Names.form)
resolves them to one inode, not copies with equal contents. The
[paired shell test](../scripts/xps/hard_init.py) exercises a linked
entry point, a pair of empty files and three writable names. It checks
that writing through one changes the others, an equal but independent
file stays unchanged and a descriptor survives removal of the last name.
This write path is for a RAM initrd without an attached volume. Only
owner-writable, non-executable regular files are copied. The disk-root
tag and a volume offer each keep boot files on the sealed side of the
namespace boundary.

Form-built user programs compare ordered, signed syscall results. These
include filesystem contexts and detached mounts, read-only bind remounts,
netlink acknowledgement order, inotify events, descriptor limits and
hierarchical task limits. The [syscall catalog](LINUX-SYSCALLS.md) lists
routed selectors, **not** 317 fully implemented Linux system calls.

The [runtime observer](../scripts/xps/RuntimeProbe.form) mounts an empty
tmpfs at `/run` with `size=20%`. Linux and Form can report different usable
RAM in the same 1,536 MiB VM. The same observer records usable 4 KiB pages
from `sysinfo` and total blocks from `statfs` on each side. The
[comparison](../scripts/xps/compare.py) checks `linux_tmpfs` against one
fifth rounded **up** to a page, and `form_tmpfs` against one fifth rounded
**down** to stay within Form's allocation budget. Neither side gets a
one-page tolerance. The total must stay fixed. Free and available blocks
must both start at that total, fall by two after writing 4,097 bytes and
return to the total after truncation. This checks RAM accounting, not disk
persistence.

The route observer covers an owner-writable, non-executable initrd file
at `/mnt-id` with a file from `/run`. This is a private RAM mount, not a
writable disk root. The `pinned` receipt requires three independent `EBUSY`
results: rename over the mount, exchange with it, and unlink it. The
observer then checks aliasing, remount and detach. This distinguishes a
mount failure from an error in the subsequent display and input checks.

The display cases repeat the headless route observer with virtual video.
The guest checks framebuffer operations including a masked physical address.
Separately the harness reads the virtual PCI aperture (0x80000000 or
0xc0000000) and checks all 2,048 pixels in the guest's color pattern. It
also compares a fresh four-key sequence sent to the VM with events read
through its input device. It does not capture the user's display, read the
physical keyboard or inject input into any host application.

The [terminal case](../scripts/xps/console_line.py) starts the same Arch
shell service under systemd in both guests. After the service reports
readiness, the monitor sends a fresh line on the VM keyboard, including
an extra letter, Backspace, a shifted letter and Return. The shell reads
from `/dev/tty1` and replies on `/dev/tty0`. Both descriptors must pass
the shell’s terminal check, including the installed libc’s 44-byte
`TCGETS2` request on Form. The answer is data, never a
command or part of the initrd. Both serial receipts must contain the exact
edited line. On Form, the test also compares every one of the 256,000
pixels in the console rectangle with an [independent raster](../scripts/xps/text_screen.py).
It does not require Linux to use the same font. Neither the input nor the
reply uses a host terminal.

The [byte-mode case](../scripts/xps/console_byte.py) uses the installed
Arch `stty` and `head` programs inside each VM. The service saves the
settings, disables canonical input and echo through one descriptor and
reads seven bytes through the other, without Return. Four fresh letters
surround literal Ctrl-D, Ctrl-U and Backspace bytes. The service restores
the saved state and checks it before the normal edited-line challenge.
On Form the harness checks the prompt pixels before typing the visible
line and checks the resulting screen again afterward. This tests shared
settings, not secure input: the test letters are random, not passwords,
and the report records them.

The [Readline case](../scripts/xps/console_edit.py) runs Bash `read -e`
with `TERM=linux`. An observer on the other descriptor must see canonical
input, echo and CR-to-NL translation disabled before the test sends keys.
It starts with two letters, moves left, inserts an extra `x` and another
letter, then uses Left, Left, Delete, Right and a shifted letter to finish
the four-letter answer. The shell must receive the exact result and restore
the original terminal settings. Form's screen must show the edited prompt
and the reply, with the old text erased. This includes a clear-screen
sequence split across writes. It tests an editable input line, not a login
session, arbitrary commands or physical keyboard input.

The [firmware handoff](../scripts/kernel/EfiVideo.form) accepts two linear
32-bit color orders, including their matching bitmasks. It bounds the stride
and image and rejects overlap with the boot allocations. Upper apertures
need a vacant fourth supervisor slot and at most 17 new page tables. The
mapping assumes stable device ownership, at least 36 physical address bits,
four-level paging, NX, the expected cache attributes and serialized early
boot. Both loader and supervisor bound the full interval by the CPU's
physical address width (36–52 bits here) and a 1 TiB ceiling. The XPS
layout starts at 512 GiB, so a 39-bit address is not sufficient.

Run `python3 -B scripts/xps/test_high_panel.py` to exercise that address
without accessing a physical GPU. A separate [test-only mode
provider](../scripts/xps/panel_efi.py) supplies the standard panel routines
with a 2880×1800 BGRX mode at a stride of 3,072 pixels. It checks both EFI
profiles and requires identical assembly for every ordinary peer other than `EfiLoad`.
The test checks that QEMU actually assigned a 32 MiB memory BAR at the
requested address and that its virtual CPU reports 40 physical bits.
It compares the edited command with Linux on VGA and checks Form's glyphs,
row padding and untouched bytes directly in the [synthetic
memory](../scripts/xps/padded_panel.py). This tests writes to an emulated
aperture, not mode setting or physical scanout on Intel graphics.

The packaged shell exercises pipes and the console. A private target runs
real systemd as PID 1 and starts and stops a second oneshot service. The
receipt checks the parent, cgroup membership, `TasksMax=3` (one task in
use), `LimitNOFILE=64:64` and the file-table counters. Both start and stop
must succeed. Printing a version, a lone completion marker or reaching the
tick limit is insufficient. An **initrd** manager may hit the deliberate
guest limit (status 124) **after** the required receipts.

## An edited file across a cold boot

Run `python3 -B scripts/xps/test_station.py` to combine the direct disk
boot, the display fixture, a keyboard and a writable second namespace in
one VM. The default exercise uses Bash Readline. With `--nano` the test
first compares the same packaged GNU nano, libraries, console description
and archive on Linux and Form. It disables startup files and runs the
editor in restricted save-on-exit mode. No real keyboard, user account,
home directory or existing document is involved.

The [editor test](../scripts/xps/console_nano.py) does not give the
answer to the guest in advance. Only after observing noncanonical input, no echo
and disabled CR and output newline translation does it send a fresh
four-letter challenge via the virtual keyboard. The sequence includes a
typo, cursor motion, Delete, Shift and Ctrl-X, not a pasted answer or
a shell command. The service reopens the file, checks exactly four
letters and LF, verifies the original terminal settings and exercises
bare LF with `ONLCR` off. The paired archive test checks the resulting
prompt and reply. On the direct boot, [two extra captures](../scripts/xps/editor_row.py)
check the first text line **inside nano**: after the deliberate typo
but before Delete, then after the repair but before Ctrl-X. Each compares
all 640 × 16 text pixels and requires zero in the reserved bytes and unused
stride. This checks the edited row, not the editor's entire UI.

The [combined exercise](../scripts/xps/test_station.py) uses a fixed PCIe
bridge, a 256 MiB synthetic BAR at 512 GiB and the same checked 32 MiB
panel window as the smaller test. It checks the virtual CPU topology
(16 present, 40 address bits each) and every one of the 256,000 text
pixels, including the separate checks on pitch and unused memory. It
uses single-threaded TCG: CPU presence is **not** parallel execution.

With `--nano`, the first direct boot stages a separate random marker,
then the editor writes `/persist/note`. No helper sync follows the editor.
Its save must publish both files in exactly one generation; even a second
publication of identical data fails the changed-block and generation checks.
A fresh Linux guest checks and mounts the small Btrfs volume read-only
and verifies the files, including exact lengths and contents. A second Form
boot uses a new system tree and a different Readline challenge. It must
recover the **old** marker and text without altering a single volume
byte. Both direct boots must still pass the late systemd check. This is
not a login session, a desktop or a writable system root.

## Direct system tree, without an initrd

The direct fixture builds fresh sparse GPT images with 8,001,573,552
logical 512-byte sectors, a 1 GiB ESP and the data partition starting at
LBA 2,099,200. The Btrfs system fixture fills the data partition down to
the last whole 4 KiB sector (4,095,730,847,744 bytes). It is sparse: the
harness copies populated extents and checks a bounded sparse digest, not
a linear read of four terabytes. Separate corruption cases use a compact
256 MiB filesystem. The system fixture has a top-level default and sibling
subvolumes `@`, `@home` and `@log`.

The [direct selector](../scripts/kernel/SubvolFields.form) accepts
`subvol=@`, `subvol=/@`, a decimal `subvolid`, or one of each in either
order in a single `rootflags` value. An ID must match the full on-disk ID
of the verified `@` tree. This is **not** arbitrary subvolume selection.
The same list can include four exact [Btrfs options](../scripts/kernel/MountHints.form),
each at most once. For example, with the separate `ro` argument:

```text
rootflags=compress=zstd:3,ssd,discard=async,space_cache=v2,subvolid=256,subvol=/@
```

This does not enable writes, compression on write, SSD allocation or
discard commands. An explicit `space_cache=v2` also requires the free
space tree and its valid bit in the **selected** superblock. This is a
feature check, not a walk of the free space tree. The loader never uses
a damaged primary to supply either bit. A three-copy test clears each
bit separately on both surviving mirrors. The same media must be readable
without that option and refused with it.

The [media test](../scripts/xps/test_root_media.py) checks eight selections
on identical filesystem bytes with Linux and Form. Six wrong identities
and 28 malformed or unsupported lists must fail before starting the
supervisor. These include an ID matching only in the low word, overflow,
repeated fields, missing selectors, `rw`, `noatime` and `nologreplay`
inside `rootflags`. This is not a general Linux mount option parser.

Additional trees are **not** mounted implicitly. On a direct read-only
boot the [option reader](../scripts/kernel/HomeOption.form) can select
either or both of these exact extra fields (replace `<uuid>` with the
filesystem UUID of the same Btrfs partition):

```text
systemd.mount-extra=UUID=<uuid>:/home:btrfs:ro,subvol=/@home
systemd.mount-extra=UUID=<uuid>:/var/log:btrfs:ro,subvol=/@log
```

Each selected target must be an empty mode 0755 directory in `@`. The
[reader](../scripts/kernel/HomeView.form) checks the requested sibling
root and its inode, name and reference records independently before
projecting its contents beneath that path. It emits `@`, then any selected
`@home` and `@log` in that order, even when the options are reversed. The
same 8,192-entry and 64 MiB output limits cover all selected trees together.
No extra field means the original `@` view. This is **not** a general
mount implementation or a parser for `/etc/fstab`.

In the [media test](../scripts/xps/test_root_media.py), a Linux PID 1
script mounts both siblings read-only on a disposable disk, checks
`/proc/self/mountinfo` and hashes the three files with the same relative
name. Form boots the same script from its projected tree. Tests also
cover single views, a missing requested tree in the byte commitment,
wrong UUIDs, duplicate options, writable requests, a nonempty mount point
and five corruptions of selected metadata with both checksums repaired.

The [population step](../scripts/xps/chunk_linux.py) attaches only this
new regular file to a separate Linux guest. The guest mounts `@log`,
preallocates 2,368 GiB with `fallocate` and unmounts it. The host stores
metadata, not a stream of zeroes. The comparison checks both the guest
allocation receipt and the actual chunk graph. It then freezes those bytes
for Linux and the three Form disk boots. The JSON reports `chunk_leaves`,
`chunks` and `device_bytes_used`. A run with 16 leaves and 2,374 chunks
exercises a multi-terabyte mapping, **not** terabytes of user data.

A fresh value under `@` must reach the service without sibling or top-level
decoys. The tree includes the Arch `/sbin/init` symlink chain. Form checks
the selected tree against a separately constructed size and digest, not a
preloaded copy of the files. The direct importer handles up to 8,192
names, including implicit directories and hard-link aliases. It uses
ordered inode lookup and sorts names before a stable directory-first pass.
It rejects duplicate paths and duplicate row use. The [layout](../scripts/kernel/DiskBounds.form)
fits two 64 KiB indexes, an 8 KiB seen map and 8,192 rows of 6 KiB in
the existing arena. Before indexing the map, [packing](../scripts/kernel/DiskPackPlan.form)
requires both an in-range ordinal and exact reconstruction of the row
offset. The path limit is still 4,094 bytes. The ordinary initrd fixture
builder retains its separate input limit.

The [full catalog control](../scripts/xps/system_capacity.py) uses 128
small directories on a fresh image. Linux and Form must read the files at
archive positions 4,095–4,097 and 8,191–8,192, including the final entry.
The archive commitment covers the whole selected tree. This does not make
a full installed filesystem fit in the boot arena.

The direct reader no longer needs every checksum for unrelated data to
fit in its 65,536-sector table. It validates the prefix, including the
leaf that crosses the limit. For larger trees it then [descends on
demand](../scripts/kernel/BtSeek.form), using generation-checked nodes
and ordered key intervals, and caches one checked leaf. A range hit alone
never suffices: [each requested sector](../scripts/kernel/BtServe.form)
still needs an exact checksum entry and matching CRC32C. The initial walk
and all subsequent descents share the same 1,024-node budget. Compact media
and smaller trees still get the full walk. Unvisited branches of a larger
tree are not certified, and none of this authenticates untrusted media.

The [large checksum test](../scripts/xps/paged_linux.py) makes two Linux
guests write 132 MiB each under `@log` on a fresh test disk. One guest
also writes the 16 MiB `/late` under `@`. A read-only Linux boot supplies
both file hashes. An [independent reader](../scripts/xps/paged_fixture.py)
checks that `/episode` crosses leaf boundaries and `/late` is beyond the
old limit. The test then requires the same hashes from Form and separate
refusals for a wrong pivot, child generation, leaf packing, key, checksum
or data sector.

The direct importer checks UTF-8 one component at a time, with a
255-byte component limit and no Unicode normalization. It rejects malformed
encodings, controls, embedded separators and dot components. The imported
root must be 0755 with UID and GID zero. Below it, ordinary data files
accept 0400/0440/0444, 0600/0640/0644 and 0660/0664. Directories, ELF
files and scripts accept 0500/0550/0555 and 0700/0750/0755. Only
directories also accept 0770/0775. The importer carries numeric UID and
GID through the archive and into `stat` and `statx`. Each ID is a 32-bit
value other than `0xffffffff`. These fields describe inodes, not process
credentials: they do not implement Linux multi-user access control.

Direct Btrfs symlink targets have a separate 1–4,095
**byte** limit. They can contain slashes and relative components. The
[decoder](../scripts/kernel/DiskNode.form) checks complete UTF-8 sequences,
and rejects C0, DEL and C1 controls. Linux wrote a 17-byte target in
17 bytes in this fixture; the image builder stored a 7-byte target in 8
bytes. The inode allocation, inline payload length and RAM length must
all agree. Only the second layout includes a trailing byte, which must
be zero. The loader reads no terminator in the first layout and copies
exactly the declared target length in either case. It neither normalizes
names nor resolves links during import. The ASCII-only host staging
allowlist is unchanged.
This does not import arbitrary file names, ACLs, extended attributes,
set-id bits or arbitrary hard-link graphs.

A regular input inode may have up to 128 names within the 8,192-entry
budget. The loader checks packed inode references, parent/name/index
pairs and the exact count, then [packs](../scripts/kernel/DiskPack.form)
one body per inode. The [link case](../scripts/xps/linked_files.py)
uses Linux to make hard links within and across directories. It checks
contents, modes, numeric owners and link counts on the same filesystem
under Linux and Form. The fixture includes a UID of 70000 and a GID of
80000 to distinguish full-width IDs from truncated ones. It also tests the
symlink's own IDs separately from its target's. Eight [faults](../scripts/xps/link_layout.py) change the inode,
packed reference or directory pair on **both** metadata stripes, with
recomputed CRCs. Neither an invalid link count nor a substituted name
may reach the supervisor.

The same Linux guest creates a relative symlink whose target contains a
two-, three- and four-byte character. On both kernels the alias must be a
symlink, resolve to the correct inode and read the same fresh file. The
sixteen additional offline fixture cases cover malformed text, a nonzero
padding byte and length inconsistencies under each storage convention.
The specified refusal point is inode/data admission, not the later archive
digest check.

The [file probe](../scripts/xps/root_probe.py) reads fresh, distinct
values through two spellings of the same accented name. It reads a
255-byte component, executes a script and checks the five modes using
the installed Arch `stat` program inside each guest. The harness requires
one ordered receipt before the later manager response.

The [deadline rule](../scripts/kernel/SystemLifetime.form) exempts only
the normal 3,000-tick profile with the validated archive, boot-command
pointer and direct-tree tag. It relies on the handoff and the specified
continuations, not a theorem about systemd liveness. After the first
manager exchange the service waits at least 31 seconds of guest uptime
and queries the peer again. The harness checks the PID, timestamps,
challenge and inactive state, and stops its own running emulator. An
unexpected exit is not a successful observation. Neither this nor a
timeout establishes continuous availability.

Linux and Form boot that filesystem with `root=PARTUUID=…` and virtio-blk.
Form also repeats the test on emulated NVMe, first with the partition ID
and then with `root=UUID=… rootflags=subvol=@` and no explicit filesystem
type. A separate Linux VM boots the UUID case on emulated NVMe using a
[Linux-only early archive](../scripts/xps/linux_nvme.py). It checks the
partition start and length, filesystem UUID, read-only mount and `@` root
before switching to the real service manager. `linux_nvme_uuid` includes
the live service result. This does not mean Form loads Linux modules or
uses an initrd on this route. All three successful Form boots require `ro`.
The harness repeats the UUID case with just `ro` changed to `rw` in the
boot entry.
It records `form_nvme_rw_control` only for the loader's direct-root options
error with its matching exit status. A host error, unrelated rejection or
timeout fails the check. This refusal is a blocker, not writable-root
support. There is no remount of the installed filesystem or recovery test.

## Writable root on a disposable namespace

Run the [cold-boot test](../scripts/xps/test_volume_root.py) as an ordinary
user. It generates its own media; it takes no disk path or device name.

```sh
python3 -B scripts/xps/test_volume_root.py
```

This is the initramfs path, not the direct-disk boot above. It uses the
normal checked kernel and a single regular [guest /init](../scripts/xps/volume_root.c)
owned by UID 0. The two accepted test entries have these exact `options`:

```text
root=UUID=<filesystem-uuid> rootfstype=btrfs rw
root=UUID=<filesystem-uuid> rootfstype=btrfs rootflags=subvol=@ rw
```

Use the nonzero,
hyphenated filesystem UUID, not a partition identifier. Hex digits may be
upper or lower case. The boot manager prepends `initrd=\initramfs-linux.img`
and one space for the external initramfs. Do not repeat that token in
`options`. The [request parser](../scripts/kernel/CowLoad.form) requires
94 or 113 bytes respectively before the NUL, including that exact prefix.
The [kernel](../scripts/kernel/CowCommit.form) checks
both halves against the validated superblocks on the designated second
NVMe namespace. An explicit request cannot fall back to a RAM root or to
the two-bank format. Namespace 1 stays a snapshot.

The [named case](../scripts/xps/cow_subvolume.py) requires an exact
non-default `@` child (tree 256), not an alias for the top-level tree 5.
The root tree has 15 items. Form checks both root references and the
parent's directory item and index. Only the root, extent, selected file
and free-space trees move; the parent item and both copies of its leaf
must stay byte-identical. The selector is part of the [checked request](../scripts/kernel/RootChoice.form),
not something inferred from whichever tree is present. Omitting the
selector on this medium or asking for it on the default-only medium
must fail before running `/init`.

The [small Btrfs volume](#linux-readable-btrfs-volume) supplies the children
of `/` instead of an additional mount at `/persist`. The archive supplies
`/init`. The trees at `/dev`, `/proc`, `/run`, `/sys` and `/tmp` stay outside
the snapshot. Disk records colliding with those paths or `/init` are
refused, but a name like `/tmpfile` is a root child. File operations still
use the in-memory tree. A successful `fsync` on the test file commits the
bounded snapshot. The limits include 32 entries, one 16 KiB metadata leaf,
3.75 MiB of sector-rounded non-inline data and 2,047 bytes per relative path.
This is not a general Btrfs driver: arbitrary installed subvolumes, snapshots, compressed
writes and a long-running login boot are outside this profile.

The guest checks mount identity, capacity and cross-filesystem rename
refusals. It reverses a fresh marker from the disk, writes the answer
below a directory, renames the open file to `/tmpfile` and synchronizes it.
Both runs must return the exact probe output and status 7. A zero exit
would automatically commit the volume again, masking a missing `fsync` or
changing the disk on the cold read. Only one generation may be published.
An independent Linux guest checks the filesystem and reads the exact
inventory. A cold Form boot must read the reply, lose the volatile file
and leave every disk byte unchanged. Bad options, mismatched UUID halves,
wrong media, archive overlays and reserved names must fail before `/init`
without changing the disk. The named test also checks CRC-repaired
parent and reference corruption. Linux runs `btrfs check --readonly` and
mounts tree 5 and `@` separately, read-only, inside a disposable VM.

## Persistence on a disposable second namespace

To test storage separately, as an ordinary user:

```sh
python3 -B scripts/xps/test_persist_media.py
```

This uses the normal checked build and creates its own private files.
Namespace 1 is a snapshot. This test uses a newly created 16 MiB file on
the synthetic Q35 controller for `/persist`, **not** the root. The direct
path still rejects `rw`. This two-bank format is not Btrfs. There is a
separate [small Btrfs test](#linux-readable-btrfs-volume) below. Neither
test discovers or opens a host block device. A controller serial, anchor or checksum is not a
security boundary for untrusted hardware.

* Before leaving firmware, the direct reader still needs exactly one
  eligible root disk. It may exclude at most one non-GPT disk with
  a complete first page including padding: `PVROOT01` for exactly 32,768
  sectors, or `BTRCOW01` for exactly 262,144 sectors. Tags and sizes are
  not interchangeable. It checks the media pointer, identifier and size again
  after the read. The [selection law](../scripts/kernel/FwDiskPlan.form)
  checks the allowed state transitions under the equality branch rule;
  the exemption does not grant the supervisor permission to write.
* After firmware exit the independent [controller check](../scripts/kernel/RootBoot.form)
  requires the designated test serial and the expected second namespace.
  The supervisor uses one outstanding command, fixed descriptor pages and
  a bounded DMA buffer. It reads the anchor and both headers before using
  the newest of two consecutive epochs. It checks the selected body,
  including final-page padding. A failed command poisons the queue.
  It does not try another device after a failed offer.
  [Completion polling](../scripts/kernel/PvQueuePlan.form) has a finite
  iteration budget and samples elapsed TSC ticks every 16,384 unsuccessful
  polls. The cutoff is 2³² ticks, not a wall-clock or hardware guarantee.
* A snapshot is at most 4 MiB, including record headers and the footer.
  [Commit](../scripts/kernel/VolumeWrite.form) sends the inactive payload,
  flushes, publishes its header and flushes again before reporting success.
  The model assumes serialized access, coherent DMA, honest completion and
  flush semantics and the stated memory layout. The CRCs detect some
  damage; they do not provide authentication. A torn header can prevent
  reopening. This is not a proof of general power-failure recovery.
* One test creates a fresh marker and binary payload and reads them after
  a cold boot. Another uses an Arch service to sync a file before the
  harness stops its own live VM. A new systemd guest with a different root
  challenge must recover the exact file without receiving it in its root
  tree. The test checks the two volumes byte-for-byte and also challenges
  status failures, identity, sizes, duplicate candidates and damaged media.
* The fault controls throttle writes to five and two operations per second,
  then inject an I/O error on the second data page or the new bank header.
  A failure must not report success. The test checks the partial write and
  requires the previous data on an independent boot without the expected
  bytes in the boot files. These cuts are not a simulation of every possible
  power loss.
* The [SQLite test](../scripts/xps/journal_guest.py) runs the packaged
  Arch executable **inside** each VM. It uses a DELETE journal, synchronous
  EXTRA, two commits and an intervening rollback. The writer exits 7 to
  rule out persistence just from a successful process exit. The last two
  published banks must contain the same database, the older with a
  rollback journal and the newer without. A fresh Form VM reopens the
  database without receiving the expected key. Linux checks those same
  file bytes via a RAM disk, not a mount of the two-bank format.

### Controller placement

Before the final memory map the [EFI reader](../scripts/kernel/PciRoute.form)
examines at most 1,024 PCI I/O handles. It requires a unique eligible
segment-zero QEMU NVMe controller (`1b36:0010`) for the NVMe path. It checks
the class, function, BAR flags, alignment and aperture, and re-reads the
selected slot rather than always using 00:05.0. A second match is an error.
The tests relocate the controller and also put it downstream of PCIe
bridges with both high and low memory windows. A low BAR can fall in an
identity-mapped 2 MiB leaf. The loader checks that whole interval against
the firmware memory map; the supervisor retires a conflicting alias and
flushes translations before using the uncached device mapping. The
[post-attach check](../scripts/kernel/Rights.form) checks the actual
parent links and both uncached 4 KiB pages, the unused entries, and
the exact missing 2 MiB frame for a BAR below 3 GiB. It must be outside
the arena and framebuffer. An absent attachment cannot justify a hole.
The model requires a stable controller, the specified page tables and cache policy,
serialized access and no competing DMA. This is not discovery or validation
of the laptop's physical NVMe controller.

### Controller transfer limits

On the native EFI read path, the controller must support 4 KiB pages
(`CAP.MPSMIN = 0`). The loader records the Maximum Data Transfer Size
(`MDTS`, Identify Controller byte 77) **before** reusing the Identify
buffer. The [width check](../scripts/kernel/NvGrant.form) distinguishes
an absent or invalid record from an advertised zero. Values 1–3 use
4 KiB reads. Values 4–255 and zero (no advertised limit) permit a 64 KiB
read only when the mapping and remaining length allow it. Every native
submission checks this bound. There is no retry on I/O error. The EFI
Block I/O path does not consume this private controller state.

[The media test](../scripts/xps/test_root_media.py) boots one disposable
GPT with four QEMU controller limits (8, 16, 32 and 64 KiB). It separates
firmware traffic from native reads and compares the ordered 4 KiB ranges,
including GPT and Btrfs reads, and the guest result. Only the last run
may and must use the larger commands. The zero encoding is checked by the
Form policy, not by a live zero-limit QEMU controller. This does not
qualify another controller, sector size or physical disk.

### Linux-readable Btrfs volume

Run `python3 -B scripts/xps/test_cow_media.py` as an ordinary user. The
harness formats only an exclusively created 128 MiB regular file in a
private directory. It needs user namespaces, `mkfs.btrfs` and a Linux guest
with `btrfs check`, `mount`, `getfattr`, `setfattr`, `stat` and `sha256sum`.
Both suites use the installed `sqlite3` executable in the guest. The [home project
test](../scripts/xps/cow_project.py) also needs the installed `git`
executable in its guests. The five libc probes need `/usr/bin/cc` and
Linux headers with `statmount` by descriptor. Their executables run only
in the guests. The test never accepts a disk path. Do not put its
identification page on any existing filesystem.

See [workspace sizing and recovery](DESKTOP-STORAGE.md) for the two data
windows and the limits of the crash tests. This format is separate from the
64 MiB [Niri monitor snapshot](NIRI-DESKTOP.md#optional-private-workspace).

* This is a second namespace with a fixed single-device layout, 4 KiB
  sectors, 16 KiB leaves, CRC32C and duplicate metadata. The tree below
  `/persist` holds up to 32 entries in total, counting nested directories,
  regular files and symbolic links. Paths relative to that directory are
  at most 2,047 bytes including internal slashes, with a limit of 255 bytes
  per component. The [arena proof](../scripts/kernel/CowArenaBounds.form)
  checks 32 disjoint 2 KiB slots, the nine-byte prefix used for restore,
  the extra NUL counted for subtree moves and the record size bounds.
  A link needs a nonempty target of at most 2,048 bytes without NUL and
  mode 0777. Regular files through 2,048 bytes
  are inline. Larger ones through 3.75 MiB use one uncompressed,
  sector-rounded extent per file. All these extents together form one
  contiguous run of at most 960 four-KiB sectors in inode order, with zero
  EOF padding.
  Directories have no payload. The root must belong to UID and GID 0.
  Child inodes can have distinct 32-bit UIDs and GIDs other than
  `0xffffffff`. The [private copy-on-write records](../scripts/kernel/CowRecords.form)
  carry them separately from the two nanoseconds fields. Form clears both
  ID slots before installing timestamps. Neither the monitor volume nor the
  older two-bank format accepts IDs in those slots.
  Names, indexes, backreferences, inodes, attributes and **inline**
  payloads must fit in one 16 KiB leaf. This is not a general Btrfs
  implementation. It does not support hard links or arbitrary Linux images.
* The [attribute writer](../scripts/kernel/CowEmit.form) saves `user.*` names
  on named regular files and directories **below** `/persist`. The guest has
  eight slots in total, not eight per inode. A name is 6–255 bytes with a
  nonempty suffix; its value is 0–4,096 arbitrary bytes. Each attribute
  needs its own key, ordered by name hash on that inode. Hash collisions
  on one inode are rejected rather than dropping one of the values.
  The [reader](../scripts/kernel/CowLoad.form) checks the packed item and
  records the row and key positions. After restoring the tree, it rechecks
  the item, type and full path before installing the value on the live node.
  This does not persist attributes of the root or symbolic links, ACLs or
  security labels.
* The [writer](../scripts/kernel/CowCommit.form) validates the old graph,
  places four new leaves (root, extent, filesystem and free space) away
  from live blocks and writes both stripes. Allocating, replacing or
  dropping a run also replaces the checksum and block-group leaves. The
  staged graph is checked again before publication. Live data is not
  overwritten by its replacement. The writer flushes before publishing
  the 64 MiB superblock, flushes again before the 64 KiB superblock and
  requires a final flush before reporting success. Failure poisons the
  queue. The tests check both required changes and unchanged regions.
* The tests require an independent Linux VM to check the resulting image,
  mount a snapshot read-only and verify file names, sizes, ownership, modes
  and hashes. Fresh Form guests must recover, replace and unlink files.
  A separate service sync must survive without a successful exit commit.
  Nonzero exit and an oversized update must leave the image unchanged.
* A separate [Linux exchange](../scripts/xps/cow_linux.py) writes only a
  new temporary copy of that synthetic image. Linux computes a SHA-256
  reply from a random 2,048-byte file, changes the marker and removes the
  empty file. After unmount, a filesystem check and a read-only inventory,
  a fresh Form guest must recover the reply and original bytes from disk,
  unlink the reply and update the marker. Another Linux VM checks the
  resulting generation read-only. Neither the payload nor the reply may
  occur in the recovery archive.
* The [mount probe](../scripts/xps/cow_mount.c) checks that the attached
  volume appears once as `form-persist` on `/persist`, device `0:25`. It
  compares path and descriptor metadata, mount lists in both directions
  and the `/proc` views. `RESOLVE_NO_XDEV` must reject crossing into or
  out of the volume but allow opening its marker from inside. Writing
  4,097 bytes charges two data sectors. Unlinking the file restores those
  sectors without changing the open descriptor’s device. A second
  [probe](../scripts/xps/cow_dirswap.c) tries exchanging a directory
  with its descendant and a swap that would produce a 2,048-byte relative
  path. It checks both refusals leave the tree intact, then repeats the
  swap at 2,047 bytes. An open directory descriptor must still find the
  original children. The harness exits nonzero and requires the entire
  test image to be unchanged.
* A separate [rename client](../scripts/xps/cow_rename.c) tries moving a
  file and replacing an empty directory with a populated one. A 2,048-byte
  relative destination, including a renamed child, must fail before
  detaching either inode. The client checks both names, their contents,
  and an open directory descriptor. Both moves at exactly 2,047 bytes must
  succeed under seven nested directories with 255-byte names. After
  commit, a cold Form guest must read the marker and both files, and Linux
  must confirm the [twelve-entry inventory](../scripts/xps/cow_tree.py).
  A longer path on RAM is not subject to this volume limit.
* The [attribute client](../scripts/xps/cow_attrs.c) sets empty and binary
  values on a file, moves it out of its parent directory and reads it via
  the still-open descriptor. It sets attributes on both the file and directory.
  A second commit replaces two values and removes the empty one. After
  **each** commit the harness checks the leaf, a cold Form boot without the
  test values in its input archive, and a [read-only Linux guest](../scripts/xps/cow_attrs_linux.py)
  using `getfattr`. The cold read must leave the entire disk unchanged.
  A second run starts from a fresh marker and lets a Linux guest create the
  directory, file and all four attributes with `setfattr`. Form must read
  those values, replace two and remove the empty one. Linux then checks
  the full result on a read-only snapshot.
* The [catalog test](../scripts/xps/test_cow_media.py) starts with the
  Linux marker and adds 31 files. This fills all 32 entries and uses 162
  keys without attributes (two for the root and five per file). The
  [workspace proof](../scripts/kernel/CowArenaBounds.form) allows eight
  additional attribute keys, for 170 in total. A new Form boot
  reads every value, then replaces the last file. Linux checks the result.
  Adding a 33rd entry must fail without changing the saved image. Even
  32 entries need not fit if their names or inline bodies are too large.
* A separate capacity test uses all eight attribute slots on the marker.
  It first saves a 4,096-byte binary value with a 255-byte name. It then
  replaces that value with 33 bytes and adds 31 nonempty files, reaching
  170 keys. These are **different** generations because all the items must
  fit in one leaf. Both require a cold Form read and a Linux check. A ninth
  attribute or a 4,097-byte replacement must fail with `ENOSPC` and leave
  the previous values intact.
* The [full workspace test](../scripts/xps/cow_workspace.py) saves all 960
  sectors, rotates between disjoint generations and reads each back in a
  fresh Form guest and in Linux. It injects an interrupted publication and
  checks the old file, a one-byte overflow, sector rounding, corruption in
  the last sector, repaired-checksum padding and a displaced live extent.
* The project test boots a disposable systemd root twice. A service creates
  a guest-only `/home/guest` link to `/persist/project`, initializes an
  offline Git repository there and commits a fresh note and a 3 MiB file.
  Its compressible prefix keeps the Git object small. The worktree file
  uses the full 3 MiB on disk. A read-only Linux
  guest checks the filesystem, Git objects, index, branch and file bytes.
  The second Form boot must reopen that commit without the expected note
  or commit ID in its root and leave the volume unchanged. This exercises
  one small worktree, not arbitrary home directories or a writable root.
* A [small libc client](../scripts/xps/cow_tmpfile.c) runs inside each guest
  on separate copies of the same fresh filesystem. It writes an unnamed
  file, gets `EEXIST` for the marker name, retries under a vacant name and
  checks the inode, mode, contents and link count. It closes a second,
  exclusive temporary file without publishing it. Neither the client nor
  the challenge is supplied to the cold Form reader. Linux must check and
  mount the committed image and find only the marker and the new report.
* The nested test starts with a Linux-created tree in which an inode sorts
  before its parent. Two directories have children with the same name.
  Form must write through a symbolic link, remove entries, and create a
  directory, a file and a link. Linux checks the new tree and a cold Form
  boot reads it without the replacement bytes in its archive. Seven more
  cases corrupt directory, link, backreference and index fields and repair
  the checksums on both copies. The boot must refuse them before running
  the guest's init process and must not modify the image.
* A second [nested test](../scripts/xps/cow_tree.py) uses a symlink owned
  by 1001:1002 to update a file owned by 70000:80000 in a directory owned
  by 0:81. Form must report these distinct IDs before and after the edit.
  A Linux guest checks the complete updated tree, then a cold Form guest
  checks the IDs and reads the update through both links. The next guest
  writes a 2 MiB file through the chain. It uses numeric `chown`
  arguments to change just the group, just the user, both IDs and the
  ownership of a link without changing its target. Linux must confirm the
  entire inventory. A cold Form guest must recover the new IDs and file
  digest with no replacement data or expected hash in its archive.
  These checks do not establish permission enforcement or a writable root.
* The [exchange test](../scripts/xps/test_cow_media.py) uses GNU `mv`
  with `--exchange --no-copy -T` to swap that full file and a short file
  in another directory on the same volume. Both owners and both hashes
  must follow the files. The unchanged symlink chain must resolve to the
  short file now at its target. A cold Form guest checks those results
  before a separate Linux guest checks the complete read-only inventory.
  Next the guest uses the same command to swap `profile/cache` and
  `run/session`, each containing a file named `value`. A relative link
  moves with its directory. The cold Form reader must follow it to the
  full file and check both owners and file digests. Linux checks the
  [entire 14-entry tree](../scripts/xps/cow_tree.py). These namespace
  changes are serialized and become durable only after commit.
* Through the new link, the test writes 8,251 bytes.
  Linux writes back a 16,575-byte file using only the two files on
  disk. Form must read the Linux result and grow it to 128 KiB alongside
  a 2,049-byte sibling. Finally both go back inline. The test compares
  each Form emission's changed regions, data checksums and free-space
  entries with the [independent disk checks](../scripts/xps/cow_sectors.py).
  Linux must check and mount each image; a fresh Form guest must read
  both files. Seven additional cases corrupt data, padding, checksum
  coverage, extent offset, ownership, usage or a free-space gap.
* Here the SQLite test requires the last two Btrfs generations, including
  the journal in the preceding one. It checks header fields, four page
  numbers and rollback samples. Both cold readers use the Form-written
  filesystem. Linux mounts a snapshot read-only and checks the exact file
  digest, integrity result, fresh key, revision, payload and row count
  before unmounting. Neither reader is given the expected key or database.
  These are transaction tests, not a proof of all journal crash points.
* Injected failures target a flush and each superblock write. With the old
  superblocks intact the previous content must be readable. If valid
  superblocks disagree, reopening must fail before `/init` rather than guess.
  Six graph corruptions with recomputed CRCs must also be refused without
  writes. These cases do not prove general crash recovery or Linux writable
  root compatibility.

## Evidence and limits

The normal publisher checks the supervisor before use. Form checks the
loader's declared flows, effects, metering and linked machine code. The
packager compares the complete executable text of the EFI application to
its checked ELF twin and checks the data and relocation layout. The x64
firmware ABI, mode switch, port I/O and fixed copy routines are explicit,
pinned machine boundaries. These checks are not a proof of firmware, QEMU,
external packages, hardware behavior or complete Linux semantics.

To fit the linked supervisor's machine evidence, the [publisher](../scripts/kernel/machine/BindPublish.form)
packs proof rows using checked window endpoints. It still refuses more
than 320 windows. The [input ledger](../scripts/kernel/machine/BindRetain.form)
keeps each path separately, including paths with identical contents. It
can reuse a retained payload only after an equal-length byte-for-byte
comparison with an earlier entry. All paths are reread after checking;
there is no digest-only shortcut. The limits are 4,096 entries and a
128 MiB byte arena. This assumes private staging, a trusted compiler and a
stable filesystem during each check, not protection against a hostile host.

The [stack receipts](../scripts/kernel/machine/StackSpelling.form) name
each generated node once. The proof reconstructs a code node from its
start, end, slot count, body and ABI. Form must reduce it to the original
node and check the numeric witnesses; the rule does not declare an
arbitrary node generated. This avoids repeating all five fields in the
[emitted terms](../scripts/kernel/machine/BindRates.form) without raising
the proof job size limit or dropping a proof.

The [loaded-image proof](../scripts/kernel/machine/BindLoaded.form) checks
all 5,160 read-only bytes in this build. After a 51-byte prefix it splits
the remaining 5,109 bytes into adjacent ranges of 2,554 and 2,555 bytes.
The [instruction grammar](../scripts/kernel/access/Grammar.awk) names the
suffix at adjacent calls within a page so that its remaining instruction
count can be checked separately. Form still checks the complete quoted
page and its frame boundaries. Neither split raises the checker limits.

The [Binder review](../scripts/kernel/machine/BindReview.form) submits 21
separate Form roots. Together their signatures and proof applications must
cover all 328 laws in the [link profile](../scripts/kernel/machine/LinkProfile.form),
each at its declared type. The [coverage test](../scripts/kernel/test_linked_bytes.py)
checks both inventories, including the packing, retention and byte-sharing
laws. The [cell spelling proof](../scripts/kernel/machine/BoundRows.form)
checks the 23 short byte names against explicit byte constants. Changing
a name’s value must fail even if a generated cell happens not to use it.
Splitting the checks is not permission to omit a law.
[Plain proof panels](../scripts/kernel/machine/BindPublish.form) prefer
a charged boundary at 142–144 rows, except for the special first panel.
On the supervisor with bounded peer selection, the earlier preference
for 141–144 rows needed a 321st physical sector. Changing the preference
keeps the same 320-panel and 320-sector limits, 144-row panel limit
and byte limits for both proofs. No row or byte is omitted.

Before exiting boot services, the loader checks both allocations against
that attempt's UEFI 2.11 x64 memory map. The 3 MiB supervisor window
[1 MiB, 4 MiB) includes zero-initialized storage, not just the ELF file
contents. Its 768 pages and the separate 1 GiB arena's 262,144 pages
must each appear exactly once as non-runtime loader data. The Form
[map laws](../scripts/kernel/EfiMapPlan.form) check the disjoint ranges
of marks, the erase length and the initial count of 262,912. Split or
unordered descriptors are fine. A stale key requires a fresh map **and**
a fresh coverage check. The Form
loop rule requires no missing pages and no unconsumed map bytes on success.
This cross-checks the firmware's account. It cannot prove firmware honesty,
physical isolation, or that no device can still access the memory.

The [board check](../scripts/kernel/Board.form) now uses each attempt's
memory map before handing control to code that assumes legacy PC ports.
It looks up the ACPI 2.0 configuration-table entry, checks the RSDP and
follows a bounded XSDT. Every table read requires a backed span in an
allowed descriptor. The XSDT, FADT and MADT must be distinct, disjoint
and checksummed; ambiguous selections are refused. This profile requires
an 8042, legacy CMOS RTC and PIC compatibility, and at least one enabled
local APIC or x2APIC entry. A failed board check before the first exit
returns `EFI_UNSUPPORTED`. After an unsuccessful exit attempt, a failure
on retry stops the handoff. The checks do not evaluate AML, route physical
interrupts, park extra processors or establish that a device really works.
Only the [self-contained Arch path](XPS-ARCH.md#how-processors-join) uses
the new AP startup and parallel user execution transport. The larger
embedded image limit does not increase the 64 MiB external carrier limit.

On the external transport with the Linux EFI initrd vendor path present,
the loader uses UEFI 2.11
LoadFile2 before ExitBootServices. It checks the returned path, status and
exact length. After exit it compares the archive with the SHA-256 digest in
the same boot package before handoff. This binds the fixture, not the
publisher's identity. It does **not** implement Secure Boot. Only absence
of the vendor device permits looking for an archive on disk. A malformed
response or substituted archive is terminal.

`python3 -B scripts/xps/test_root_media.py` also exercises the bare-media
case. It needs `mkfs.btrfs` with `--rootdir`, `--subvol` and `--compress`.
It formats **only fresh regular files** with no discard or host mount. On this
path the EFI reader finds the default subvolume by its root-tree entry,
then reads `/initrd` from that tree, not the same-named top-level decoy.
It also accepts an ordinary top-level root. The reader checks metadata
CRCs and the checksum tree's CRC32C for each referenced 4 KiB data sector
before decoding plain or Zstandard extents. Each Zstandard extent has its
own dictionary-free frame and independent history. For the last partial
sector, the decoded length must cover the complete requested file range,
including when the frame ends exactly at EOF rather than sector alignment.
Only zero padding up to the next sector is accepted. The package digest
still checks the complete resulting file separately.

The fixture uses SINGLE data and DUP system and metadata chunks on one
device. SINGLE system and metadata also work. For DUP the loader requires
two disjoint stripes on that device and reads both copies of a node.
It accepts a single checksum-valid copy or two identical valid copies.
A failed device command is terminal. No copy is written back to disk.
The media test damages each copy independently and requires the same PID 1
receipt. It then damages both, or supplies two different checksum-valid
nodes, and requires rejection before the supervisor starts.

On the direct path the [gap reader](../scripts/kernel/DiskGaps.form)
can zero-fill omitted ranges on regular files with the NO_HOLES feature.
[Unwritten extents](../scripts/kernel/DiskPrealloc.form) must have valid
backing but return zeros without reading that data. The media test compares
five Linux-created files, including leading, internal, trailing and whole
file holes and preallocation. It also checks byte accounting, extent shape,
overlap, backing and checksums with intentionally malformed copies.

The tests also reject a changed default, a wrong final-sector checksum with
valid metadata CRCs, and damaged inner frame length and padding with repaired
filesystem checksums. This is a bounded reader for a QEMU NVMe controller,
namespace 1, 512-byte blocks, a narrow GPT layout and a clean single-device
Btrfs fixture (16 KiB nodes and up to 65,536 indexed checksums). The
compact path admits up to 32 ordered chunks. The direct reader also admits
a [level-one chunk tree](../scripts/kernel/BtCatalog.form) with up to
8,192 mappings. It checks the SYSTEM bootstrap, node identities, child
generations, exact first keys, ordering and device allocation totals before
using the new catalog. Four paired corruptions change a separator, a
generation, an extent or the byte charge with both mirror checksums
repaired. Each must stop before the supervisor. The reader does not mount
the installed root, handle arbitrary subvolume paths, write to disk or
repair filesystems.

On full-sized media the loader checks superblocks at 64 KiB, 64 MiB and
256 GiB. It requires at least two valid copies, all valid copies identical
except for checksum and location, and each valid copy at its own address.
It does not vote away a stale generation, a misplaced valid copy or a
failed read. [BtBallot](../scripts/kernel/BtBallot.form) checks the 27
status triples against the actual decision plan. The media controls use
a 4,096-entry tree and test each single checksum loss and six refusals.

The direct-media controls additionally challenge high LBAs, partition and
filesystem IDs, `rw` requests and mismatched subvolume references, including
metadata with recomputed checksums. These are observations of selected
inputs under emulation, not a proof about a physical disk.
