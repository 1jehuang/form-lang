# Can Form boot Arch userspace on this XPS?

**Not a drop-in replacement. Keep the installed kernel and recovery path.**
This is a differential boot test, not an installer. It is separate from the
[returning scanner](XPS-UEFI.md).

## Why a successful comparison still rules out installation

There is a direct boot blocker before any userspace test matters.
[EfiEntry.form](../scripts/kernel/EfiEntry.form) requires RDRAND and
checks CPUID leaf `0x40000000` for `TCGTCGTCGTCG`. Otherwise it returns
`EFI_UNSUPPORTED`. On the reference Dell XPS 14 DA14260, user-mode CPUID
on all 16 logical CPUs reported RDRAND, NX and SYSCALL but **not** that
TCG identity. This is an observed precondition failure, not a physical
boot attempt. Do not remove the check: it protects a test-only handoff.

The installed Arch system also uses a writable Btrfs root. The Form disk
path explicitly rejects `rw`; it imports a bounded tree into volatile
memory. Direct disk boots can now stay up past the archive test deadline,
but there is no general persistent writable root. A working VM does not
supply hardware support for the physical NVMe controller, Intel graphics,
I²C touchpad, Wi-Fi, audio, suspend or multicore power management.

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
mounting, KVM, persistent firmware variable store, pass-through, network or
host share are required. The scratch filesystem must support sparse files
with a logical size of 4,096,805,658,624 bytes. This is not a request
for that much free space: the test only populates small parts of the image.

* Exit **1**: JSON lists differences from a working Linux control.
* Exit **2**: a prerequisite, verification step or measurement failed.
* Exit **0**: only the listed guest comparisons passed.

All three JSON outcomes keep `physical_boot` and `drop_in` false and list
`drop_in_blockers`. The comparison does not probe the host's CPUID, flash
or physical drives. A separate direct-boot control uses the same checked
EFI image and the same private snapshot-backed NVMe medium twice, without
systemd-boot. With the TCG CPUID signature suppressed, OVMF must explicitly
report `Unsupported` for that entry with no Form output. With the signature
present, the ABI observer must match Linux. A timeout, crash, different
failed boot entry or missing positive control is not evidence of refusal.
Both invocations use TCG, not KVM.

## What runs

Each side gets new scratch files and a single-vCPU Q35 VM per boot.
The default is 512 MiB. A second display case uses 2,560 MiB to move the
video aperture. For the paired initrd cases, OVMF starts systemd-boot
on a disposable emulated NVMe namespace. The FAT partition contains one Boot Loader Specification Type #1
entry. The paths, options, boot manager and newly constructed RAM disk are
identical between the pair. Only `/vmlinuz-linux` changes. The second GPT
partition stays empty. The entry selects `/init`, not a physical root. This
checks the handoff, not support for every Linux command-line option.

The main RAM disk is a fresh newc archive compressed with the packaged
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
The media test changes lengths, alignment, frame bounds and the expanded
digest independently while retaining a valid carrier digest.

Form-built user programs compare ordered, signed syscall results. These
include filesystem contexts and detached mounts, read-only bind remounts,
netlink acknowledgement order, inotify events, descriptor limits and
hierarchical task limits. The [syscall catalog](LINUX-SYSCALLS.md) lists
routed selectors, **not** 317 fully implemented Linux system calls.

The display cases repeat the headless route observer with virtual video.
The guest checks framebuffer operations including a masked physical address.
Separately the harness reads the virtual PCI aperture (0x80000000 or
0xc0000000) and checks all 2,048 pixels in the guest's color pattern. It
also compares a fresh four-key sequence sent to the VM with events read
through its input device. It does not capture the user's display, read the
physical keyboard or inject input into any host application.

The [firmware handoff](../scripts/kernel/EfiVideo.form) accepts two linear
32-bit color orders, including their matching bitmasks. It bounds the stride
and image and rejects overlap with the boot allocations. Upper apertures
need a vacant fourth supervisor slot and at most 17 new page tables. The
mapping assumes stable device ownership, at least 36 physical address bits,
four-level paging, NX, the expected cache attributes and serialized early
boot. The tests do not exercise every format, a BAR above 4 GiB or mode
setting on an Intel GPU.

The packaged shell exercises pipes and the console. A private target runs
real systemd as PID 1 and starts and stops a second oneshot service. The
receipt checks the parent, cgroup membership, `TasksMax=3` (one task in
use), `LimitNOFILE=64:64` and the file-table counters. Both start and stop
must succeed. Printing a version, a lone completion marker or reaching the
tick limit is insufficient. An **initrd** manager may hit the deliberate
guest limit (status 124) **after** the required receipts.

## Direct system tree, without an initrd

The direct fixture builds fresh sparse GPT images with 8,001,573,552
logical 512-byte sectors, a 1 GiB ESP and the data partition starting at
LBA 2,099,200. The Btrfs system fixture fills the data partition down to
the last whole 4 KiB sector (4,095,730,847,744 bytes). It is sparse: the
harness copies populated extents and checks a bounded sparse digest, not
a linear read of four terabytes. Separate corruption cases use a compact
256 MiB filesystem. The system fixture has a top-level default and sibling
subvolumes `@`, `@home` and `@log`.
A fresh value under `@` must reach the service without sibling or top-level
decoys. The tree includes the Arch `/sbin/init` symlink chain. Form checks
the selected tree against a separately constructed size and digest, not a
preloaded copy of the files. The bounded importer reserves up to 4,096
entries, uses ordered inode lookup and sorts names before a stable
directory-first pass. It rejects duplicate paths and duplicate row use.
This does not make a full installed filesystem fit in the boot arena.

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
type. The latter two are Form-only tests, **not** claims of a native Linux
NVMe comparison. All three successful Form boots require `ro`. The harness
then repeats the UUID case with only `ro` changed to `rw` in the boot entry.
It records `form_nvme_rw_control` only for the loader's direct-root options
error with its matching exit status. A host error, unrelated rejection or
timeout fails the check. This refusal is a blocker, not writable-root
support. There is no remount of the installed filesystem or recovery test.

## Evidence and limits

The normal publisher checks the supervisor before use. Form checks the
loader's declared flows, effects, metering and linked machine code. The
packager compares the complete executable text of the EFI application to
its checked ELF twin and checks the data and relocation layout. The x64
firmware ABI, mode switch, port I/O and fixed copy routines are explicit,
pinned machine boundaries. These checks are not a proof of firmware, QEMU,
external packages, hardware behavior or complete Linux semantics.

Before exiting boot services, the loader checks both allocations against
that attempt's UEFI 2.11 x64 memory map. Every 4 KiB page in the 2 MiB
supervisor window and the separate 192 MiB arena must appear exactly once
as non-runtime loader data. Split or unordered descriptors are fine. A
stale key requires a fresh map **and** a fresh coverage check. The Form
loop rule requires no missing pages and no unconsumed map bytes on success.
This cross-checks the firmware's account. It cannot prove firmware honesty,
physical isolation, or that no device can still access the memory.

With the Linux EFI initrd vendor path present, the loader uses UEFI 2.11
LoadFile2 before ExitBootServices. It checks the returned path, status and
exact length. After exit it compares the archive with the SHA-256 digest in
the same boot package before handoff. This binds the fixture, not the
publisher's identity. It does **not** implement Secure Boot. Only absence
of the vendor device permits looking for an archive on disk. A malformed
response or substituted archive is terminal.

`python3 -B scripts/xps/test_root_media.py` also exercises the bare-media
case. It needs `mkfs.btrfs` with `--rootdir`, `--subvol` and `--compress`.
It formats **only fresh regular files** with no discard or mount. On this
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

The tests also reject a changed default, a wrong final-sector checksum with
valid metadata CRCs, and damaged inner frame length and padding with repaired
filesystem checksums. This is a bounded reader for a QEMU NVMe controller,
namespace 1, 512-byte blocks, a narrow GPT layout and a clean single-device
Btrfs fixture (16 KiB nodes, up to 32 ordered chunks and 65,536 indexed
checksums). It does not mount the installed root, handle arbitrary subvolume
paths, write to disk or repair filesystems.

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
