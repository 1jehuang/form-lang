# Linux distribution compatibility checks

These tests ask whether a specific stock userspace can do the same work on
Linux and Form. They do **not** boot the default targets of five installed
distributions. All writes are to disposable guest memory. No host root is
bound into the VM, and no partition, network interface or physical device is
assigned to a guest.

## Reproduce the comparison

Use a trusted checkout and public inputs as an ordinary Linux x86-64 user.
The [runner](../scripts/kernel/check_distributions.py) takes local archives,
not a directory of extracted files. Obtain the exact releases independently
and authenticate them with a trusted release key or independently verified
image digest. The SHA-256 values in `RELEASES` and
[arch_root.py](../scripts/kernel/arch_root.py) pin the compressed bytes and
resulting newc. They identify the test inputs, not their publisher.

| Userspace | Local filename | Entries | newc bytes |
| --- | --- | ---: | ---: |
| Alpine 3.22.8 | `alpine-minirootfs-3.22.8-x86_64.tar.gz` | 517 | 8,370,028 |
| Debian 13 trixie | `debian-trixie.tar.gz` | 5,448 | 125,169,168 |
| Ubuntu Base 24.04.5 | `ubuntu-base-24.04.5-base-amd64.tar.gz` | 3,414 | 82,694,824 |
| openSUSE Leap 16.0 | `opensuse-leap-image.x86_64-1.0.0-networkd-Build18.134.tar.xz` | 7,193 | 140,807,636 |
| Arch 2026.12.01 | `archlinux-bootstrap-x86_64.tar.zst` | 33,413 | 570,171,572 |

The Debian input is the single compressed amd64 root layer, not the OCI
manifest or a tar of the whole image store. The local manifest has SHA-256
`44d3090379a2b9c3035efbb6c4176fcd8f10c4ee8cb929b545126f6dc320b02f`.
The [converter](../scripts/kernel/rootfs.py) never runs image code or
extracts the filesystem onto the host. It copies regular-file hard links
as independent files, represents basic modes and IDs, and leaves device and
procfs setup to the guest. It is not a general OCI layer merger, filesystem
backup tool or sandbox for unknown archives.

This run uses Python 3.14, Linux `7.3.6-arch1-2`, QEMU x86-64 11.1.4 and
KVM. The reference VM needs `/usr/lib/modules/$(uname -r)/vmlinuz` with
built-in initramfs, ELF and serial console support. Allow space for the
expanded archive, newc and Linux initrd, and 2 GiB per running VM. The
openSUSE loader requires x86-64-v2 features even to start the shell.

```sh
roots=/absolute/path/to/archives
bash scripts/kernel/build.sh form-kernel
.lake/serverless/form-os check
python3 -B scripts/kernel/test_distributions.py -v
python3 -B scripts/kernel/check_distributions.py "$roots"
```

Use `--only debian`, for example, to run one root. The script requires a
checkout-matched publication and rechecks it and the kernel digests after
each root. Use a stable checkout and kernel throughout. It rejects changed
archive or newc contents, ambiguous init handoff, missing output, extra
output in the workload transcript, changed package versions and unclean
Form exit. Two guests producing the same wrong answer is a failure.

## What a match means

For each row below, Linux boots in a diskless QEMU TCG VM. A small first
newc member provides `/init` and console devices. The second member is
exactly the newc provided to both Form backends. On Form, `--root` selects
guest UID 0, not host privileges. The distribution's `/bin/sh` is PID 1.
A fresh token challenges each workload. The runner derives the expected
output separately from the guest and checks the image again after each VM.
The Linux reference stops after the complete terminal line. This does not
exercise Linux shutdown. Form must additionally report a normal zero exit.

| Roots | Workload | Required observations |
| --- | --- | --- |
| All five | Shell and package database | OS identity, three installed packages and an absent package with status 1 via apk, dpkg-query, rpm or pacman. Resolve relative symlinks and dot components, execute a pipeline with a clean environment, gzip and extract a tar, rename a file, check both binary and text SHA-256 values. |
| Debian, Ubuntu | [dpkg transaction](../scripts/kernel/dpkg_transaction.py) | Build two local packages with dpkg-deb, install, upgrade, remove an obsolete file, purge. Verify package records, binary contents and a separately unchanged base status file. |
| openSUSE, Arch | systemd-tmpfiles | Apply create rules in a fresh guest root, check modes and a relative symlink, preserve a local edit across the second apply, remove the tree using an explicit cleanup rule. |
| openSUSE, Arch | systemd-sysusers | Create a group and account with ID 278 in a fresh guest root. Check both files in full, including the challenge in the account description, modes 0644 and identical results on replay. |

These are eleven isolated workloads on three backends. The dpkg case uses
a normal `./` control directory and refuses unsafe I/O, but the test data
has no maintainer scripts and the guest root is volatile. It does not
prove durability or qualify an in-place distribution upgrade. The tmpfiles and sysusers
cases run standalone helpers, **not** systemd as PID 1. Neither modifies
accounts on the host or in the original archive.

## Service-manager comparison

The optional manager test is separate from the eleven workloads. Run each
root on its own so a failure in one does not hide the other:

```sh
python3 -B scripts/kernel/check_distributions.py "$roots" --units arch
python3 -B scripts/kernel/check_distributions.py "$roots" --units opensuse
```

This uses the [same unit graph and entry](../scripts/kernel/test_system_units.py)
on all three backends. It disables generators and the default transaction.
The first service must run as a direct child of PID 1, find no previous
state and write `committed` under `/run`. The second requires the first,
reads the file and requests a manager exit of **23** on success. The
launches are untraced. Missing, duplicate or reversed markers fail, as do a
normal zero exit and a success marker without the required exit evidence.

Linux needs a C compiler with static libc for the small outer `/init`.
It runs **only inside the VM**, mounts the guest API filesystems and starts
the manager in a new PID namespace so that the parent can check its real
wait status. The manager runs as PID 1 there. The guest root is the same
checked newc as for Form. Form runs the entry as its own PID 1 and must
supply both the exit report and matching launcher status. This exercises
two explicit oneshot units in container mode, not a normal multi-user boot.

**Arch and openSUSE both passed** this comparison on Linux, Form KVM and
Form TCG. The producer ran before the consumer and the manager exited
with status 23 in all six runs. Two separate untraced openSUSE runs on
Form also confirmed launcher status 23 and the final `exit 0x17` report.

At commit `c4d229fab`, Arch passed, but the openSUSE manager could not
spawn the producer. A separate diagnostic trace showed it opening fdinfo,
calling `fstat` and closing the file without reading. The manager requires
a regular file.
The metadata probe passed on Linux and caught the character-device
fallback on both Form backends. The [descriptor path](../scripts/kernel/Stat.form)
now reports regular-file metadata for an anonymous proc snapshot.

openSUSE still logged warnings about child identification, the command
line, console handling and unsupported mounts. The units checked their
own parent and transferred state despite those warnings. This test does
not establish general service supervision or a normal system boot.

## Independent controls

```sh
bin=$PWD/.lake/serverless
python3 -B scripts/kernel/test_mkdir_dot.py -v
python3 -B scripts/kernel/test_ofd_locks.py -v
python3 -B scripts/kernel/test_pidfdinfo.py -v
python3 -B -m unittest -v scripts.kernel.test_refinement.Refinement.test_record_ownership
python3 -B scripts/kernel/test_distribution_contract.py -v
python3 -B scripts/kernel/test_vcpu_features.py -v
python3 -B scripts/kernel/test_manycpu.py --kernel "$bin/form-kernel" --abi-only
python3 -B scripts/kernel/test_manycpu.py --kernel "$bin/form-kernel"
python3 -B scripts/kernel/test_virtual_platforms.py --kernel "$bin/form-kernel.elf" --pack "$bin/pack"
ALPINE_MINIROOTFS="$roots/alpine-minirootfs-3.22.8-x86_64.tar.gz" \
  python3 -B -m unittest -v scripts.xps.test_alpine_init
```

* The [Alpine EFI test](../scripts/xps/test_alpine_init.py) uses a **different**
  fixture. It stages a small BusyBox root and guest-only inittab. It checks
  four distinct child PIDs, parentage, reaping, offline apk state and a
  wrong-version refusal in Linux and Form, plus the Form poweroff receipt.
  It requires the EFI comparison's local OVMF and reviewed systemd-boot
  files. It does not install anything into an EFI system partition.
* [Directory controls](../scripts/kernel/test_mkdir_dot.py) check raw syscall
  results and unchanged inodes. A resolved final `.` or `..` now gives
  `EEXIST` for mkdir, not `EINVAL`. Missing, nondirectory and invalid-fd
  prefixes must still fail. A file and final symlinks (including a
  dangling link and a cycle) followed by slashes give `EEXIST`. The same
  names as intermediate components must still fail appropriately. Six
  rename and removal differences remain pinned separately.
* [Open-description controls](../scripts/kernel/test_ofd_locks.py) compare
  POSIX and OFD locks on regular files. They exercise conflicts, PID
  reporting, shared and independent opens, an interrupted waiter, fork,
  descriptor reuse, flock conversion and queued rights. Receiving the
  descriptor, consuming bytes without the rights and closing the unread
  endpoint are distinct last-reference paths.
* The [pidfd test](../scripts/kernel/test_pidfdinfo.py) keeps a child alive
  on a pipe, reads the decimal identity through a duplicate and descriptor
  33, then checks notification, zombie state, exit 31 and fresh reads after
  reap. Before each read, it checks for a regular file (0444) with zero size
  and zero `st_rdev` using `fstat`, empty-path `fstatat` and `statx`. These
  operations must not consume the contents. Linux and Form agree on the two
  PID fields, not the rest of fdinfo.
  In particular, Linux exposes a reused pipe without PID fields. Form
  returns `ENOENT` for that pipe. Only Form is required to keep an older
  unread snapshot intact through both descriptor closure and reap.
* The [CPUID probe](../scripts/kernel/test_vcpu_features.py) drives the
  checked launcher assembly with all 128 subsets of seven optional bits
  and rejection controls. It also checks guest instructions and compares
  KVM results to the local supported table. Leaf 1 may retain SSE3, SSSE3,
  CMPXCHG16B, SSE4.1, SSE4.2 and POPCNT. The extended leaf may retain
  LAHF/SAHF. RDRAND remains independently required. This is not AVX support
  or a guarantee that every host has v2. [Worker checks](../scripts/kernel/test_manycpu.py)
  sample feature consistency at each observed virtual CPU ID, not simultaneous
  execution on that many physical cores.
* [Two diskless TCG machines](../scripts/kernel/test_virtual_platforms.py)
  use one Multiboot ELF and one packed static probe. QMP checks the paused
  machine, CPU, single vCPU, bridge, RAM, empty block inventory and lack of
  a PCI network device. Guest CPUID separately checks the vendor, signature
  and RDRAND. Both must match native private mapping isolation across fork,
  a 69,635-byte pipe transfer, EOF and child exit 37. The profiles are
  `pc` / `8086:1237` / IvyBridge-v1 / 384 MiB and `q35` / `8086:29c0` /
  EPYC-v1 / 768 MiB. These are emulated configurations with explicit TCG
  feature selections. They do not establish native Intel or AMD support.

## Measured results

Published Form OS image: `1b89915b8fb6c0c258856d352365c9193cb16279cbaac882afb909b796fdec44`.
The eleven ordinary workloads each matched the independent expectations on
Linux, Form KVM and Form TCG (33 comparisons). The two systemd service
comparisons above are additional. The two diskless machine profiles, the
Alpine EFI pair and the ABI and worker samples through 96 virtual CPUs
passed separately.

The complete comparison ran with host affinity limited to CPUs 0–3
(`taskset -c 0-3`). An earlier Linux reference VM stopped in IO-APIC
timer initialization before the Ubuntu workload. That run did not count
as a match. The guest commands and acceptance criteria did not change.

## Proof and compatibility boundaries

[OS-PROOF](OS-PROOF.md) separates the installed code and machine claims
from the conditional source-level results. [Mutation tests](../scripts/kernel/test_distribution_contract.py)
change executable paths, then update the local source digest and require
a specific flow or policy refusal, including coordinated changes to a
companion plan. They do not replace the normal build. The utilities, Linux,
QEMU, firmware and test harnesses are not Form proofs. No legacy Lean-only
claim is promoted by these runs.

For actual service-manager, terminal and pacman cases see the separate
[Arch checks](RESIDENT.md#boot-and-check-the-arch-bootstrap). Do not infer
normal boot on openSUSE or a display/login session from the shell matrix.
See [ABI limits](LINUX-SYSCALLS.md) for other gaps. General hardware
ownership, networking, power management, writable crash recovery, arbitrary
init systems and production reliability remain open.
