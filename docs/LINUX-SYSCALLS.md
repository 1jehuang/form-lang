# Linux userspace ABI in Form Kernel

The [application guest](RESIDENT.md#linux-applications) runs unmodified
**x86-64 Linux ELF** programs against Form's own system calls. The guest
uses the Linux register and error conventions. It does not invoke a host
syscall by number on the program's behalf. It is **not** a complete Linux
userspace ABI or a kernel that can boot an arbitrary distribution.

There are **317 routed numbers**, not 317 claims of full Linux semantics.
The catalog distinguishes 279 **core** entries from the **38** historically
frozen **compatibility** entries. Both sets are enabled together. The
latter is a reviewed list, not a definition of which Linux calls are old.
No caller has to negotiate a tier. In the absence of an installed filter,
the remaining **195 holes** below 512,
and every larger unsigned number (including the x32 bit), return raw
`-ENOSYS` (-38). Some supported handlers also refuse particular arguments.
The return value, flags, and side effects matter as much as routing.

The [distribution comparisons](DISTRIBUTIONS.md) exercise selected paths
with unmodified userspace. In particular, `mkdir` and `mkdirat` on a
resolved terminal `.` or `..` now return `EEXIST`. Resolution still
checks intervening components. A final slash does not make mkdir follow
an existing symlink: a file, a dangling link and a looping link all give
`EEXIST` there. The same names as parents can give `ENOTDIR`, `ENOENT`
and `ELOOP`. Terminal-dot errors for `rename` and `unlinkat` still differ
from Linux. See the [errno and state controls](../scripts/kernel/test_mkdir_dot.py).

## Diagnosing a program

After [building the guest](RESIDENT.md#linux-applications), try
`.lake/serverless/form-kernel --trace -- /usr/bin/true` or replace
`/usr/bin/true` with the program under test. The [trap trace](../scripts/kernel/Supervisor.form)
prints the syscall number and the first three argument registers in hex.
For example, `sys 0x106` means number 262 (`newfstatat`). The value after
`=` is the supervisor decision **before** task completion, so a blocking
call can show an internal wait code. `0xffffffffffffffda` is `-ENOSYS`.
Check the number against the inventory and look for a successful fallback
before treating a refusal as a program failure. Trace output shares the
program's output stream and can expose arguments; use public inputs only.

## What applications can rely on

* **Processes and memory.** Up to 256 tasks and 256 descriptors per table,
  subject to the launch budget (64 tasks by default). Guest identity is
  1000:1000 or, with an [explicit root-image option](RESIDENT.md#boot-and-check-the-arch-bootstrap),
  0:0. Neither grants host privileges.
  The default is one vCPU. Ordinary KVM supports [1–16 vCPUs](../scripts/kernel/test_manycpu.py)
  for concurrent user work. All active peers stop before the main CPU
  services traps. `sched_getaffinity` reports the full online mask.
  `sched_setaffinity` accepts that mask, rejects an empty mask with
  `EINVAL` and a nonempty proper subset with `EOPNOTSUPP`.
  The private rseq and membarrier paths require one CPU. File and anonymous
  shared mappings use counted page aliases across fork. They are not a
  general Linux page cache. Some offsets, writable upgrades, resizes and
  mappings beyond EOF are refused. A page may not be writable and executable.
  A private anonymous `PROT_NONE` mapping can reserve up to 16 GiB of
  virtual address space. The private anonymous limit with access is
  2 GiB. Other `mmap` requests are limited to 1 GiB. The [sparse mapping
  tests](../scripts/kernel/test_large_maps.py) touch both ends, check
  collision and refusal behavior and require zeroes after reuse. They run
  in 256 MiB guests. A reservation does not raise the physical RAM limit.
  [Ordinary KVM](RESIDENT.md#job-limits-and-grants) accepts 128–49152 MiB.
  RAM above 3072 MiB backs private user pages only. TCG and paired KVM
  stay at one vCPU and 128–3072 MiB.
* **Parent death.** `prctl(PR_SET_PDEATHSIG, sig)` sets the calling task’s
  signal (1–64), or disarms it with zero. Out-of-range values give `EINVAL`
  without truncation. `PR_GET_PDEATHSIG` writes a four-byte integer. The
  setting starts clear in a new child and survives ordinary exec. When the
  creating thread exits, even if its group survives, the [signal is
  process-directed](../scripts/kernel/Delivery.form) and follows normal
  disposition and mask rules. An unrelated sibling’s exit does not trigger
  it. See the [thread and process tests](../scripts/kernel/test_pdeath.py).
* **Process creation.** In supported legacy `clone` modes, `CLONE_DETACHED`
  is ignored unless combined with `CLONE_PIDFD`, which gives `EINVAL`.
  `clone3` rejects `CLONE_DETACHED` with `EINVAL`.
  The process and vfork modes of `clone3` accept
  `CLONE_CLEAR_SIGHAND`. They clear caught actions in the child's private
  table before publishing the child, preserve ignored dispositions and the
  blocked mask, and do not change the parent's actions. Combining this flag
  with `CLONE_SIGHAND` gives `EINVAL`. See the [direct syscall and libc
  spawn test](../scripts/kernel/test_spawnattr.py). For leader creation,
  `clone` and `clone3` also accept `CLONE_PIDFD`. Only the parent receives
  the close-on-exec descriptor. The child inherits the previous descriptor
  table. The descriptor can be polled and used with `waitid(P_PIDFD)`.
  See the [raw and libc pidfd_spawn test](../scripts/kernel/test_spawnhandle.py).
  [Edge-triggered epoll](../scripts/kernel/test_pid_edge.py) tracks changes
  in the process descriptor’s readiness at exit and reap, including through
  a nested epoll set. The stored PID is a number, not a memory address.
  [PIDFD_GET_INFO](../scripts/kernel/test_pidinfo.py) reports the PID and
  credential groups (mask 3) on the supported 64–88 byte ioctl layouts,
  checking the complete output span and rejecting stale identities.
  Optional request bits are ignored. A zombie leader remains identifiable
  until reap. No core-dump data is returned.
  [Opening `/proc/self/fdinfo/N`](../scripts/kernel/test_pidfdinfo.py)
  for a process descriptor captures two lines, `Pid:` and `NSpid:`, with
  the same decimal value. A fresh open after reap reports -1 for both.
  There is no nested PID namespace. This is a read-only snapshot at open,
  not a live Linux seq_file: closing or reusing N does not retarget an
  already opened snapshot. Only canonical decimal names for current pidfds
  are recognized. Other descriptors, including pipes, have no such entry.
  On the open snapshot, `fstat` and empty-path `newfstatat` and `statx`
  report a regular file with mode 0444, one link, zero device number
  (`st_rdev`) and zero size even when a read returns data. The synthetic
  inode does not distinguish pidfds. This does not add pathname stat,
  proc mount identity or general descriptor metadata.
  Generic fields, directory enumeration of these names, O_PATH access to
  the generated files and nonzero resolution scopes are not implemented.
  In a root image, the process modes of [clone3](../scripts/kernel/test_cgclone.py)
  can place a child in an existing group with `CLONE_INTO_CGROUP`. The
  directory descriptor must still identify a registered group. These
  checks precede child publication. Thread pidfds, arbitrary flag
  combinations and a full `/proc/self/fdinfo` view are not supported.
* **Writable file growth.** [`fileLimit`](../scripts/kernel/Ramdisk.form) caps
  ordinary files at 64 MiB, or 1 GiB only with a full 8 GiB
  [scratch grant](RESIDENT.md#job-limits-and-grants). This applies to
  [resize](../scripts/kernel/Fd.form), [regular writes](../scripts/kernel/Device.form),
  [copy and extension](../scripts/kernel/Storage.form) and
  [pipe-to-file moves](../scripts/kernel/Pipe.form). An oversized ordinary
  `ftruncate` returns `EFBIG` without charging growth. A write starting below
  the ceiling can be short at the boundary. The regular `fdIO` transfer cap
  stays 64 MiB, copy and pipe moves still have a 1 MiB work bound, and
  console writes remain bounded by 16 KiB. The larger file ceiling is not
  a space reservation or an increase to mapping or snapshot limits.
* **Regular-file modification times.** Eligible writable namespace nodes
  share their timestamp record across hard links. [Create and modify events](../scripts/kernel/Notify.form)
  update mtime even without a watcher. Successful nonempty copies and
  pipe-to-file transfers also stamp the destination, as does extension
  that grows the file, not `KEEP_SIZE`. Automatic updates use wall seconds
  and ticks (ticks alone without an epoch), advancing the previous automatic
  count by one nanosecond if the clock ties or falls behind. Explicit
  `utimensat` still sets file times independently. See the [edit-order](../scripts/kernel/test_compiler_mtime.py)
  and [copy](../scripts/kernel/test_copy_mtime.py) fixtures.
* **Descriptor limits.** For `RLIMIT_NOFILE` (7), [the group leader](../scripts/kernel/FileLimitLaw.form)
  stores a validity flag and 16-bit soft and hard limits. Both default to
  256. Threads share them, fork copies them and exec preserves them.
  New descriptor numbers must be below the [soft limit](../scripts/kernel/Fd.form).
  Lowering it does not close existing descriptors.
  [Updates](../scripts/kernel/Platform.form) reject soft above hard (`EINVAL`)
  and hard above 256 (`EPERM`). Only guest UID 0 can raise the hard limit.
  Read-only [guest snapshots](../scripts/kernel/ProcSystem.form) under
  `/proc/sys/fs` report 256 for both `nr_open` and `file-max`, not the caller’s
  soft limit. `file-nr` reports allocated open-file descriptions (including
  this open), zero unused reservations and capacity 256. Shared descriptions
  count once, not once per descriptor.
* **Group membership.** The root-image cgroup tree has 128 directory
  slots including the root. The [membership probe](../scripts/kernel/test_cgprobe.py)
  exercises `cgroup.procs` moves and membership views, not resource
  enforcement. Membership belongs to the process leader. Enabling
  `pids` in subtree control exposes `pids.max` and read-only `pids.current`
  in direct children. [Accounting](../scripts/kernel/GroupTask.form) counts
  live task slots, including threads, throughout the subtree. Before reserving
  a slot, [clone](../scripts/kernel/Clone.form) checks the destination and
  its nonroot ancestors. A full applicable limit returns `EAGAIN`.
  [Lifecycle tests](../scripts/kernel/test_cglifecycle.py)
  cover inheritance, numeric PID lookup, reap and stale handles. Reads
  are snapshots, not a continuous event feed. There is no host cgroup
  access, namespace delegation or process isolation theorem.
* **Timer descriptors.** [Realtime timers](../scripts/kernel/test_clockchange.py)
  use the validated boot epoch and the same advancing tick counter as
  the wall clock. `TFD_TIMER_CANCEL_ON_SET` is accepted. The clock cannot
  be reset in this profile, so there are no discontinuous clock changes
  to cancel. Boottime follows monotonic time without suspend.
* **Filesystem.** RAM files and explicit input snapshots by default. A
  [newc root image](RESIDENT.md#boot-a-linux-userspace-image) can replace
  the individual file bindings. Its executable paths, interpreter and
  symlinks resolve in the guest, without a host lookup on a miss. A separate
  explicit volume grants a bounded `/persist` subtree, not a host mount.
  On the [designated Q35 test controller](XPS-LINUX.md#persistence-on-a-disposable-second-namespace)
  the default attachment uses a private second namespace. A single-file
  initramfs can instead select that namespace as the [writable root](XPS-LINUX.md#writable-root-on-a-disposable-namespace).
  The same Btrfs limits apply relative to `/` in this mode.
  The two-bank format holds a snapshot of up to 4 MiB. The distinct
  [Btrfs format](XPS-LINUX.md#linux-readable-btrfs-volume) supports up to
  32 regular files, directories and symbolic links in total below the root.
  A stored path can use 2,047 bytes relative to `/persist/`, including internal
  separators. Each component is still limited to 255 bytes.
  A regular file can use the full 2 MiB allocation. Files through 2,048 bytes and
  all link targets (1–2,048 bytes) are inline. Those bodies, names and
  metadata must fit in one 16 KiB filesystem leaf. Larger files occupy
  one whole, uncompressed extent each, with up to 2 MiB of sectors in
  the entire tree. There is no general block allocator. A RAM write can succeed
  even when the resulting tree cannot be committed. Successful sync requires
  the volume-specific publication and flush sequence. Only the designated
  Btrfs volume saves `user.*` attributes of named regular files and
  directories below `/persist`. Its eight slots are shared guest-wide;
  names are 6–255 bytes, values 0–4,096 bytes, and keys must not collide
  on one inode. All items still have to fit in the leaf. Do not rely on
  hard links or socket nodes surviving a reboot. Synthetic `/dev` and
  `/proc` entries are protected;
  `/dev/shm` is a guest directory. Do not assume a complete procfs, sysfs,
  terminal driver, device model or mount namespace.
* **Console.** The guest supplies `/dev/console` (character 5:1), distinct
  from `/dev/tty` (5:0). Only an unpaired `FORMABI1` job gets the
  [simple console](../scripts/kernel/ConsoleProbe.form): mode `0666`,
  guest UID 1000, snapshot stdin and stdout. Access follows the open mode.
  Paired jobs and `--initramfs` use the [restricted node](../scripts/kernel/test_console_node.py)
  (`0600`). UID 1000 can inspect it with `O_PATH` but data opens return
  `EACCES`. Guest root (`FORMABIR`, not `FORMABI2`) reads EOF and writes
  to stderr. Fixed terminal queries include an 80×24 window, not a mutable
  terminal or a host device. See [image loading](RESIDENT.md#boot-a-linux-userspace-image).
* **Virtual display and input.** The [device layer](../scripts/kernel/TtyNodes.form)
  can expose a restricted `/dev/fb0` for the admitted 32-bit framebuffer.
  The test profile admits RGB or BGR byte order, up to 4,096 pixels per
  row including padding and at most 2,160 rows (8,640 pages). The guest
  sees zero for the physical start address, not the PCI BAR or the
  supervisor mapping. Color order and byte pitch come from the checked
  handoff. Both the EFI reader and supervisor check the whole range
  against the processor’s physical address width (36 to 52 bits here)
  and the mapping window, capped at 1 TiB. A buffer starting at 512 GiB
  therefore needs at least 40 bits. This is a linear framebuffer, not a
  modesetting interface or an Intel graphics driver.
  Its `/dev/input/event0` reader polls at most 32 controller bytes per pump
  and keeps a separate cursor per open file description. The
  [paired checks](XPS-LINUX.md) observe the virtual display and a fresh key
  sequence. These are not drivers for a physical GPU or an I²C touchpad.
* **Local text terminal.** A usable virtual display also provides
  `/dev/tty0` and `/dev/tty1` (root, mode `0600`) backed by one 80×25 text
  screen and one [line buffer](../scripts/kernel/TtySettings.form). The
  keyboard reader is independent of the event-device cursors. Reads support
  partial consumption, poll and nonblocking operation. A line can hold 255
  bytes plus newline. Backspace edits it, Ctrl-U clears it and Ctrl-D
  finishes the input. Overflow drops the line until newline or Ctrl-U.
  Writes accept up to 4,096 bytes per call, with ASCII glyphs and scrolling.
  Both device names share [settings](../scripts/kernel/TtyControl.form).
  `TCGETS` (36 bytes) and `TCGETS2` (44 bytes) report the current state.
  `TCSETS`, `TCSETSW`, `TCSETSF` and their termios2 counterparts accept
  independent changes to `ICANON`, `ECHO`, `ICRNL`, `ISIG`, `OPOST` and `ONLCR`.
  With `ICRNL` off, Return supplies CR instead of NL. An LF written to the
  console starts a new line at column zero only when both `OPOST` and
  `ONLCR` are set; otherwise it preserves the column, even on scroll.
  `ISIG` does not generate signals:
  `VINTR`, `VQUIT` and `VSUSP` stay disabled. Other values must match the
  initial settings, including `VMIN=1`, `VTIME=0` and both extended speeds. A bad
  input range fails with `EFAULT` and unsupported settings with `EOPNOTSUPP`.
  Output has no drain queue. A non-flushing mode change processes prior
  keys under the old mode and can return `EBUSY` if unread input prevents
  catching up. A flushing change discards pending input. Noncanonical reads
  can complete without Return and deliver the editing keys as data. Turning
  off echo does not suppress program output.

  With canonical input and echo both off, Ctrl-A through Ctrl-Z deliver
  bytes 1–26, independent of Shift and Caps Lock. Ctrl-J remains LF even
  with CR translation off. This is how the [guest editor](XPS-LINUX.md#an-edited-file-across-a-cold-boot)
  can receive Ctrl-X. In this mode, unmodified arrows, Home, End,
  Insert, Delete, Page Up, Page Down and Escape generate single bytes or
  Linux console sequences. The buffer accepts the entire sequence or
  retries the key after draining; reads can still split a sequence.
  [Output](../scripts/kernel/TtyJob.form) keeps a bounded escape parser
  across writes. It supports CSI cursor movement (`A B C D G d H f`) and
  erase (`J K`, modes 0–2). Backspace on output moves the cursor without
  deleting a character. This is not a full terminal emulator. There is no
  VT switching, arbitrary termios or controlling terminal with job control.
* **Byte-range locks.** On regular files, [fcntl](../scripts/kernel/RecordLocks.form)
  supports `F_GETLK`, `F_SETLK`, `F_SETLKW` and their `F_OFD_*` counterparts.
  An OFD request requires `l_pid = 0`. A conflict with a description lock
  reports `l_pid = -1`, not the process that asked for the lock. Traditional
  locks are process-owned and released on close of a descriptor for that
  file. Description locks follow dup, fork and queued `SCM_RIGHTS` references
  until unlocked or the last reference goes away. Whole-file `flock` locks
  are separate. The active table holds at most 512 intervals. A replacement
  that exceeds capacity fails with `ENOLCK` without publishing the scratch
  table. Blocking conflicts use the kernel's retry path. This is not a
  deadlock detector or a fairness guarantee. See the [paired ownership
  tests](../scripts/kernel/test_ofd_locks.py).
* **Proc descriptors.** A canonical `/proc/self/fd/N` can [reopen](../scripts/kernel/test_procfdopen.py)
  a supported live linked node with an independent cursor. The original
  descriptor must still resolve and normal open checks apply. A matching
  [execution path](../scripts/kernel/test_procfdeexec.py) supports ordinary
  ELF files, not proc-fd scripts or detached executables. This is not
  general procfs magic-link traversal.
* **Scoped lookup.** With `openat2`, `RESOLVE_NO_XDEV` rejects crossing the
  [proc mount boundary](../scripts/kernel/test_pathmount.py) with `EXDEV`,
  even if a later component would cross back. This includes walking up from
  the mount root or following an absolute symlink out of that mount. Staying
  on the same mount through a directory descriptor is allowed. The guest
  namespace is resident, not a simulation of Linux cache eviction. With
  [`RESOLVE_CACHED`](../scripts/kernel/test_cachescope.py), valid creation,
  truncation and unnamed-file requests return `EAGAIN` without mutation.
  Unknown resolve bits and combining `BENEATH` with `IN_ROOT` give `EINVAL`.
* **Numeric ownership on the test Btrfs volume.** The [volume layer](../scripts/kernel/Volume.form)
  lets guest UID 0 use the chown family on named files, directories and
  symlinks below the attached `/persist` root. Each argument selects one
  32-bit field; `0xffffffff` leaves that field unchanged. The new pair is
  visible immediately and becomes durable only on a successful commit.
  The mount point, immutable disk import and older volume formats are not
  part of this operation. This does not implement general Linux access
  control, change process credentials or grant access to host files.
* **Boot-time hard links.** The [archive index](../scripts/kernel/NewcName.form)
  groups regular files with more than one link by the entire device and
  inode tuple. It accepts an empty group or one nonempty body in any
  member, not competing copies. Each group requires consistent permissions,
  the same UID and GID on every name, and exactly the declared member count
  (2–8,192). Ordinary RAM archives still require 0:0 for linked groups.
  The direct disk path preserves numeric UID and GID on imported files,
  directories and symbolic links. Each ID must be below 0xffffffff.
  The [stat family](../scripts/kernel/Stat.form) reports the pair on the
  selected inode. Ownership-change requests for an imported nonzero pair
  return `EROFS` at the ownership check. This does not change guest
  credentials or implement supplementary groups.
  The [boot namespace](../scripts/kernel/Names.form) shares the backing
  inode and count. This is distinct from the direct Btrfs importer's
  smaller, 128-name limit per regular file. On the EFI RAM-initrd path
  **without a volume attachment**, an owner-writable, non-executable
  regular file gets a private writable copy shared by the group. The
  [source and mode gate](../scripts/kernel/RamOwner.form) does not
  turn disk imports, executable files or sealed bindings into writable
  memory. These copies are not persistent.
* **Hard links.** In mutable RAM, `link` and `linkat` without
  `AT_SYMLINK_FOLLOW` can name a regular file or the
  [symlink itself](../scripts/kernel/test_symlinkalias.py), including a
  dangling symlink. Each name interprets relative target text in its own
  parent. With `AT_SYMLINK_FOLLOW`, a named source resolves to its target
  instead. `lstat`, `fstat` on a link descriptor and no-follow `statx`
  report the same inode and link count for aliases. An
  `O_PATH | O_NOFOLLOW` descriptor still identifies the link
  after the last name is removed: the count becomes zero and `readlinkat`
  with an empty path still reads its text.
  After unlinking the original, [exec through a surviving hard link](../scripts/kernel/test_exec_alias.py)
  still checks the inode’s mode and reads its bytes. `/proc/self/exe` names
  the executable alias used. For a script, the interpreter receives the
  surviving script name in its argument list and `/proc/self/exe` names the
  interpreter, not the script.
* **Rename on the attached volume.** For an otherwise eligible move
  within the writable Btrfs attachment, the [preflight](../scripts/kernel/Exchange.form)
  rejects a destination longer than 2,047 bytes relative to `/persist` with
  `ENAMETOOLONG`. This covers descendants before a directory move removes
  any old name, including an empty victim directory. An existing target
  with `RENAME_NOREPLACE` still gives `EEXIST` first. The
  [Form law](../scripts/kernel/RenameFlow.form) checks the file and scan
  decisions with stable origin queries and successful link and socket
  eligibility checks. This does not reserve space or guarantee a commit.
* **Atomic exchange.** `renameat2(RENAME_EXCHANGE)` swaps two existing
  [names](../scripts/kernel/test_exchange.py) in mutable RAM
  without following final symlinks. Other hard links and already open
  descriptors keep their inode. Equal identities are a no-op. Either name
  can be a [populated directory](../scripts/kernel/test_swapdirs.py). Working
  directories and directory descriptors follow the moved subtree. Both
  parents must allow owner write and search, and a directory changing its
  parent must be writable. Ancestor exchanges give `EINVAL`. All replacement
  paths, including the terminating NUL, must fit in 4,096 bytes. The guest
  validates both subtrees and allocates all replacement names before it
  removes either set of index entries. Sealed names are excluded.
  A live Btrfs `/persist` attachment also permits guest UID 0 to exchange
  two names on that volume, including [populated directories](../scripts/xps/test_cow_dirswap.py).
  Both names and all their descendants must be single-name volume inodes
  with supported modes and sizes. The guest checks every proposed path
  before removing any index entries. A path longer than 2,047 bytes relative
  to `/persist` gives `ENAMETOOLONG`; crossing the mount gives `EXDEV`.
  Data and ownership stay with the inodes. Exchange is serialized within the guest;
  only a successful volume commit makes the change durable. Do not combine
  with `NOREPLACE`.
* **Unnamed files.** A writable `O_TMPFILE` open in an ordinary RAM
  directory requires owner write and search permission. The new regular
  file starts with zero links, a distinct inode and the requested permission
  bits filtered by the umask. Duplicates and forked descriptors share the
  offset. A shared mapping can outlive the last descriptor. See the
  [glibc tmpfile and lifetime test](../scripts/kernel/test_unnamed.py).
  Protected directories and special mode bits are excluded.
  Without `O_EXCL`, `linkat(fd, "", dirfd, name, AT_EMPTY_PATH)` can
  [publish the file](../scripts/kernel/test_temppublish.py) through any
  duplicate. A failed attempt leaves the initial link available. Further
  links share the same inode while at least one name remains; removing the
  last link does not restore the initial permission. `O_EXCL` prevents
  publication even after `F_SETFL`. A memfd is on a different filesystem
  (`EXDEV`). Closing an unnamed file does not reclaim arena pages.
  On an active Linux-readable Btrfs `/persist` test volume, guest UID 0 can
  instead create an unnamed file in the volume root or a writable,
  searchable subdirectory. This consumes one non-reused namespace slot,
  but no name or volume record until publication. Only one primary name
  on that same attachment is supported, not extra hard links. Publication
  rechecks the current parent, stable inode, grant and volume bounds.
  A name collision leaves the grant intact. The usual commit limits still
  apply: a successful `linkat` does not promise that a later snapshot fits.
  The older two-bank volume does not support this operation.
* **Mounts and process data.** Ordinary guests have a writable RAM
  root and read-only `/proc` (legacy IDs 1 and 2; unique IDs 0x80000001 and
  0x80000002). Root images started with `--root` add fixed identities for
  `/dev`, `/dev/shm`, `/run`, `/sys`, `/sys/fs/cgroup` and `/dev/pts`.
  A [writable-root boot](XPS-LINUX.md#writable-root-on-a-disposable-namespace)
  reports Btrfs at `/` (device `0:1`, legacy ID 1) with no separate
  `/persist` mount. In the default attachment mode, an active
  [Btrfs test volume](XPS-LINUX.md#persistence-on-a-disposable-second-namespace)
  adds `/persist` as a child of the RAM root, device `0:25` (legacy ID 25,
  unique ID `0x80000019`). It is not present on ordinary boots. `statx`,
  `statmount`, `listmount`, `/proc/self/mounts` and `/proc/self/mountinfo`
  distinguish this attachment from the root. Unnamed files and open files
  that have lost their name retain the volume identity. `statfs` and
  `fstatfs` report the **snapshot limits**, not host or device capacity:
  up to 32 names and 960 sectors of 4 KiB (3.75 MiB). Only named regular
  files over 2,048 bytes charge sectors, [rounded up per file](DESKTOP-STORAGE.md#what-fits).
  Both free counts stop at zero. The separate 16 KiB metadata leaf can
  still fill first.
  [Topology](../scripts/kernel/test_apiprobe.py) and [path mutations](../scripts/kernel/test_apipaths.py)
  check `statx`, `statfs`, mount queries, `/proc/self/mountinfo`,
  cross-device refusals and mount root protection. This is not a general
  mount implementation. For a [direct raw newc boot](../scripts/kernel/Archive.form)
  only, guest UID 0 can use `mount` (165) to activate the existing virtual
  views: `proc` on `/proc`, `sysfs` on `/sys`, `tmpfs` on empty `/run`,
  `devtmpfs` on `/dev`, sticky `tmpfs` on `/dev/shm` after `/dev`, and
  `cgroup2` on `/sys/fs/cgroup` after `/sys`. The mount target can be
  a live `/proc/self/fd/N` reference to the same directory. The mounted
  `/run` has a logical quota of one fifth of guest memory pages. Truncation
  changes the charge, not physical arena reclamation. A repeated activation returns
  `EBUSY`; ordinary launcher jobs, even with `--root`, get `ENOSYS` for
  this call. No host path or block device is mounted.

  Under the same raw-boot and UID restrictions, [file binds](../scripts/kernel/ApiMount.form)
  cover an existing regular file with an eligible writable file from `/run`
  (16 slots per boot, no ID reuse). The target can be an immutable image
  file or, on an initrd boot without a volume, an unaliased RAM file
  directly under `/`. That RAM file must be owner-writable, non-executable,
  non-reserved and outside the API filesystems. No directory binds.
  Unlink, rename over and rename exchange targeting an active bind in
  the same filesystem fail with `EBUSY`.
  A read-only bind remount requires no open writer through that view and
  does not revoke writes through the source. `umount2` (166) removes only
  these binds. Open descriptions block ordinary removal with `EBUSY`.
  `MNT_DETACH` uncovers the target immediately while existing descriptions
  retain their mount identity. `UMOUNT_NOFOLLOW` disables final symlink
  following. Propagation changes are local to the single guest namespace.

  The [descriptor API](../scripts/kernel/StorageStats.form) also requires
  raw boot and guest UID 0. `fsopen` (430) accepts proc, sysfs, tmpfs and
  cgroup2 only. Before CREATE, `fsconfig` (431) accepts tmpfs mode strings
  `0755` (`/run`) or `01777` (`/dev/shm`), or the cgroup2 flags `nsdelegate` and
  `memory_recursiveprot` (recorded options, not host controller policy).
  No descriptor options or reconfiguration. After CREATE, `fsmount`
  (432) issues one detached handle. Both descriptor constructors allow
  only optional CLOEXEC. Only the low four mount attribute bits are
  accepted and tmpfs rejects read-only and noexec at attachment.
  `move_mount` (429) requires this detached handle, an empty source name,
  `MOVE_MOUNT_F_EMPTY_PATH` and an `AT_FDCWD` destination matching the API
  roots and prerequisites above. Aliases share each one-way transition.
  This cannot relocate a live mount or create a namespace.

  Each supported proc file is
  a bounded snapshot taken at open. Duplicate descriptors share a snapshot
  and position. Reopen for fresh data. The guest reports only data it can
  supply: for example, `maps` lacks Linux backing-file metadata and there
  is no `/proc/self/stat` with invented accounting counters. Numeric PID
  directories are not enumerated, so a full `ps` process listing is not
  available.
* **Terminals.** Unix98 pseudo-terminals support selected settings,
  canonical input and echo, raw input, window sizing, foreground process
  groups and terminal signals. With [`IUTF8`](../scripts/kernel/test_tty_utf8.py), canonical erase scans back
  over UTF-8 continuation bytes without crossing committed input. This is
  not Unicode validation or grapheme recognition. The line discipline has
  finite queues and does not implement arbitrary baud rates, timed input
  or all editing modes. See the [interactive Bash test](../scripts/kernel/test_shellsessionapp.py).
* **IPC and networking.** Local UNIX sockets, anonymous pipes, loopback
  TCP/UDP, selected SysV and POSIX IPC, shared memory, descriptor passing,
  polling and events are bounded. Socketpairs and named UNIX streams can
  pass regular files, guest standard I/O and anonymous pipe endpoints via
  `SCM_RIGHTS`. Each receiver can hold one pending bundle of up to 253
  descriptors. On socketpairs a busy rights slot blocks or returns
  `EAGAIN` for nonblocking sends. Transfers of [socketpair endpoints](../scripts/kernel/test_pairtransfer.py)
  include a [bounded two-level relay](../scripts/kernel/test_pairrelay.py).
  This is not arbitrary descriptor graph collection: cycles, ambiguous
  relay ownership and deeper loans are refused. External TCP requires an explicit
  destination grant. On ordinary KVM, `--input-bytes N` instead permits
  one read-only connection to `127.0.0.2:1` backed by the launcher’s pipe.
  This [bounded input](../scripts/kernel/test_input_channel.py) is separate
  from guest stdin and excludes both `--stdin` and `--allow-tcp`.
  No general network namespace, external UDP or host
  sockets are exposed. Read-only interface ioctls and selected NETLINK_ROUTE
  dumps describe guest loopback (`lo`, index 1, 127.0.0.1/8), not the host
  interfaces. The 16 netlink slots are shared with guest-only
  `NETLINK_KOBJECT_UEVENT` listeners. Guest root can subscribe to group 1.
  On writable raw-boot sysfs, writing `change` to the virtual null device's
  `uevent` file publishes a kernel message to listeners with an empty slot.
  There is no physical hotplug feed or userspace multicast injection.
* **Named UNIX message vectors.** A large receive buffer is capacity, not
  the size of the next message. The kernel snapshots at most 1,024 vectors,
  checks writable spans up to a shared 64 KiB limit per call and copies only
  the [transferred prefix](../scripts/kernel/test_stream_prefix.py). The
  remaining stream data can be read later. This does not raise the send or
  packet limits. Excess vector counts and lengths with the sign bit set
  still fail with `EMSGSIZE`.
* **Event loops.** An epoll descriptor can watch another epoll for
  readability. The parent checks whether the child could deliver an event;
  it does not consume the child's events, rearm one-shots or advance edge
  counters. This is [one hop](../scripts/kernel/test_epoll_tree.py), not
  arbitrary nesting. An alias of the same epoll is rejected (`EINVAL`),
  a cycle or second hop fails with `ELOOP`, and the parent cannot request
  `EPOLLET` on its child. Disabled one-shot registrations still count
  toward the limit until removed. Each epoll holds at most 256 watches.
* **File I/O.** In addition to native AIO, programs can submit a bounded
  set of operations through io_uring. There are 16 ring slots, up to 64 SQ
  entries each, one combined queue mapping and a separate SQE page. Setup
  requires zero flags. Operations complete during the enter call; this is
  not an asynchronous worker pool. Unsupported operations fail, rather
  than appearing in the probe. Only the guest filesystem is accessible.
* **Not implemented in full.** This includes namespaces, Linux security
  policy APIs, tracing, kernel modules, raw devices and general io_uring
  facilities such as registered buffers, SQ polling and linked requests.
  Programs that require these facilities still need additional work.

## Per-thread syscall filters

The supervisor [checks the caller's policy](../scripts/kernel/Guard.form)
before dispatching a new syscall, including unknown numbers. In a quiet,
single-CPU boot the short path is available only until the first filter
is installed. The supervisor sets a sticky bit **before** publishing the
chain. All subsequent entries, including deferred peer entries, take the
policy path, even after the installing task exits. All active peers
have already joined before any filter lookup or change. A blocked call
retries its already admitted supervisor frame, not a fresh set of user
arguments. Filters are inherited at clone and fork and preserved at exec.
There is no thread synchronization request.

* Set `PR_SET_NO_NEW_PRIVS` before installing a filter. Use `seccomp` with
  `SET_MODE_FILTER` and zero flags or `PR_SET_SECCOMP` in filter mode.
  `PR_GET_SECCOMP` and `GET_ACTION_AVAIL` support checking capability.
* The [validator](../scripts/kernel/GuardVerify.form) accepts 1–4,096
  classic BPF instructions over the 64-byte x86-64 syscall record. It
  supports aligned word loads, immediate and length loads, AND/OR/XOR with
  a constant, in-range forward jumps, unsigned constant comparisons and
  bit tests, and constant returns. Other programs are refused. Attachment
  validates a private copy before publishing it. There is a charged path
  limit of 32,768 instructions and a monotonic 1 MiB pool per boot.
* Supported actions are `KILL_PROCESS`, `KILL_THREAD`, `ERRNO` and `ALLOW`,
  in descending precedence. The newest equal-priority decision wins. An
  errno decision does **not** run the syscall, even for a zero payload.
  Strict mode, tracing, user notification and logging are not implemented.

See the [native and VM comparisons](../scripts/kernel/test_guard.py) and
[libseccomp workload](../scripts/kernel/test_libfilter.py). The local
proofs assume serialized execution, valid private filter chains, and the
stated helper and instruction semantics. They do not establish a secure
sandbox or equivalence to every Linux filtering program.

## Exact route inventory

Each number and name below is checked against a named entry in the
[Form policy](../scripts/kernel/SyscallPolicy.form). The group links
point to the first implementation reached from the classifier. Numbers
use the x86-64 table, not the generic Linux or i386 ABIs. The [native
check](../scripts/kernel/test_abipolicy.py) also compares route names and
numbers against the installed x86-64 Linux headers, which may predate
some entries. These holes include unassigned numbers, not just missing
syscalls. Limits are examples, not an exhaustive description of every
subcommand.

| Gate group | Core | Compatibility only | Scope and examples of limits |
| --- | --- | --- | --- |
| [fdCall](../scripts/kernel/Fd.form) | `0 read`, `1 write`, `3 close`, `8 lseek`, `16 ioctl`, `17 pread64`, `18 pwrite64`, `19 readv`, `20 writev`, `32 dup`, `72 fcntl`, `74 fsync`, `75 fdatasync`, `76 truncate`, `77 ftruncate`, `91 fchmod`, `257 openat`, `268 fchmodat`, `292 dup3`, `319 memfd_create`, `436 close_range`, `437 openat2`, `452 fchmodat2` | `2 open`, `33 dup2`, `85 creat`, `90 chmod` | Guest descriptors, memfd seals, O_TMPFILE, O_PATH and selected terminal and device ioctls. openat2 handles BENEATH or IN_ROOT, link restrictions, NO_XDEV and resident CACHED lookups. |
| [pipeCall](../scripts/kernel/Pipe.form) | `40 sendfile`, `275 splice`, `276 tee`, `278 vmsplice`, `293 pipe2` | `22 pipe` | Bounded pipes and named FIFO rings. Copied vectors, short transfers and same-ring exclusion; no page gifting or general socket splice. |
| [flockCall](../scripts/kernel/Locks.form) | `73 flock` | — | Locks follow the open description. |
| [statCall](../scripts/kernel/Stat.form) | `5 fstat`, `78 getdents`, `92 chown`, `93 fchown`, `94 lchown`, `132 utime`, `217 getdents64`, `235 utimes`, `260 fchownat`, `261 futimesat`, `262 newfstatat`, `267 readlinkat`, `280 utimensat`, `332 statx`, `439 faccessat2` | `4 stat`, `6 lstat`, `21 access`, `89 readlink`, `269 faccessat` | Includes time updates, link counts for regular files and symlinks, device identities and live regular-file /proc/self/fd targets. Ownership changes are restricted. |
| [fsMeta](../scripts/kernel/Names.form) | `79 getcwd`, `80 chdir`, `81 fchdir`, `95 umask`, `133 mknod`, `258 mkdirat`, `259 mknodat`, `263 unlinkat`, `316 renameat2` | `82 rename`, `83 mkdir`, `84 rmdir`, `87 unlink`, `264 renameat` | Guest paths only. Rename flags zero, NOREPLACE or EXCHANGE (mutable RAM or two eligible names on one attached Btrfs volume). mknod can create a regular file or FIFO, not a device. |
| [links](../scripts/kernel/Links.form) | `86 link`, `188 setxattr`, `189 lsetxattr`, `190 fsetxattr`, `191 getxattr`, `192 lgetxattr`, `193 fgetxattr`, `194 listxattr`, `195 llistxattr`, `196 flistxattr`, `197 removexattr`, `198 lremovexattr`, `199 fremovexattr`, `265 linkat`, `266 symlinkat`, `463 setxattrat`, `464 getxattrat`, `465 listxattrat`, `466 removexattrat` | `88 symlink` | Hard links to mutable RAM files and symlinks; eight user attributes across the guest, values up to 4096 bytes. Volatile except for eligible [Btrfs children](XPS-LINUX.md#linux-readable-btrfs-volume). |
| [storageCall](../scripts/kernel/Storage.form) | `137 statfs`, `138 fstatfs`, `162 sync`, `165 mount`, `166 umount2`, `187 readahead`, `221 fadvise64`, `277 sync_file_range`, `285 fallocate`, `295 preadv`, `296 pwritev`, `306 syncfs`, `310 process_vm_readv`, `311 process_vm_writev`, `326 copy_file_range`, `327 preadv2`, `328 pwritev2`, `429 move_mount`, `430 fsopen`, `431 fsconfig`, `432 fsmount`, `451 cachestat` | — | Resident file operations and advice. Raw boot only for API activation and bounded file binds. process_vm vectors are self-only, with up to 256 entries per vector list and an 8 KiB transfer budget. |
| [memCall](../scripts/kernel/Memory.form) | `9 mmap`, `10 mprotect`, `11 munmap`, `25 mremap`, `26 msync`, `27 mincore`, `28 madvise`, `329 pkey_mprotect`, `462 mseal` | `12 brk` | Guest page tables and shared aliases. No writable executable mapping. pkey_mprotect supports only keys -1 and 0. Up to 32 protected intervals per mseal ledger. |
| [pid](../scripts/kernel/Linux.form) | `39 getpid` | — | Guest process ID. |
| [tid](../scripts/kernel/Linux.form) | `186 gettid` | — | Guest thread ID. |
| [parent](../scripts/kernel/Linux.form) | `110 getppid` | — | Guest parent, not the host launcher. |
| [cloneCall](../scripts/kernel/Clone.form) | `56 clone`, `272 unshare`, `435 clone3` | `57 fork`, `58 vfork` | Checked process, vfork and thread sharing modes. Restrictions on cloning and unsharing a live thread group; no new namespaces. Unsupported clone3 combinations can return ENOSYS for libc fallback. |
| [replaceCall](../scripts/kernel/Replace.form) | `59 execve`, `322 execveat` | — | Execute guest images only. Descriptor and relative exec have restrictions on detached files and interpreter scripts. |
| [waitCall](../scripts/kernel/Wait.form) | `247 waitid` | `61 wait4` | Guest children, including a live guest PID descriptor in waitid. |
| [exit](../scripts/kernel/Linux.form) | `60 exit`, `231 exit_group` | — | Task or group exit. |
| [yield](../scripts/kernel/Linux.form) | `24 sched_yield` | — | Reschedule inside the guest. |
| [arch](../scripts/kernel/Linux.form) | `158 arch_prctl` | — | Checked FS/GS base operations, not general CPU control. |
| [tidAddress](../scripts/kernel/Linux.form) | `218 set_tid_address` | — | Per-thread clear-on-exit address. |
| [robustList](../scripts/kernel/Linux.form) | `273 set_robust_list` | — | 24-byte robust-list header. |
| [robustGet](../scripts/kernel/Robust.form) | `274 get_robust_list` | — | Guest robust-list lookup. |
| [futexCall](../scripts/kernel/Futex.form) | `202 futex`, `230 clock_nanosleep` | `35 nanosleep` | Wait, wake, bitset and requeue operations; no priority-inheritance contract. |
| [signalCall](../scripts/kernel/Signals.form) | `13 rt_sigaction`, `14 rt_sigprocmask`, `127 rt_sigpending`, `131 sigaltstack` | — | 64 signals; 8-byte kernel sets for mask operations. |
| [signalRequest](../scripts/kernel/Pending.form) | `15 rt_sigreturn`, `62 kill`, `128 rt_sigtimedwait`, `129 rt_sigqueueinfo`, `130 rt_sigsuspend`, `234 tgkill`, `297 rt_tgsigqueueinfo` | `200 tkill` | Bounded per-task pending slots. Queued metadata is restricted to the supported sender and SI_QUEUE representation. |
| [pause](../scripts/kernel/Linux.form) | — | `34 pause` | Legacy interruptible wait. |
| [alarmCall](../scripts/kernel/Alarm.form) | — | `36 getitimer`, `37 alarm`, `38 setitimer` | Group timers. Virtual and profiling timers count the same user samples. |
| [timerCall](../scripts/kernel/Timer.form) | `283 timerfd_create`, `286 timerfd_settime`, `287 timerfd_gettime` | — | Monotonic timer descriptors; observed on the guest tick. |
| [pollCall](../scripts/kernel/Poll.form) | `271 ppoll` | `7 poll`, `23 select`, `270 pselect6` | Up to 256 descriptors. select and pselect6 read the fourth argument from R10. Temporary nonempty masks are restricted. |
| [eventCall](../scripts/kernel/Event.form) | `233 epoll_ctl`, `281 epoll_pwait`, `290 eventfd2`, `291 epoll_create1`, `441 epoll_pwait2` | `213 epoll_create`, `232 epoll_wait`, `284 eventfd` | Guest readiness, one level of epoll nesting, counters and temporary epoll wait masks. Timeouts use guest ticks. |
| [localCall](../scripts/kernel/Local.form) | `44 sendto`, `45 recvfrom`, `46 sendmsg`, `47 recvmsg`, `48 shutdown`, `53 socketpair` | — | UNIX stream, datagram and sequenced-packet socketpairs; bounded message vectors. Bounded SCM_RIGHTS on pairs and named streams. Datagram and sequenced-packet pairs can receive sender credentials. Named datagrams support credentials but not rights. |
| [loopCall](../scripts/kernel/Loop.form) | `41 socket`, `42 connect`, `49 bind`, `50 listen`, `51 getsockname`, `52 getpeername`, `288 accept4` | `43 accept` | Abstract and pathname UNIX streams and datagrams, IPv4 TCP, guest-only loopback UDP and limited route and kobject netlink. UDP queues hold four datagrams of up to 4080 bytes per socket. |
| [services](../scripts/kernel/Linux.form) | `29 shmget`, `30 shmat`, `31 shmctl`, `54 setsockopt`, `55 getsockopt`, `64 semget`, `65 semop`, `66 semctl`, `67 shmdt`, `68 msgget`, `69 msgsnd`, `70 msgrcv`, `71 msgctl`, `149 mlock`, `150 munlock`, `151 mlockall`, `152 munlockall`, `206 io_setup`, `207 io_destroy`, `208 io_getevents`, `209 io_submit`, `210 io_cancel`, `220 semtimedop`, `222 timer_create`, `223 timer_settime`, `224 timer_gettime`, `225 timer_getoverrun`, `226 timer_delete`, `237 mbind`, `238 set_mempolicy`, `239 get_mempolicy`, `240 mq_open`, `241 mq_unlink`, `242 mq_timedsend`, `243 mq_timedreceive`, `244 mq_notify`, `245 mq_getsetattr`, `253 inotify_init`, `254 inotify_add_watch`, `255 inotify_rm_watch`, `256 migrate_pages`, `279 move_pages`, `282 signalfd`, `289 signalfd4`, `294 inotify_init1`, `299 recvmmsg`, `303 name_to_handle_at`, `304 open_by_handle_at`, `307 sendmmsg`, `312 kcmp`, `317 seccomp`, `325 mlock2`, `333 io_pgetevents`, `334 rseq`, `424 pidfd_send_signal`, `425 io_uring_setup`, `426 io_uring_enter`, `427 io_uring_register`, `428 open_tree`, `434 pidfd_open`, `438 pidfd_getfd`, `440 process_madvise`, `449 futex_waitv`, `450 set_mempolicy_home_node`, `454 futex_wake`, `455 futex_wait`, `456 futex_requeue`, `457 statmount`, `458 listmount`, `467 open_tree_attr`, `468 file_getattr`, `469 file_setattr` | — | Second checked selection by the full syscall number. See the service table below. |
| [platformCall](../scripts/kernel/Platform.form) | `63 uname`, `98 getrusage`, `99 sysinfo`, `141 setpriority`, `142 sched_setparam`, `144 sched_setscheduler`, `159 adjtimex`, `160 setrlimit`, `164 settimeofday`, `203 sched_setaffinity`, `204 sched_getaffinity`, `227 clock_settime`, `228 clock_gettime`, `229 clock_getres`, `302 prlimit64`, `305 clock_adjtime`, `309 getcpu`, `314 sched_setattr`, `315 sched_getattr`, `318 getrandom`, `324 membarrier` | `96 gettimeofday`, `97 getrlimit`, `100 times`, `201 time` | 100 Hz sampled time, checked affinity, bounded scheduling policy and single-CPU private barriers. Limited timex queries, no privileged clock changes. |
| [caller](../scripts/kernel/Linux.form) | `102 getuid`, `104 getgid`, `107 geteuid`, `108 getegid` | — | Fixed guest identity (1000, or 0 for an explicit root image). |
| [identityCall](../scripts/kernel/Identity.form) | `105 setuid`, `106 setgid`, `109 setpgid`, `112 setsid`, `113 setreuid`, `114 setregid`, `115 getgroups`, `116 setgroups`, `117 setresuid`, `118 getresuid`, `119 setresgid`, `120 getresgid`, `121 getpgid`, `122 setfsuid`, `123 setfsgid`, `124 getsid`, `125 capget`, `126 capset`, `135 personality`, `140 getpriority`, `143 sched_getparam`, `145 sched_getscheduler`, `146 sched_get_priority_max`, `147 sched_get_priority_min`, `148 sched_rr_get_interval`, `157 prctl`, `251 ioprio_set`, `252 ioprio_get` | `111 getpgrp` | Guest groups, sessions, capability queries, task names, parent-death signals, irreversible no-new-privs and limited seccomp control. I/O priority is metadata, not a disk scheduler. |

### Secondary service table

The `services` tag does not grant access to an arbitrary function. Its
[second selection](../scripts/kernel/Services.form) reads the preserved number and forwards the same frame.
These entries are already counted in the inventory above.

| Service | Numbers | Source | Scope |
| --- | --- | --- | --- |
| `segmentCall` | 29, 30, 31, 67 | [Shm](../scripts/kernel/Shm.form) | 32 segments up to 64 KiB each. Exact detach, optional read-only attachment, IPC_RMID. |
| `optionCall` | 54, 55 | [SockOpts](../scripts/kernel/SockOpts.form) | Socket family, type, peer credentials and selected options. Not a full TCP tuning interface. |
| `semCall` | 64, 65, 66, 220 | [Semaphore](../scripts/kernel/Semaphore.form) | 32 sets of up to 32 semaphores; up to 500 operations. No SEM_UNDO. |
| `sysMessage` | 68, 69, 70, 71 | [SysMessage](../scripts/kernel/SysMessage.form) | 16 queues of up to 16 messages; 8192 bytes per message, 16384 bytes per queue. |
| `rangeHintsCall` | 149, 150, 151, 152, 325, 440 | [Locks](../scripts/kernel/Locks.form) | Dispatches to rangeMemCall. Locking is bounded by the soft limit and guest lock table. No future-lock guarantee. Self-only process_madvise with bounded vectors and advice 0 to 4. |
| `aioCall` | 206, 207, 208, 209, 210, 333 | [Aio](../scripts/kernel/Aio.form) | 24 contexts, 16 completions each. Serialized submissions, no user-mapped completion ring. |
| `clockEvent` | 222, 223, 224, 225, 226 | [ClockEvent](../scripts/kernel/ClockEvent.form) | Realtime and monotonic SIGEV_NONE timers; no signal notification queue. |
| `numaCall` | 237, 238, 239, 256, 279, 450 | [Numa](../scripts/kernel/Numa.form) | Single-node placement and location queries; no page migration or nondefault VMA binding. |
| `mqCall` | 240, 241, 242, 243, 244, 245 | [PosixQueue](../scripts/kernel/PosixQueue.form) | Named queues, polling and exclusive SIGEV_NONE registration. Notification signals and threads are not supported. |
| `watchCall` | 253, 254, 255, 294 | [Notify](../scripts/kernel/Notify.form) | Six instances with eight watches each. Selected access, modify, attribute, create and delete events; no rename cookies. |
| `sdCall` | 282, 289 | [SignalFD](../scripts/kernel/SignalFD.form) | Guest signal mask, pending slots and descriptor readiness. |
| `multiCall` | 299, 307 | [MultiMsg](../scripts/kernel/MultiMsg.form) | Bounded batches. Non-null receive timeout not supported. |
| `fileHandleCall` | 303, 304 | [FileHandle](../scripts/kernel/FileHandle.form) | Guest RAM handles only; procfs cannot export a handle. No authority to open by handle. |
| `compareCall` | 312 | [Comparison](../scripts/kernel/Comparison.form) | Current TID only, files and selected shared resources. No epoll target comparison. |
| `guardCall` | 317 | [GuardAttach](../scripts/kernel/GuardAttach.form) | Install a checked seccomp filter with no_new_privs and zero flags, or query actions. No strict mode, TSYNC, tracing or listeners. |
| `rseqCall` | 334 | [Robust](../scripts/kernel/Robust.form) | Legacy single-CPU registration and checked interruption; not an SMP rseq implementation. |
| `pdCall` | 424, 434, 438 | [ProcessFD](../scripts/kernel/ProcessFD.form) | Lifetime tracked by guest PID. getfd is self-only; custom siginfo is unsupported. |
| `ringCall` | 425, 426, 427 | [Ring](../scripts/kernel/Ring.form) | Synchronous NOP, regular-file reads, writes, fsync and a limited probe. No linked, registered or privileged operations. |
| `treeCall` | 428, 467 | [TreeOpen](../scripts/kernel/TreeOpen.form) | Unprivileged path handles only. No cloning, attribute changes or namespace creation. |
| `futexVCall` | 449, 454, 455, 456 | [Futex](../scripts/kernel/Futex.form) | Private 32-bit group keys only. At most 32 distinct initial addresses per wait vector. |
| `mountCall` | 457, 458 | [Mount](../scripts/kernel/Mount.form) | Read-only listmount and statmount queries in the guest mount tree and for eligible O_PATH handles. No namespace changes or ID maps. |
| `attrCall` | 468, 469 | [FileFlags](../scripts/kernel/FileFlags.form) | Volatile NODUMP on eligible RAM files or directories, including aliases. No persistent policy or statx projection. |

## What the build enforces

[Routes.form](../scripts/kernel/Routes.form) defines the primary classifier. [Architecture.form](../scripts/kernel/Architecture.form) pins
the Linux source closure and requires all of these native Form checks:

1. [DispatchLaw](../scripts/kernel/DispatchLaw.form) equates the generated
   classifier with the reviewed decision tree for every key. A second
   interpretation of that same tree visits both branches and expands the
   low bits of compressed leaves. [`syscallExact`](../scripts/kernel/SyscallPolicy.form)
   proves that its ordered (key, tag) sequence is exactly the named catalog.
   `syscallCompat` proves that projecting just the exceptions gives the
   independently frozen keys. Counts alone cannot detect swaps.
2. [`syscallRange` and `syscallTable`](../scripts/kernel/SyscallRefusal.form)
   cover the [actual lookup plan](../scripts/kernel/LinuxFlow.form). The
   outside branch returns zero without reading memory. Inside the table,
   the byte at base plus key determines the tag after subtracting the
   `0x30` bias. A hole contains `0x30`. `syscallRefusal` transports a zero
   result through the actual caller plan: read the number at frame offset
   `0x70`, look up that full word, and return `0 -% 38` without a handler
   or store. These statements assume the specified comparison, saved slot,
   pure lookup, byte read and word arithmetic, not correctness of a handler.
3. Flow obligations match the plans to [Linux.form](../scripts/kernel/Linux.form).
   The linked-image checks also cover the emitted table bytes. Tests check
   names and documentation, mutate re-pinned inputs, and run
   [RouteProbe](../scripts/kernel/RouteProbe.form) against the classifier
   and real guest syscall entry. Tests are not general semantic proofs.

4. [ServiceLaw](../scripts/kernel/ServiceLaw.form) checks the actual
   [secondary plan](../scripts/kernel/Services.form). `serviceCases` fixes
   the guarded choices for the named keys. `serviceGuarded` transfers the
   selection to the handler on the same frame. The `serviceRoute` proof
   checks the caller's tag and original register. The catalog tests check
   service numbers, actual target calls and source links; coordinated code
   and plan mutations must still be rejected.

## Changing the boundary

1. Capture the actual Linux request and expected result, including flags,
   error paths and observable effects. Check the fallback behavior of
   existing callers before changing an ENOSYS result.
2. Specify the supported subset, caller permissions, memory and resource
   bounds, effects and failure paths. Add handler evidence and positive and
   negative guest tests. Keep unsupported numbers on the miss path.
3. Review the exact change to the declaration, decision tree, policy,
   frozen probe and this inventory. A compatibility change requires a
   separate justification naming affected binaries and a migration path.
   Preserve independent evidence; never refresh pins from an unchecked image.

To retire an exception, migrate known callers first. Run the supported
workloads with the route removed, check the intended fallback, and add a
guest refusal test for the retired number. Absence from one trace is not
sufficient evidence for removal.

From the full checkout, run the focused checks and the normal build:

```sh
./form --check scripts/kernel/Linux.form
bash scripts/kernel/build.sh form-kernel
cd scripts/kernel
python3 -B -Werror -m unittest -v test_servicekeys test_machine.FormArchitecture.test_syscall_catalog \
  test_machine.FormArchitecture.test_syscall_boundary test_machine.FormArchitecture.test_syscall_requires_flow \
  test_machine.FormArchitecture.test_host_builder_requires_architecture test_machine.FormKernel.test_static
# Also run test_machine.FormDirect.test_static on a KVM workstation.
```
