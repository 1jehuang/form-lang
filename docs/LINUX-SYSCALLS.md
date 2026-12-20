# Linux syscalls in Form Kernel

The [Linux application guest](RESIDENT.md#linux-applications) has a small,
explicit x86-64 ABI. The goal is to run selected programs, **not** to fill
in the Linux syscall table. This is not the fixed serial service, the host
compiler's ABI, or a claim of Linux equivalence.

* **Core (113):** the interfaces selected for new guest code, loaders and
  runtimes, subject to the restrictions below.
* **Compatibility only (38):** a frozen exception list for existing binaries.
  Keep working callers running. Do not add older spellings or design new
  software around these entries. This is a Form design choice, not a list
  of syscalls deprecated by Linux.
* **Everything else:** return raw `-ENOSYS` (`-38`). The entire saved RAX
  matters. There is no truncation, forwarding to the host, x32 translation
  or alternate legacy dispatch. The 361 holes below 512 and all higher
  unsigned numbers are misses. This excludes old calls such as `getdents`
  (78) and `ustat` (136), but also `clone3` (435) and `openat2` (437).

These tiers guide what we maintain. They are not separate runtime modes:
both sets are available to the same guests. Freezing a route is not a
commitment to implement every historical flag or to keep it forever.

## Choosing an interface

Prefer one extensible operation per job. For example:

* Use `openat` with explicit flags, `newfstatat` or `statx`, `faccessat2`,
  the directory-relative mutation calls and `getdents64` for paths and directories.
* Use `pipe2`, `dup3`, `accept4`, `eventfd2` and `epoll_create1` for explicit
  descriptor flags. Prefer `ppoll` or `epoll_pwait` for readiness.
* Prefer private `mmap`, the supported `clone` modes, `waitid`, `tgkill`,
  `getpgid` and `prlimit64` for memory, processes and resource queries.
* Use the clock interfaces for time and sleep, `getrusage` for accounting,
  and timer descriptors for event loops. A descriptor is not a drop-in
  replacement for signal delivery. Check argument and error semantics
  before porting any caller.

Existing users matter. The [guest builder](../scripts/kernel/Build.form)
uses `fork` and `wait4`. A KVM trace of `sh -c 'printf abc | /usr/bin/cat'`
used `dup2` as well as `pipe2`. The pipeline completed after `splice` (275)
returned `-ENOSYS`. A trace includes the loader and children; observing a
call is not proof that we need it. In particular, do not implement a call
merely to silence a successful fallback.

**Readiness:** use `ppoll`, not `select` or `pselect6`. With a zero
timeout, no signal mask and writable fd 1, `ppoll` reported `POLLOUT` on
both Linux and the guest. Both select variants returned `1` on Linux but
`-EFAULT` in the guest. All three calls returned `0` with no descriptors.
The two select variants share [an fd-set loop](../scripts/kernel/Poll.form)
that reads consecutive slots at 80, 88 and 96. The [saved frame](../scripts/kernel/Frame.form)
has the fourth syscall argument in R10 at 40, not RCX at 96. These are
existing routes, not support for general descriptor-set readiness.

## Exact route inventory

Each entry gives the **decimal number and name**, using the
[Linux v6.12 x86-64 table](https://github.com/torvalds/linux/blob/v6.12/arch/x86/entry/syscalls/syscall_64.tbl)
as a naming reference, not a conformance target. The group links point to
the guest implementation. A route means the number reaches a particular
dispatch group. It does **not** promise every flag, error, timeout or
side effect. Even a routed operation can reject a subcommand. The guest
has 64 task slots, 256 descriptors per table, RAM files, and no host disk
or external network access.

| Gate group | Core | Compatibility only | Scope and examples of limits |
| --- | --- | --- | --- |
| [fdCall](../scripts/kernel/Fd.form) | `0 read`, `1 write`, `3 close`, `8 lseek`, `16 ioctl`, `17 pread64`, `18 pwrite64`, `19 readv`, `20 writev`, `32 dup`, `72 fcntl`, `74 fsync`, `75 fdatasync`, `77 ftruncate`, `91 fchmod`, `257 openat`, `268 fchmodat`, `292 dup3`, `436 close_range` | `2 open`, `33 dup2`, `85 creat`, `90 chmod` | Guest descriptors only. `ioctl` covers queued bytes, nonblocking and close-on-exec controls. Sync does not confer host durability. |
| [pipeCall](../scripts/kernel/Pipe.form) | `293 pipe2` | `22 pipe` | Bounded in-memory pipes. |
| [flockCall](../scripts/kernel/Locks.form) | `73 flock` | — | Locks follow the open description. |
| [statCall](../scripts/kernel/Stat.form) | `5 fstat`, `217 getdents64`, `262 newfstatat`, `267 readlinkat`, `332 statx`, `439 faccessat2` | `4 stat`, `6 lstat`, `21 access`, `89 readlink`, `269 faccessat` | Guest namespace; synthetic device and timestamps, checked flag subsets. |
| [fsMeta](../scripts/kernel/Names.form) | `79 getcwd`, `80 chdir`, `81 fchdir`, `95 umask`, `258 mkdirat`, `263 unlinkat`, `316 renameat2` | `82 rename`, `83 mkdir`, `84 rmdir`, `87 unlink`, `264 renameat` | Guest paths only; rename flags are zero or no-replace. |
| [links](../scripts/kernel/Links.form) | `266 symlinkat` | `88 symlink` | Symlinks inside the guest namespace. |
| [storageCall](../scripts/kernel/Storage.form) | `137 statfs`, `138 fstatfs`, `326 copy_file_range` | — | Scratch volume, no host filesystem. Copy flags must be zero. |
| [memCall](../scripts/kernel/Memory.form) | `9 mmap`, `10 mprotect`, `11 munmap`, `25 mremap`, `28 madvise` | `12 brk` | Private, bounded mappings. No simultaneous write and execute. |
| [pid](../scripts/kernel/Linux.form) | `39 getpid` | — | Guest process ID. |
| [tid](../scripts/kernel/Linux.form) | `186 gettid` | — | Guest thread ID. |
| [parent](../scripts/kernel/Linux.form) | `110 getppid` | — | Guest parent, not the host launcher. |
| [cloneCall](../scripts/kernel/Clone.form) | `56 clone` | `57 fork`, `58 vfork` | Only the explicitly supported process, vfork and thread sharing modes. |
| [replaceCall](../scripts/kernel/Replace.form) | `59 execve` | — | Replace the current guest image, not a host process. |
| [waitCall](../scripts/kernel/Wait.form) | `247 waitid` | `61 wait4` | Guest children; no pidfd selector. |
| [exit](../scripts/kernel/Linux.form) | `60 exit`, `231 exit_group` | — | Task or group exit. |
| [yield](../scripts/kernel/Linux.form) | `24 sched_yield` | — | Reschedule inside the guest. |
| [arch](../scripts/kernel/Linux.form) | `158 arch_prctl` | — | Checked FS/GS base operations, not general CPU control. |
| [tidAddress](../scripts/kernel/Linux.form) | `218 set_tid_address` | — | Per-thread clear-on-exit address. |
| [robustList](../scripts/kernel/Linux.form) | `273 set_robust_list` | — | 24-byte robust-list header. |
| [robustGet](../scripts/kernel/Robust.form) | `274 get_robust_list` | — | Guest robust-list lookup. |
| [futexCall](../scripts/kernel/Futex.form) | `202 futex`, `230 clock_nanosleep` | `35 nanosleep` | Wait, wake, bitset and requeue operations; no priority-inheritance contract. |
| [signalCall](../scripts/kernel/Signals.form) | `13 rt_sigaction`, `14 rt_sigprocmask`, `127 rt_sigpending`, `131 sigaltstack` | — | 64 signals; 8-byte kernel sets for mask operations. |
| [signalRequest](../scripts/kernel/Pending.form) | `15 rt_sigreturn`, `62 kill`, `234 tgkill` | `200 tkill` | Guest targets and bounded pending queues. |
| [pause](../scripts/kernel/Linux.form) | — | `34 pause` | Legacy interruptible wait. |
| [alarmCall](../scripts/kernel/Alarm.form) | — | `36 getitimer`, `37 alarm`, `38 setitimer` | Group timers. Virtual and profiling timers count the same user samples. |
| [timerCall](../scripts/kernel/Timer.form) | `283 timerfd_create`, `286 timerfd_settime`, `287 timerfd_gettime` | — | Monotonic timer descriptors; observed on the guest tick. |
| [pollCall](../scripts/kernel/Poll.form) | `271 ppoll` | `7 poll`, `23 select`, `270 pselect6` | At most 256 descriptors; no temporary nonempty signal mask. See the select limitation above. |
| [eventCall](../scripts/kernel/Event.form) | `233 epoll_ctl`, `281 epoll_pwait`, `290 eventfd2`, `291 epoll_create1` | `213 epoll_create`, `232 epoll_wait`, `284 eventfd` | Guest readiness and counters. `epoll_pwait` needs a null mask. |
| [localCall](../scripts/kernel/Local.form) | `44 sendto`, `45 recvfrom`, `48 shutdown`, `53 socketpair` | — | Local pairs and supported connected I/O. No general datagram network. |
| [loopCall](../scripts/kernel/Loop.form) | `41 socket`, `42 connect`, `49 bind`, `50 listen`, `51 getsockname`, `52 getpeername`, `288 accept4` | `43 accept` | IPv4 stream loopback, not external networking. |
| [optionCall](../scripts/kernel/SockOpts.form) | `54 setsockopt`, `55 getsockopt` | — | Selected options only. Recorded TCP preferences do not enable real TCP tuning. |
| [platformCall](../scripts/kernel/Platform.form) | `63 uname`, `98 getrusage`, `99 sysinfo`, `204 sched_getaffinity`, `228 clock_gettime`, `229 clock_getres`, `302 prlimit64`, `309 getcpu`, `318 getrandom` | `96 gettimeofday`, `97 getrlimit`, `100 times`, `201 time` | One CPU, 100 Hz sampling; fixed stack and descriptor limits, no edits. |
| [caller](../scripts/kernel/Linux.form) | `102 getuid`, `104 getgid`, `107 geteuid`, `108 getegid` | — | Fixed guest identity 1000. |
| [identityCall](../scripts/kernel/Identity.form) | `109 setpgid`, `112 setsid`, `115 getgroups`, `118 getresuid`, `120 getresgid`, `121 getpgid`, `124 getsid`, `140 getpriority`, `143 sched_getparam`, `145 sched_getscheduler`, `146 sched_get_priority_max`, `147 sched_get_priority_min`, `148 sched_rr_get_interval`, `157 prctl` | `111 getpgrp` | Guest process groups and sessions, fixed scheduling policy. `prctl` handles task names. |

## What the build enforces

[Routes.form](../scripts/kernel/Routes.form) is the only executable routing
declaration. [Architecture.form](../scripts/kernel/Architecture.form) pins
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

## Changing the boundary

1. Show a supported workload that cannot use an existing operation or a
   userspace fallback. Capture the failing request, including flags and
   expected errors. Prefer one modern interface, not a family of aliases.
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
python3 -B -Werror -m unittest -v test_machine.FormApplications.test_syscall_catalog \
  test_machine.FormApplications.test_syscall_boundary test_machine.FormApplications.test_syscall_requires_flow \
  test_machine.FormApplications.test_host_builder_requires_architecture test_machine.FormKernel.test_static
# Also run test_machine.FormDirect.test_static on a KVM workstation.
```
