"""Trusted Linux x86-64 adapter embedded in form-os, not a network service.

The parent authenticates the account, selects a private stable volume and
provides dedicated pipes. No request is decoded or executed on the host.
"""

import ctypes as c
import fcntl
import hashlib
import os
from pathlib import Path
import signal
import stat
import struct
import sys


# The reviewed portable Linux exec-worker from the paired acceptance suite.
CLI = 'c0aa9524978bc40c74b01b3899c710aa960719ded759ec938040cbad24b059d3'
CLI_SIZE = 225176240
TOOLS = ('/bin/bash', '/bin/sh', '/usr/bin/bash', '/usr/bin/cat', '/usr/bin/id',
         '/usr/bin/mkdir', '/usr/bin/printf', '/usr/bin/sleep', '/usr/bin/sync',
         '/usr/bin/ls', '/usr/bin/cp', '/usr/bin/mv', '/usr/bin/rm', '/usr/bin/grep',
         '/usr/bin/head', '/usr/bin/tail', '/usr/bin/sed', '/usr/bin/sort',
         '/usr/bin/touch', '/usr/bin/base64', '/usr/bin/chmod',
         '/usr/bin/sha256sum', '/usr/bin/wc', '/usr/bin/uname')
GUEST = ('HOME=/persist/project', 'USER=jcode', 'LOGNAME=jcode', 'SHELL=/bin/sh',
         'LANG=C.UTF-8', 'PATH=/usr/local/bin:/usr/bin:/bin', 'TMPDIR=/tmp',
         'XDG_RUNTIME_DIR=/run/jcode/runtime', 'JCODE_HOME=/run/jcode/runtime/state',
         'JCODE_NO_TELEMETRY=1', 'JCODE_NO_UPDATE=1')
# This guest address selects the single read-only pipe. It is not a host socket.
START = ('umask 077; mkdir -p "$HOME" "$XDG_RUNTIME_DIR"; '
         'test ! -L "$HOME"; cd -P "$HOME"; test "$PWD" = "$HOME"; '
         'exec /usr/local/bin/jcode --no-update server exec-worker </dev/tcp/127.0.0.2/1')


def require(condition):
    if not condition:
        raise ValueError('worker precondition')


def streams():
    ends = [os.fstat(fd) for fd in (0, 1, 2)]
    require(len({(end.st_dev, end.st_ino) for end in ends}) == 3)
    for fd, access in enumerate((os.O_RDONLY, os.O_WRONLY)):
        require(stat.S_ISFIFO(ends[fd].st_mode) and os.readlink(f'/proc/self/fd/{fd}').startswith('pipe:['))
        flags = fcntl.fcntl(fd, fcntl.F_GETFL)
        require(flags & (os.O_ACCMODE | os.O_DIRECT) == access)
    # Only these exclusive ends change. The opposite ends are independent.
    os.set_blocking(0, False)
    os.set_blocking(1, True)


def snapshot(source, target):
    # Read at most the approved length plus one, then only use our private copy.
    fd = os.open(source, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as src, target.open('xb') as dst:
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and info.st_size == CLI_SIZE)
        left = CLI_SIZE
        while left:
            chunk = src.read(min(left, 1 << 20))
            require(chunk)
            dst.write(chunk)
            left -= len(chunk)
        require(not src.read(1))
    with target.open('rb') as image:
        require(hashlib.file_digest(image, 'sha256').hexdigest() == CLI)


def landlock(libc, kernel, guest, cli, volume):
    # Linux uapi/linux/landlock.h, ABI >= 6. No TCP rules, no access to any
    # other account, no rights to execute the guest or the CLI on the host.
    create, add, restrict = 444, 445, 446
    execute, write, read, listdir = 1, 2, 4, 8
    remove, create_file, device = 1 << 5, 1 << 8, 1 << 15
    require(libc.syscall(create, 0, 0, 1) >= 6)
    # Handle all 16 ABI-6 filesystem rights, TCP bind/connect, and scope
    # abstract UNIX sockets and signals to this domain and its descendants.
    attr = struct.pack('<QQQ', 0xffff, 3, 3)
    rules = libc.syscall(create, attr, len(attr), 0)
    require(rules >= 0)

    def allow(path, rights):
        fd = os.open(path, os.O_PATH | os.O_CLOEXEC)
        try:
            rule = struct.pack('<Qi', rights, fd)
            require(libc.syscall(add, rules, 1, rule, 0) == 0)
        finally:
            os.close(fd)

    try:
        allow(kernel, execute | read)
        allow(guest, read)
        allow(cli, read)
        allow('/dev/kvm', read | write | device)
        allow(volume, listdir | read | write | remove | create_file)
        for path in TOOLS:
            allow(path, read)
        # Only the trusted system library trees are searched by the ELF binder.
        for path in ('/lib', '/lib64', '/usr/lib', '/usr/lib64'):
            if os.path.isdir(path):
                allow(path, read)
        require(libc.syscall(restrict, rules, 0) == 0)
    finally:
        os.close(rules)


def syscall_filter(sec):
    # The direct launch and its watchdog inherit the same allowlist, also
    # during setup. No socket, connect, ptrace, clone, or process_vm calls.
    # Landlock limits files and execve. The kernel still validates KVM ioctls.
    allow = b'''read write open close stat fstat poll mmap munmap rt_sigaction rt_sigprocmask
               rt_sigreturn ioctl pread64 pwrite64 getpid fork execve exit wait4 kill fcntl
               flock fsync readlink fchmod geteuid getppid prctl restart_syscall clock_gettime
               exit_group openat newfstatat unlinkat renameat pidfd_open close_range openat2'''
    sec.seccomp_init.restype = c.c_void_p
    ctx = c.c_void_p(sec.seccomp_init(c.c_uint(0x80000000)))  # SCMP_ACT_KILL_PROCESS
    require(ctx.value)
    for name in allow.split():
        nr = sec.seccomp_syscall_resolve_name(name)
        require(nr >= 0 and sec.seccomp_rule_add_exact(ctx, 0x7fff0000, nr, 0) == 0)
    require(sec.seccomp_load(ctx) == 0)


def main(parent, boot, cli, volume):
    require(os.uname().machine == 'x86_64' and os.geteuid() != 0)
    libc = c.CDLL(None)
    # Arm before checking the parent, covering loss during activation. The
    # Form watchdog repeats the protocol for its own child in runGuard.
    require(libc.prctl(1, signal.SIGKILL, 0, 0, 0) == 0 and os.getppid() == parent)
    os.closerange(3, 1 + max(map(int, os.listdir('/proc/self/fd'))))
    streams()
    require(volume.is_absolute() and volume.resolve(strict=True) == volume)
    info = volume.stat()
    require(info.st_uid == os.geteuid() and info.st_mode == (stat.S_IFDIR | 0o700))
    # Never grant a general-purpose directory, even if its mode happens to fit.
    with os.scandir(volume) as entries:
        require(all(e.name in ('form.volume', 'form.pending') and e.is_file(follow_symlinks=False)
                    for e in entries))
    require(cli.is_absolute())
    os.umask(0o077)
    os.chdir(boot)
    kernel, guest, copy = boot / 'form-kernel', boot / 'form-kernel.elf', boot / 'jcode'
    snapshot(cli, copy)
    args = [str(kernel), '--kvm', '--cpus', '1', '--tasks', '64', '--memory', '1280',
            '--ticks', '360000', '--wall-ms', '3600000', '--input-bytes', '67108864',
            '--output-bytes', '67108864', '--volume', str(volume),
            '--elf', '/usr/local/bin/jcode', str(copy)]
    for tool in TOOLS:
        args.extend(('--elf', tool, tool))
    for binding in GUEST:
        args.extend(('--env', binding))
    args.extend(('--', '/bin/bash', '-euc', START))
    sec = c.CDLL('libseccomp.so.2')
    require(libc.prctl(38, 1, 0, 0, 0) == 0)  # PR_SET_NO_NEW_PRIVS
    landlock(libc, kernel, guest, copy, volume)
    syscall_filter(sec)
    os.execve(str(kernel), args, {})


if __name__ == '__main__':
    try:
        main(int(sys.argv[1]), *(Path(arg) for arg in sys.argv[2:]))
    except Exception:
        os.write(2, b'form-os: worker admission failed\n')
        os._exit(126)
