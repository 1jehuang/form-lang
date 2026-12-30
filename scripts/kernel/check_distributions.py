"""Compare five pinned userspaces in disposable Linux and Form x86-64 VMs.

All inputs are supplied locally. Run from a trusted checkout with a checked
form-kernel build. See docs/DISTRIBUTIONS.md for the exact rootfs list.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.kernel import arch_root, dpkg_transaction, rootfs
from scripts.xps import linux_control


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'


@dataclass(frozen=True)
class Release:
    archive: str
    sha256: str
    size: int
    entries: int
    image: str
    packages: str


RELEASES = {
    'alpine': Release(
        'alpine-minirootfs-3.22.8-x86_64.tar.gz',
        '2d7f46af9b7e86ad64ebeba3fe9b75b62dd5b259e708afb2ab21268f627696e5', 3647469, 517,
        '47fa74a35ec2c3e390026be1b80adfba4f430d28af278250c05d7d40b2fa57bf',
        'os=alpine:3.22.8 pid=1\nbusybox-1.37.0-r20\napk-tools-2.14.13-r0\nalpine-release-3.22.8-r0\n'),
    'debian': Release(
        'debian-trixie.tar.gz',
        'b0a8c25fcc4a1bd6fb20746ceefa341604da76e8a8044eb166aa1ed4933a72c4', 49503992, 5448,
        '33ca951d65019f6546b3276459580c4194e2ea95e835d1b9cd73e40b228ffe3b',
        'os=debian:13 pid=1\ndash:0.5.12-12:amd64\ndpkg:1.22.22:amd64\nlibc6:2.41-12+deb13u6:amd64\n'),
    'ubuntu': Release(
        'ubuntu-base-24.04.5-base-amd64.tar.gz',
        'e77b6f10c2590cef872b33ee9f635a0e3fd1f57fb074c0e52b5c7f56147a0c86', 30028293, 3414,
        'f018099e4e747abfbdc69d1309e0ab61b884f516e1b7e015a2209acbc84aaa8d',
        'os=ubuntu:24.04 pid=1\ndash:0.5.12-6ubuntu5:amd64\ndpkg:1.22.6ubuntu6.6:amd64\n'
        'libc6:2.39-0ubuntu8.8:amd64\n'),
    'opensuse': Release(
        'opensuse-leap-image.x86_64-1.0.0-networkd-Build18.134.tar.xz',
        '205c182d96cd2a267d25884337ba9cb8f787716ee4557be58ca844c9c7849e15', 34740332, 7193,
        'f411d19992bde18333e52fdd40dff5aec71f4848ca5094a8e26aaca6991dd06c',
        'os=opensuse-leap:16.0 pid=1\nrpm-4.20.1-160000.5.1.x86_64\n'
        'glibc-2.40-160000.7.1.x86_64\nbash-5.2.37-160000.2.2.x86_64\n'),
    'arch': Release(
        'archlinux-bootstrap-x86_64.tar.zst', arch_root.SHA256, arch_root.SIZE, 33413,
        arch_root.IMAGE_SHA256, 'os=arch:rolling pid=1\npacman 7.1.0.r9.g54d9411-4\n'
        'glibc 2.44+r78+gfcfb867c58ab-1\nbash 5.3.20-1\n'),
}

# Executed by the distribution's /bin/sh, never by a host shell.
WORKLOAD = r'''set -eu
export LC_ALL=C PATH=/usr/sbin:/usr/bin:/sbin:/bin HOME=/tmp TMPDIR=/tmp TZ=UTC0
[ "$$" -eq 1 ]
. /etc/os-release
printf 'os=%s:%s pid=%s\n' "$ID" "${VERSION_ID-rolling}" "$$"
cd /tmp
mkdir form-work
cd form-work
case "$ID" in
    alpine) pkg() { /sbin/apk --no-cache --no-network --repositories-file /dev/null -v info --installed "$@"; }
        pkg busybox apk-tools alpine-release ;;
    debian|ubuntu) pkg() { dpkg-query -W -f='${Package}:${Version}:${Architecture}\n' "$@"; }
        pkg dpkg libc6 dash ;;
    opensuse-leap) pkg() { rpm -q "$@"; }
        pkg rpm glibc bash ;;
    arch) printf '[options]\nDBPath = /var/lib/pacman\n' >pacman.conf
        pkg() { pacman --config /tmp/form-work/pacman.conf -Q "$@"; }
        # Use a regular file on both kernels to suppress terminal cursor control.
        pkg pacman glibc bash >versions 2>&1
        cat versions ;;
    *) exit 60 ;;
esac
rc=0
pkg form-not-a-real-package >/dev/null 2>&1 || rc=$?
[ "$rc" -eq 1 ]
printf 'absent=%s\n' "$rc"
mkdir -p a/b
ln -s a/b current
[ "$(readlink current)" = a/b ]
mkdir -p . ./.. current/.. current/./
[ -d a/b ]
printf 'input:%s\n' "$1" >current/input
printf 'second\n' | env -i LC_ALL=C PATH=/usr/bin:/bin /bin/sh -ec 'cat - a/b/input' |
    tr a-z A-Z | sort >sorted
printf 'binary\000%s\377\n' "$1" >blob
tar -czf bundle.tgz ./sorted ./blob
mkdir unpack
cd unpack
tar -xzf ../bundle.tgz
mv sorted output
[ ! -e sorted ]
cat output
sha256sum blob output
printf 'FORM CONTROL DONE\n'
'''


# Service state provisioning in guest RAM, not a systemd manager boot.
PROVISION = r'''set -eu
export LC_ALL=C PATH=/usr/sbin:/usr/bin:/sbin:/bin HOME=/tmp TMPDIR=/tmp TZ=UTC0
[ "$$" -eq 1 ]
. /etc/os-release
case "$ID" in opensuse-leap|arch) ;; *) exit 60 ;; esac
printf 'os=%s:%s pid=%s\n' "$ID" "${VERSION_ID-rolling}" "$$"
cd /tmp
mkdir form-provision
cd form-provision
# Linux initramfs needs a proc mount. Form already has its synthetic proc.
if [ ! -r /proc/self/status ]; then
    mkdir -p /proc
    mount -t proc proc /proc
fi
root=$PWD/root
'''

TMPFILES = PROVISION + r'''mkdir -p "$root/etc" "$root/usr/lib/tmpfiles.d"
rules=$root/usr/lib/tmpfiles.d/form.conf
printf 'd /var/lib/formtest 0750 - - -\n' >"$rules"
printf 'f /var/lib/formtest/value 0640 - - - %s\n' "$1" >>"$rules"
printf 'L /var/lib/formtest/current - - - - value\n' >>"$rules"
dir=$root/var/lib/formtest
for n in 1 2; do
    systemd-tmpfiles --root="$root" --create
    stat -c %a "$dir" "$dir/value"
    [ "$(readlink "$dir/current")" = value ]
    printf 'round=%s value=%s\n' "$n" "$(cat "$dir/current")"
    if [ "$n" = 1 ]; then printf 'edited:%s' "$1" >"$dir/value"; fi
done
printf 'R /var/lib/formtest - - - - -\n' >"$rules"
systemd-tmpfiles --root="$root" --remove
[ ! -e "$dir" ] && [ ! -L "$dir" ] || exit 63
printf 'removed\nFORM CONTROL DONE\n'
'''


SYSUSERS = PROVISION + r'''mkdir -p "$root/etc" "$root/usr/lib/sysusers.d"
rules=$root/usr/lib/sysusers.d/form.conf
printf 'g formtest 278 -\nu formtest 278:278 "Form %s" /var/lib/formtest /bin/false\n' "$1" >"$rules"
for n in 1 2; do
    systemd-sysusers --root="$root" --no-pager >sysusers.log 2>&1 || { cat sysusers.log; exit 61; }
    printf 'round=%s\n' "$n"
    cat "$root/etc/passwd" "$root/etc/group"
    stat -c %a "$root/etc/passwd" "$root/etc/group"
done
printf 'FORM CONTROL DONE\n'
'''


def sysusers_expected(name, token):
    banner = RELEASES[name].packages.splitlines()[0]
    record = (f'formtest:x:278:278:Form {token}:/var/lib/formtest:/bin/false\n'
              'formtest:x:278:\n644\n644\n')
    return (f'{banner}\nround=1\n{record}round=2\n{record}FORM CONTROL DONE\n').encode('ascii')


def tmpfiles_expected(name, token):
    distro = {'opensuse': 'opensuse-leap:16.0', 'arch': 'arch:rolling'}[name]
    return (f'os={distro} pid=1\n750\n640\nround=1 value={token}\n'
            f'750\n640\nround=2 value=edited:{token}\nremoved\nFORM CONTROL DONE\n').encode('ascii')


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def checked_inputs():
    # Only a trusted checkout with a normal publication. A portable adapter
    # can check its own image but cannot vouch for the current source tree.
    result = subprocess.run([KERNEL.with_name('form-os'), 'check'], check=True,
                            stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
    if result.stderr or not result.stdout.endswith(b' (checkout matched)\n'):
        raise ValueError('expected a checked Form OS publication for this checkout')
    return (result.stdout, digest(KERNEL), digest(KERNEL.with_suffix('.elf')),
            digest(linux_control._KERNEL))


def prepare(release, directory, image):
    source = directory / release.archive
    if release == RELEASES['arch']:
        count, size = arch_root.convert(source, image)
    else:
        count, size = rootfs.convert(source, image, release.sha256, size=release.size)
    if count != release.entries or digest(image) != release.image:
        raise ValueError('different rootfs contents or newc encoding')
    return size


def expected(release, token):
    value = token.encode('ascii')
    blob = b'binary\x00' + value + b'\xff\n'
    output = b'INPUT:' + value.upper() + b'\nSECOND\n'
    checks = ''.join(f'{hashlib.sha256(data).hexdigest()}  {name}\n'
                     for data, name in ((blob, 'blob'), (output, 'output')))
    return (release.packages.encode() + b'absent=1\n' + output + checks.encode()
            + b'FORM CONTROL DONE\n')


def linux_payload(data):
    before, marker, after = data.partition(b'Run /init as init process\r\n')
    version = b'Linux version ' + os.uname().release.encode() + b' '
    if (not marker or before.count(version) != 1 or b'FORM CONTROL DONE' in before
            or b'Run /init as init process' in after or b'kernel panic' in data.lower()):
        raise ValueError('missing or ambiguous Linux kernel or init evidence')
    payload = after.replace(b'\r\n', b'\n')
    if payload.replace(b'\n', b'\r\n') != after:
        raise ValueError('unexpected Linux serial line endings')
    return payload


def linux(image, work, script, token):
    # A small first newc member supplies /init and the kernel console. The
    # second is exactly the checked archive used by both Form launchers.
    # No EFI boot media or block devices. Stop Linux at the terminal row.
    if not re.fullmatch('[0-9a-f]{32}', token):
        raise ValueError('invalid test token')
    init = f'#!/bin/sh\nset -- {token}\n{script}\nexec /bin/sleep 5\n'
    return linux_vm(image, work, init.encode('ascii'))


def linux_vm(image, work, init):
    extra = linux_control.newc({'/init': init})
    with (work / 'initrd').open('xb') as out, image.open('rb') as src:
        out.write(extra)
        shutil.copyfileobj(src, out)
    command = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults',
               '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max',
               '-m', '2048', '-smp', '1', '-nic', 'none', '-display', 'none',
               '-monitor', 'none', '-serial', 'stdio', '-no-reboot', '-kernel',
               linux_control._KERNEL, '-initrd', 'initrd', '-append', 'console=ttyS0 loglevel=7']
    with subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          cwd=work, env={'LC_ALL': 'C', 'TMPDIR': work}) as vm:
        try:
            data = linux_control._serial(vm.stdout, timeout=150)
        finally:
            vm.terminate()
            try:
                vm.wait(timeout=5)
            except subprocess.TimeoutExpired:
                vm.kill()
    return linux_payload(data)


def form_payload(result):
    start = b'Form Kernel: x86_64\n'
    stop = b'\nForm Kernel: exit 0x0 \n'
    if (result.returncode or result.stderr or not result.stdout.startswith(start)
            or not result.stdout.endswith(stop)):
        raise RuntimeError(f'Form job failed: {result.returncode}, '
                           f'{result.stdout[-768:]!r}, {result.stderr[-512:]!r}')
    return result.stdout[len(start):-len(stop)]


def launch(image, work, backend, entry):
    if backend not in ('kvm', 'tcg'):
        raise ValueError('invalid Form backend')
    command = [KERNEL, '--' + backend, '--report', '--root', '--memory', '2048',
               '--wall-ms', '150000', '--initramfs', image, '--', *entry]
    return subprocess.run(command, env={'PATH': '/usr/bin', 'LC_ALL': 'C', 'TMPDIR': work},
                          cwd=work, input=b'', capture_output=True, timeout=180)


def guest(image, work, backend, script, token):
    entry = ['/bin/sh', '-c', script, 'distribution', token]
    return form_payload(launch(image, work, backend, entry))


def compare(release, image, work, script, token, want, label):
    # Pin every observation independently. Equality between two broken guests
    # or a body printed just before a failure is not a successful comparison.
    work.mkdir()
    for backend in ('linux', 'kvm', 'tcg'):
        observed = (linux(image, work, script, token) if backend == 'linux' else
                    guest(image, work, backend, script, token))
        if observed != want or digest(image) != release.image:
            raise RuntimeError(f'{label} {backend}: different image or output: {observed[-768:]!r}')
        print(f'{label}: {backend} matched {len(want)} bytes', flush=True)


# Only Linux needs an outer /init. A PID-namespace leader can exit normally
# and the parent can observe the actual status, not just a console message.
# Compiled on the host, executed only in the diskless reference VM.
UNIT_INIT = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <sched.h>
#include <stdio.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static void fail(const char *what) {
    perror(what);
    _exit(89);
}

static void fs(const char *type, const char *path, const char *opts) {
    if (mkdir(path, 0755) < 0 && errno != EEXIST) fail(path);
    if (mount(type, path, type, 0, opts) < 0) fail(path);
}

int main(void) {
    if (getpid() != 1 || getuid() != 0) return 90;
    setbuf(stdout, NULL);
    pid_t child = -1;
    int status;
    if (unshare(CLONE_NEWPID | CLONE_NEWNS) < 0) perror("unshare");
    else child = fork();
    if (child == 0) {
        if (getpid() != 1) _exit(88);
        fs("proc", "/proc", NULL);
        fs("sysfs", "/sys", NULL);
        fs("devtmpfs", "/dev", NULL);
        fs("devpts", "/dev/pts", "mode=620,ptmxmode=666");
        fs("tmpfs", "/dev/shm", "mode=1777");
        fs("tmpfs", "/run", "mode=755");
        fs("tmpfs", "/tmp", "mode=1777");
        fs("cgroup2", "/sys/fs/cgroup", NULL);
        char *args[] = {UNIT_ARGV, NULL};
        char *env[] = {"PATH=/usr/bin", "LC_ALL=C", "HOME=/", NULL};
        execve(args[0], args, env);
        fail("execve");
    }
    if (child > 0 && waitpid(child, &status, 0) == child && WIFEXITED(status))
        printf("Linux: manager exited %d\n", WEXITSTATUS(status));
    else puts("Linux: no normal manager exit");
    puts("FORM CONTROL DONE");
    for (;;) pause();
}
'''


def linux_units(image, work, entry):
    # Only the fixed, trusted test_system_units entry, never archive data.
    argv = ', '.join(json.dumps(arg) for arg in entry)
    source = UNIT_INIT.replace('UNIT_ARGV', argv).encode('ascii')
    subprocess.run(['/usr/bin/cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', 'init'],
                   cwd=work, input=source, env={'PATH': '/usr/bin', 'LC_ALL': 'C', 'TMPDIR': work},
                   check=True, timeout=60)
    return linux_vm(image, work, (work / 'init').read_bytes())


def check_unit_status(payload, units):
    lines = payload.splitlines()
    evidence = [line for line in lines if line.startswith((b'FORM:', b'Linux:', b'FORM CONTROL'))]
    end = [f'Linux: manager exited {units.STATUS}'.encode(), b'FORM CONTROL DONE']
    if (evidence != [units.WRITE.encode(), units.READ.encode(), *end] or lines[-2:] != end
            or not payload.endswith(b'FORM CONTROL DONE\n')):
        raise RuntimeError(f'Linux unit activation failed: {payload[-1024:]!r}')


def compare_units(release, image, work, units):
    entry = units.entry()
    for backend in ('linux', 'kvm', 'tcg'):
        if backend == 'linux':
            check_unit_status(linux_units(image, work, entry), units)
        else:
            units.check(launch(image, work, backend, entry))
        if digest(image) != release.image:
            raise RuntimeError(f'{backend}: service image changed')
        print(f'{backend}: ordered services and manager exit {units.STATUS}', flush=True)


def check(directory, name, units=None):
    release = RELEASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        image = work / 'root.cpio'
        size = prepare(release, directory, image)
        print(f'{name}: {release.entries} entries, {size} bytes', flush=True)
        if units is not None:
            return compare_units(release, image, work, units)
        token = secrets.token_hex(16)
        compare(release, image, work / 'shell', WORKLOAD, token, expected(release, token), name)
        if name in ('debian', 'ubuntu'):
            token = secrets.token_hex(16)
            compare(release, image, work / 'dpkg', dpkg_transaction.WORKLOAD, token,
                    dpkg_transaction.expected(name, token), name + ' dpkg')
        elif name in ('opensuse', 'arch'):
            token = secrets.token_hex(16)
            compare(release, image, work / 'tmpfiles', TMPFILES, token,
                    tmpfiles_expected(name, token), name + ' tmpfiles')
            token = secrets.token_hex(16)
            compare(release, image, work / 'sysusers', SYSUSERS, token,
                    sysusers_expected(name, token), name + ' sysusers')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='local verified release archives')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--only', choices=RELEASES)
    mode.add_argument('--units', choices=('opensuse', 'arch'),
                      help='compare only the two-service systemd activation and manager exit')
    args = parser.parse_args()
    inputs = checked_inputs()
    units = None
    if args.units:
        # The existing standalone test imports its siblings by filename.
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        try:
            import test_system_units as units
        finally:
            sys.path.pop(0)
    selected = args.only or args.units
    for name in [selected] if selected else RELEASES:
        check(args.directory, name, units)
        if checked_inputs() != inputs:
            raise RuntimeError(f'{name}: kernel or publication changed during comparison')


if __name__ == '__main__':
    main()
