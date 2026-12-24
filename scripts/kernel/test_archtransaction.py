"""Offline local transactions: {native,kvm,tcg} --initramfs ARCH.cpio."""
import argparse
import base64
import gzip
import hashlib
import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

from arch_root import IMAGE_SHA256
from test_distro_boot import BANNER, ENV, KERNEL

VERSION = '7.1.0.r9.g54d9411-4'
SCRIPT = r'''
set -eu -o pipefail
export PATH=/usr/bin LC_ALL=C HOME=/tmp TMPDIR=/tmp TZ=UTC0
[ "$UID:$EUID" = 0:0 ]
cd /tmp
mkdir root db cache keys hooks
printf '%s\n' '[options]' 'RootDir = /tmp/root' 'DBPath = /tmp/db' \
    'CacheDir = /tmp/cache' 'LogFile = /tmp/log' 'GPGDir = /tmp/keys' \
    'HookDir = /tmp/hooks' 'SigLevel = Required' 'LocalFileSigLevel = Optional' >offline.conf
pm() { /usr/bin/pacman --config /tmp/offline.conf --noconfirm "$@"; }
stock() {
    result=$(pm --dbpath /var/lib/pacman -Q pacman)
    [ "$result" = 'pacman @VERSION@' ] || exit 10
    printf 'stock %s\n' "$result"
}
check() {
    result=$(pm -Q "$1")
    [ "$result" = "$1 $2-1" ] || exit 11
    data=$(base64 <"root/$1")
    [ "$data" = "$(printf '%s:%s\n' "$1" "$2" | base64)" ] || exit 12
    printf 'checked %s\n' "$result"
}
stock
@PACKAGES@
pm -U /tmp/form-lib-1.pkg.tar.gz /tmp/form-app-1.pkg.tar.gz >progress
check form-lib 1
check form-app 1
if pm -R form-lib >progress 2>err; then exit 13; else [ "$?" = 1 ]; fi
[[ $(cat progress err) == *'removing form-lib breaks dependency '*form-lib*' required by form-app'* ]] || { cat progress err; exit 14; }
printf 'protected\n'
check form-lib 1
pm -U /tmp/form-lib-2.pkg.tar.gz >progress
check form-lib 2
check form-app 1
pm -R form-app form-lib >progress
for name in form-lib form-app; do
    [ ! -e "root/$name" ] && [ ! -L "root/$name" ] || exit 15
    if pm -Q "$name" >out 2>err; then exit 16; else [ "$?" = 1 ]; fi
    [ ! -s out ] && [ "$(cat err)" = "error: package '$name' was not found" ] || exit 17
done
printf 'removed\n'
stock
'''
STOCK = f'stock pacman {VERSION}\n'.encode()
PREFIX = STOCK + b'checked form-lib 1-1\nchecked form-app 1-1\nprotected\nchecked form-lib 1-1\n'
EXPECTED = PREFIX + b'checked form-lib 2-1\nchecked form-app 1-1\nremoved\n' + STOCK


def entry(corrupt=False):
    commands = []
    for name, version in [('form-lib', 1), ('form-app', 1), ('form-lib', 2)]:
        value = 1 if corrupt and version == 2 else version
        payload = f'{name}:{value}\n'
        meta = f'pkgname = {name}\npkgver = {version}-1\narch = any\nsize = {len(payload)}\n'
        if name == 'form-app':
            meta += 'depend = form-lib>=1-1\n'
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode='w', format=tarfile.USTAR_FORMAT) as pkg:
            for path, content in [('.PKGINFO', meta), (name, payload)]:
                info = tarfile.TarInfo(path)
                info.size = len(content)
                pkg.addfile(info, io.BytesIO(content.encode()))
        blob = base64.b64encode(gzip.compress(buf.getvalue(), mtime=0)).decode()
        commands.append(f"printf %s '{blob}' | base64 -d >{name}-{version}.pkg.tar.gz")
    script = SCRIPT.replace('@VERSION@', VERSION).replace('@PACKAGES@', '\n'.join(commands))
    return ['/usr/bin/bash', '--noprofile', '--norc', '-c', script]


def check(cmd, code, output, timeout):
    result = subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=timeout)
    if result.returncode != code or result.stderr or result.stdout != output:
        raise AssertionError((result.returncode, result.stdout, result.stderr))


def native(image):
    if 0 in (os.getuid(), os.geteuid()):
        raise RuntimeError('run unprivileged')
    with tempfile.TemporaryDirectory() as tmp:
        # Only the stock query's metadata, never image binaries or host databases.
        local = 'var/lib/pacman/local'
        with image.open('rb') as stream:
            subprocess.run(['cpio', '-id', '--quiet', '--no-preserve-owner',
                            f'{local}/ALPM_DB_VERSION', f'{local}/pacman-{VERSION}/desc',
                            f'{local}/pacman-{VERSION}/files'], stdin=stream, cwd=tmp,
                           env=ENV, check=True, timeout=30)
        cmd = ['/usr/bin/bwrap', '--unshare-all', '--uid', '0', '--gid', '0',
               '--die-with-parent', '--new-session', '--ro-bind', '/usr/bin', '/usr/bin',
               '--ro-bind', '/usr/lib', '/usr/lib', '--symlink', 'usr/lib', '/lib64',
               '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/bin', '/bin',
               '--ro-bind', Path(tmp) / 'var/lib/pacman', '/var/lib/pacman',
               '--tmpfs', '/tmp', '--chdir', '/']
        check(cmd + entry(), 0, EXPECTED, 30)
        check(cmd + entry(True), 12, PREFIX, 30)


def guest(image, backend):
    cmd = [KERNEL, '--' + backend, '--root', '--report', '--memory', '2048',
           '--wall-ms', '120000', '--initramfs', image, '--', *entry()]
    check(cmd, 0, BANNER + EXPECTED + b'\nForm Kernel: exit 0x0 \n', 150)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['native', 'kvm', 'tcg'])
    parser.add_argument('--initramfs', type=Path, required=True)
    args = parser.parse_args()
    with args.initramfs.open('rb') as stream:
        if hashlib.file_digest(stream, 'sha256').hexdigest() != IMAGE_SHA256:
            parser.error('wrong Arch newc SHA256')
    if args.mode == 'native':
        native(args.initramfs)
    else:
        guest(args.initramfs, args.mode)
