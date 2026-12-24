"""Offline pacman lifecycle: native, image PATH, kvm [PATH] or tcg [PATH]."""
import argparse
import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, base_tree

CONFIG = '''[options]
RootDir = /tmp/root
DBPath = /tmp/db
CacheDir = /tmp/cache
LogFile = /tmp/log
GPGDir = /tmp/keys
HookDir = /tmp/hooks
SigLevel = Never
LocalFileSigLevel = Never
'''
SCRIPT = r'''
set -eu
export PATH=/usr/bin LC_ALL=C HOME=/tmp TMPDIR=/tmp TZ=UTC0
[ "$UID:$EUID" = 0:0 ]
cd /tmp
mkdir root db cache keys hooks
pm() { /usr/bin/pacman --config /offline.conf --noconfirm "$@"; }
for v in 1 2; do
    pm -U /form-probe-$v-1-any.pkg.tar >progress || { cat progress; exit 10; }
    result=$(pm -Q form-probe)
    [ "$result" = "form-probe $v-1" ] || exit 11
    printf '%s' "$v-1" >expected
    cmp expected root/item || exit 12
    printf 'checked %s\n' "$result"
done
pm -R form-probe >progress || { cat progress; exit 13; }
[ ! -e root/item ] && [ ! -L root/item ] || exit 14
if pm -Q form-probe >out 2>err; then exit 15; else [ "$?" = 1 ]; fi
[ ! -s out ] && [ "$(cat err)" = "error: package 'form-probe' was not found" ] || exit 16
printf 'removed form-probe\n'
'''
EXPECTED = b'checked form-probe 1-1\nchecked form-probe 2-1\nremoved form-probe\n'
ENTRY = ['/usr/bin/bash', '--noprofile', '--norc', '/transaction']


def stage(root, corrupt=False):
    base_tree(root, ('bash', 'pacman', 'mkdir', 'cat', 'cmp'))
    (root / 'offline.conf').write_text(CONFIG)
    (root / 'transaction').write_text(SCRIPT)
    for version in ('1-1', '2-1'):
        meta = f'pkgname = form-probe\npkgver = {version}\narch = any\nsize = 3\n'
        data = '1-1' if corrupt else version
        path = root / f'form-probe-{version}-any.pkg.tar'
        with tarfile.open(path, 'w', format=tarfile.USTAR_FORMAT) as pkg:
            for name, content in [('.PKGINFO', meta), ('item', data)]:
                info = tarfile.TarInfo(name)
                info.size = len(content)
                pkg.addfile(info, io.BytesIO(content.encode()))


def archive(root, image):
    names = []
    for path in sorted(root.rglob('*')):
        if path.is_dir():
            path.chmod(0o755)
        elif path.parent == root and path.is_file():
            path.chmod(0o644)
        os.utime(path, (0, 0), follow_symlinks=False)
        names.append(f'./{path.relative_to(root)}')
    with image.open('xb') as out:
        subprocess.run(['cpio', '-o', '-H', 'newc', '--null', '--reproducible', '--owner=0:0'],
                       cwd=root, env=ENV, input=('\0'.join(names) + '\0').encode(),
                       stdout=out, check=True, timeout=20)


def native(root):
    if 0 in (os.getuid(), os.geteuid()):
        raise RuntimeError('run unprivileged')
    return subprocess.run(['/usr/bin/bwrap', '--unshare-all', '--uid', '0', '--gid', '0',
                           '--die-with-parent', '--new-session', '--ro-bind', root, '/',
                           '--tmpfs', '/tmp', '--chdir', '/', *ENTRY], env=ENV,
                          input=b'', capture_output=True, timeout=30)


def guest(image, backend):
    result = subprocess.run([KERNEL, '--' + backend, '--root', '--report', '--memory', '512',
                             '--wall-ms', '60000', '--initramfs', image, '--', *ENTRY],
                            env=ENV, input=b'', capture_output=True, timeout=90)
    if (result.returncode or result.stderr or
            result.stdout != BANNER + EXPECTED + b'\nForm Kernel: exit 0x0 \n'):
        raise AssertionError(result)


class ArchPkg(unittest.TestCase):
    def test_guest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / 'tree'
            root.mkdir()
            stage(root)
            image = Path(tmp) / 'root.cpio'
            archive(root, image)
            for backend in ('kvm', 'tcg'):
                with self.subTest(backend=backend):
                    guest(image, backend)

    def test_native(self):
        for corrupt in (False, True):
            with self.subTest(corrupt=corrupt), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                stage(root, corrupt)
                result = native(root)
                self.assertEqual(result.returncode, 12 if corrupt else 0, result)
                self.assertEqual(result.stderr, b'')
                if corrupt:
                    self.assertTrue(result.stdout.startswith(b'checked form-probe 1-1\nexpected root/item differ'), result)
                else:
                    self.assertEqual(result.stdout, EXPECTED)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', nargs='?', default='native', choices=['native', 'image', 'kvm', 'tcg'])
    parser.add_argument('path', nargs='?', type=Path)
    args = parser.parse_args()
    if args.mode == 'native':
        unittest.main(argv=[__file__, 'ArchPkg.test_native'])
    elif args.mode == 'image' and not args.path:
        parser.error('image requires PATH')
    else:
        with tempfile.TemporaryDirectory() as tmp:
            image = args.path or Path(tmp) / 'root.cpio'
            if args.mode == 'image' or not args.path:
                root = Path(tmp) / 'tree'
                root.mkdir()
                stage(root)
                archive(root, image)
            if args.mode != 'image':
                guest(image, args.mode)
