"""Alpine 3.22.8 BusyBox PID 1, offline, on a matched pair of disposable EFI guests.

Set ALPINE_MINIROOTFS to the local tar.gz after a checked form-kernel build
to run both TCG guests. Without it, only the protocol tests run.
No host extraction, chroot, repository access or execution of Alpine binaries.
"""
import io
import os
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.kernel import rootfs
from scripts.xps import boot_volume, compare, efi_guest, efi_kernel, linux_control

# alpine-minirootfs-3.22.8-x86_64.tar.gz, not selected from the host's root.
SHA256 = '2d7f46af9b7e86ad64ebeba3fe9b75b62dd5b259e708afb2ab21268f627696e5'
SIZE = 3647469
LIMIT = 16 << 20
INITTAB = b'''::sysinit:/bin/sh /alpine-test sysinit
::wait:/bin/sh /alpine-test packages
::wait:/bin/sh /alpine-test poweroff
::shutdown:/bin/sh /alpine-test shutdown
'''

# Pass a fresh challenge and PID through /run. Every successor must see its
# predecessor gone, with a live positive control in the same process (PID 1).
SERVICE = br'''set -eu
export LC_ALL=C
[ "$PPID" = 1 ]
kill -0 "$PPID"
read -r nonce < /alpine-token
save() {
    printf '%s %s %s\n' "$1" "$$" "$nonce" > /run/alpine-state
}
after() {
    read -r previous child value < /run/alpine-state
    [ "$previous" = "$1" ]
    [ "$value" = "$nonce" ]
    [ "$child" -gt 1 ]
    if kill -0 "$child" 2>/dev/null; then exit 1; fi
    printf 'ALPINE %s pid=%s ppid=%s reaped=%s\n' "$2" "$$" "$PPID" "$child"
}
installed() {
    /sbin/apk --no-cache --no-network --repositories-file /dev/null -v info --installed "$@"
}
case "$1" in
sysinit)
    [ ! -e /run/alpine-state ]
    save "$1"
    printf 'ALPINE sysinit pid=%s ppid=%s token=%s\n' "$$" "$PPID" "$nonce" ;;
packages)
    after sysinit "$1"
    read -r release < /etc/alpine-release
    printf 'ALPINE release=%s\n' "$release"
    installed busybox apk-tools alpine-release
    rc=0
    installed 'busybox=0' || rc=$?
    [ "$rc" = 1 ]
    printf 'ALPINE wrong-version=%s\n' "$rc"
    save "$1" ;;
poweroff)
    after packages "$1"
    save "$1"
    kill -s USR2 "$PPID" ;;
shutdown)
    after poweroff "$1"
    printf 'FORM CONTROL DONE\n'
    # Linux's control stops at the marker. Form must complete the shutdown.
    /bin/sleep 1 ;;
*) exit 1 ;;
esac
'''
POWERDOWN = (b'\rThe system is going down NOW!\n\rSent SIGTERM to all processes\n'
             b'\rSent SIGKILL to all processes\n\rRequesting system poweroff\n')
EXIT = b'Form Kernel: x86_64\n\nForm Kernel: exit 0x0 \n'


def archive(source, token):
    # Verify exactly the bytes to be parsed. As in the other XPS probes,
    # newc normalizes modes and emits its own console and null devices.
    with boot_volume._regular(source, 'rb') as f:
        blob = f.read(SIZE + 1)
    if len(blob) != SIZE or efi_kernel.digest(blob) != SHA256:
        raise ValueError('wrong Alpine minirootfs size or SHA256')
    with rootfs.decompress(blob) as stream:
        raw = stream.read(LIMIT + 1)
    if len(raw) > LIMIT:
        raise ValueError('oversized Alpine tar')
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as tar:
        for name, item in rootfs.index(tar, limit=LIMIT).items():
            if item.isdir():
                data = None
            elif item.issym():
                rootfs.link_bytes(name, item.linkname)
                data = linux_control.Link(item.linkname)
            elif item.isfile():
                with tar.extractfile(item) as stream:
                    data = stream.read()
                if len(data) != item.size:
                    raise ValueError('short Alpine file')
            else:
                raise ValueError('unexpected Alpine hard link')
            files['/' + name] = data
    if (files.get('/sbin/init') != linux_control.Link('/bin/busybox') or
            not isinstance(files.get('/etc/inittab'), bytes) or
            files.keys() & {'/init', '/alpine-test', '/alpine-token', '/run/alpine-state'}):
        raise ValueError('unexpected Alpine init layout')
    files.update({'/proc': None, '/init': linux_control.Link('/sbin/init'),
                  '/etc/inittab': INITTAB, '/alpine-test': SERVICE,
                  '/alpine-token': token.encode('ascii') + b'\n'})
    return linux_control.newc(files)


def receipt(data, token, *, linux=False):
    """Match the entire service transcript. Only the child PIDs may vary."""
    if not isinstance(data, bytes) or not isinstance(token, str) or not re.fullmatch('[a-f0-9]{32}', token):
        raise ValueError('invalid Alpine transcript or challenge')
    if linux:
        prelude, marker, data = data.partition(b'Run /init as init process\r\n')
        if not marker or b'ALPINE ' in prelude or b'FORM CONTROL DONE' in prelude:
            raise ValueError('missing or ambiguous Linux init handoff')
    pids = tuple(map(int, re.findall(rb'(?m)^ALPINE [a-z]+ pid=([1-9][0-9]{0,6}) ', data)))
    if len(pids) != 4 or len(set(pids)) != 4 or min(pids) <= 1 or max(pids) >= 1 << 22:
        raise ValueError(f'invalid Alpine service PIDs: {data[-512:]!r}')
    first, second, third, last = pids
    expected = (f'ALPINE sysinit pid={first} ppid=1 token={token}\n'
                f'ALPINE packages pid={second} ppid=1 reaped={first}\n'
                'ALPINE release=3.22.8\n'
                'busybox-1.37.0-r20\napk-tools-2.14.13-r0\nalpine-release-3.22.8-r0\n'
                'ALPINE wrong-version=1\n'
                f'ALPINE poweroff pid={third} ppid=1 reaped={second}\n'
                f'ALPINE shutdown pid={last} ppid=1 reaped={third}\n'
                'FORM CONTROL DONE\n').encode('ascii')
    if data != (expected.replace(b'\n', b'\r\n') if linux else expected):
        raise ValueError(f'incorrect Alpine service output: {data[-512:]!r}')
    return pids


def form_receipt(result, token):
    status, output, error, log = result
    if status != 0 or error != POWERDOWN or log != EXIT:
        raise ValueError(f'bad Alpine poweroff: {status} {error[-256:]!r} {log[-256:]!r}')
    return receipt(output, token)


def check(work, pkg, source):
    """Use a fresh private work directory, checked serverless package and local tar.gz."""
    token = os.urandom(16).hex()
    raw = archive(source, token)
    images = (linux_control._KERNEL, linux_control._OVMF, boot_volume._BOOT,
              pkg / 'form-kernel.elf', pkg / 'seal')
    before = {p.name: efi_kernel.digest(p.read_bytes()) for p in images}
    if before[boot_volume._BOOT.name] != boot_volume._DIGEST:
        raise ValueError('unreviewed systemd-boot image')
    loader, flat = compare._images(work, pkg)
    packed = linux_control.zstd(work, raw)
    control = linux_control.boot(linux_control._KERNEL, packed, work, expanded=raw)
    linux = receipt(control, token, linux=True)
    result = efi_guest.boot(work, loader, flat, packed, expanded=raw)
    form = form_receipt(result, token)
    if any(efi_kernel.digest(p.read_bytes()) != before[p.name] for p in images):
        raise ValueError('boot inputs changed during Alpine comparison')
    return dict(alpine_sha256=SHA256, newc_sha256=efi_kernel.digest(raw),
                initrd_sha256=efi_kernel.digest(packed), loader_sha256=efi_kernel.digest(loader[0]),
                images=before, linux_pids=linux, form_pids=form, form_exit=result[0])


class AlpineInit(unittest.TestCase):
    token = 'ab' * 16
    output = (b'ALPINE sysinit pid=2 ppid=1 token=' + token.encode() + b'\n'
              b'ALPINE packages pid=3 ppid=1 reaped=2\nALPINE release=3.22.8\n'
              b'busybox-1.37.0-r20\napk-tools-2.14.13-r0\nalpine-release-3.22.8-r0\n'
              b'ALPINE wrong-version=1\nALPINE poweroff pid=6 ppid=1 reaped=3\n'
              b'ALPINE shutdown pid=7 ppid=1 reaped=6\nFORM CONTROL DONE\n')
    prefix = b'[    3.123456] Run /init as init process\r\n'

    @unittest.skipUnless(os.getenv('ALPINE_MINIROOTFS'), 'supply the pinned Alpine minirootfs')
    def test_efi_pair(self):
        pkg = Path(__file__).resolve().parents[2] / '.lake/serverless'
        with tempfile.TemporaryDirectory() as tmp:
            report = check(Path(tmp), pkg, Path(os.environ['ALPINE_MINIROOTFS']))
        self.assertEqual(report['form_exit'], 0)
        self.assertEqual(len(report['linux_pids']), 4)
        self.assertEqual(len(report['form_pids']), 4)

    def test_pair(self):
        linux = self.output.replace(b'pid=2 ', b'pid=77 ').replace(b'reaped=2', b'reaped=77')
        self.assertEqual(receipt(self.prefix + linux.replace(b'\n', b'\r\n'), self.token,
                                 linux=True), (77, 3, 6, 7))
        self.assertEqual(form_receipt((0, self.output, POWERDOWN, EXIT), self.token), (2, 3, 6, 7))

    def test_missing_duplicate_and_reordered(self):
        rows = self.output.splitlines(keepends=True)
        for row in rows:
            for change in (b'', row * 2):
                self.reject(self.output.replace(row, change))
        for a, b in zip(rows, rows[1:]):
            self.reject(self.output.replace(a + b, b + a))

    def reject(self, bad):
        for linux in (False, True):
            data = self.prefix + bad.replace(b'\n', b'\r\n') if linux else bad
            with self.subTest(data=data), self.assertRaises(ValueError):
                receipt(data, self.token, linux=linux)

    def test_incorrect(self):
        for old, new in ((b'pid=2 ', b'pid=1 '), (b'pid=3 ', b'pid=03 '), (b'pid=7 ', b'pid=6 '),
                         (b'ppid=1', b'ppid=2'), (b'reaped=2', b'reaped=3'),
                         (b'3.22.8', b'3.22.7'), (b'1.37.0-r20', b'1.37.0-r21'),
                         (b'wrong-version=1', b'wrong-version=0'), (b'token=ab', b'token=aa')):
            self.reject(self.output.replace(old, new))
        for bad in (self.output[:-1], self.output + b'noise', b'\x00' + self.output):
            self.reject(bad)
        for prefix in (b'', b'ALPINE sysinit\n' + self.prefix, b'FORM CONTROL DONE\n' + self.prefix):
            with self.assertRaises(ValueError):
                receipt(prefix + self.output.replace(b'\n', b'\r\n'), self.token, linux=True)

    def test_reject_unclean_shutdown(self):
        for status, error, log in ((124, POWERDOWN, EXIT), (0, b'', EXIT),
                                   (0, POWERDOWN + b'warning', EXIT), (0, POWERDOWN, b'')):
            with self.assertRaises(ValueError):
                form_receipt((status, self.output, error, log), self.token)

    def test_unpinned_root(self):
        with (patch.object(boot_volume, '_regular', return_value=io.BytesIO(bytes(SIZE))),
              patch.object(rootfs, 'decompress', side_effect=AssertionError('unverified input')),
              self.assertRaisesRegex(ValueError, 'SHA256')):
            archive(None, self.token)


if __name__ == '__main__':
    unittest.main()
