"""Offline Linux NVMe archive and serial receipt controls. Never execute /init."""
from hashlib import sha256
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import boot_volume, compare, linux_control as control, linux_nvme as nv
else:
    import boot_volume, compare, linux_control as control, linux_nvme as nv

FS = 'abcd1234-1234-4321-8123-123456789abc'
OTHER = 'ffff' + FS[4:]
TOKEN = '0123456789abcdef' * 2
FORM = boot_volume.root_options(FS)
LINUX = r'initrd=\initramfs-linux.img ' + FORM
DRIVERS = ('/drivers/nvme-keyring.ko.zst', '/drivers/nvme-auth.ko.zst',
           '/drivers/nvme-core.ko.zst', '/drivers/nvme.ko.zst')
ROWS = (
    'BdsDxe: starting Boot0001 PciRoot(0x0)/Pci(0x5,0x0)/NVMe(0x1,00-00)',
    '[    0.000000] Linux version 6.15-test (builder@test)',
    '[    0.000000] efi: EFI v2.70 by EDK II',
    '[    0.000000] Kernel command line: ' + LINUX,
    '[    0.432102] Freeing initrd memory: 8192K',
    '[    0.520310] Run /init as init process',
    '[    0.613420] nvme nvme0: pci function 0000:00:05.0',
    '[    0.642521]  nvme0n1: p1 p2',
    '[    0.714420] BTRFS info (device nvme0n1p2): first mount of filesystem ' + FS,
    '[    0.715710] BTRFS info (device nvme0n1p2): using crc32c checksum algorithm',
    f'FORM NVME /dev/nvme0n1p2 2099200 7999474319 {FS} ro @',
    '[    1.041201] systemd[1]: systemd 257 running in system mode.',
)


def serial(rows):
    return ('\r\n'.join(rows) + '\r\n').encode('ascii')


def service_log(options):
    return serial((ROWS[-1], '[  OK  ] Reached target Form control target.',
                   f'FORM FILES {TOKEN} 700:600:400:440:550',
                   f'FORM LIVE 43 2.00 33.01 {TOKEN} form-peer.service ActiveState=inactive',
                   'FORM PID1 ROOT ' + TOKEN, 'FORM PID1 CMD ' + options,
                   'FORM PID1 BUS Id=form-check.target', 'ActiveState=active',
                   'FORM PID1 JOB active 41 inactive 42 1/3 1/3 64:64 64:64',
                   'FORM PID1 TARGET 43', 'FORM CONTROL DONE'))


class Receipts(unittest.TestCase):
    def test_boot_route(self):
        log = serial(ROWS)
        with patch.object(control, 'os') as os:
            os.uname.return_value.release = '6.15-test'
            control._boot_evidence(log, True, nvme_uuid=FS)
            for direct, display in ((False, False), (True, True)):
                with self.assertRaises(ValueError):
                    control._boot_evidence(log, direct, display=display, nvme_uuid=FS)
            with self.assertRaises(RuntimeError):
                control._boot_evidence(log, True)

    def test_required_and_ordered(self):
        rows = [ROWS[0], *ROWS[3:]]
        nv.evidence(serial(rows), FS)
        for i in range(len(rows)):
            with self.subTest(drop=i), self.assertRaises(RuntimeError):
                nv.evidence(serial(rows[:i] + rows[i+1:]), FS)
            if i:
                swapped = rows.copy()
                swapped[i-1], swapped[i] = swapped[i], swapped[i-1]
                with self.subTest(swap=i), self.assertRaises(RuntimeError):
                    nv.evidence(serial(swapped), FS)

    def test_substitutions(self):
        marker = ROWS[10]
        for i, old, new in (
                (0, 'starting', 'loading'), (3, '] Kernel', '] log: Kernel'),
                (4, '8192K', '0K'), (6, '] nvme', '] echoed nvme'),
                (3, FS, OTHER), (3, LINUX, FORM), (3, LINUX, LINUX + ' rw'),
                (6, '05.0', '06.0'), (7, 'p2', 'p3'), (7, 'p2', 'p2 p3'),
                (8, FS, OTHER), (8, 'p2', 'p1'), (9, 'p2', 'p1'),
                (10, FS, OTHER), (10, 'p2', 'p1'), (10, '2099200', '2099201'),
                (10, '7999474319', '7999474318'), (10, 'ro', 'rw'), (10, '@', '@home'),
                (10, marker, 'echo ' + marker), (10, marker, marker + '\r\n' + marker)):
            rows = list(ROWS)
            rows[i] = rows[i].replace(old, new)
            with self.subTest(row=i, replacement=new), self.assertRaises(RuntimeError):
                nv.evidence(serial(rows), FS)

    def test_service_routes(self):
        for linux, expected in ((False, FORM), (True, LINUX)):
            args = dict(challenge=TOKEN, fsid=FS, linux_nvme_root=linux)
            self.assertEqual(compare.live_service(service_log(expected), **args)['pid'], 43)
            for bad in (FORM if linux else LINUX, expected + ' rw', expected.replace(FS, OTHER)):
                with self.subTest(linux=linux, options=bad):
                    self.assertFalse(compare.service(service_log(bad), **args))
            self.assertFalse(compare.service(service_log(expected).replace(TOKEN.encode(), b'a'*32), **args))
        self.assertFalse(compare.service(service_log(LINUX), challenge=TOKEN, linux_nvme_root=True))


class Archive(unittest.TestCase):
    def setUp(self):
        self.tree = SimpleNamespace(selector=FS, fsid=lambda: FS)
        self.tools = {'/bin/sh': b'inert'}
        self.users = self.enterContext(patch.object(nv.arch_userspace, '_files',
                                                    side_effect=lambda tools: self.tools.copy()))
        self.drivers = self.enterContext(patch.object(nv.linux_nvme_files, 'files',
                                                      return_value=dict.fromkeys(DRIVERS, b'inert')))
        self.launch = self.enterContext(patch.object(control, '_launch', return_value=b'log'))

    def test_archive(self):
        files = nv.files(FS)
        self.users.assert_called_once_with(('/bin/sh', '/usr/bin/insmod', '/usr/bin/blkid',
                                            '/usr/bin/mount', '/usr/bin/sleep', '/usr/bin/switch_root'))
        init = files['/init'].decode('ascii').splitlines()
        self.assertEqual([s for s in init if s.startswith('insmod ')], ['insmod ' + p for p in DRIVERS])
        checks = [f'''test "$options" = '{LINUX}' '''.strip(),
                  'node=/dev/nvme0n1p2', 'test "$start:$sectors" = 2099200:7999474319',
                  f'''test "$fsid" = '{FS}' '''.strip(),
                  'mount -n -t btrfs -o ro,nodiscard,subvol=@ "$node" /sysroot',
                  'test "$seen" = 1', 'test -f /sysroot/etc/form-root',
                  r'''printf 'FORM NVME %s %s %s %s ro @\n' "$node" "$start" "$sectors" "$fsid"''',
                  'exec switch_root /sysroot /sbin/init']
        positions = [init.index(line) for line in checks]
        self.assertEqual(positions, sorted(positions))
        archive = control.newc(files)
        self.assertNotIn(TOKEN.encode(), archive)
        self.assertEqual(control.boot_nvme(None, None, self.tree, TOKEN),
                         (b'log', sha256(archive).hexdigest()))
        self.launch.assert_called_once_with(None, None, archive, self.tree)

    def test_driver_closure(self):
        for paths in (DRIVERS[:-1], DRIVERS[::-1], DRIVERS + ('/drivers/extra',)):
            self.drivers.return_value = dict.fromkeys(paths, b'inert')
            with self.subTest(paths=paths), self.assertRaises(ValueError):
                control.boot_nvme(None, None, self.tree, TOKEN)
        self.launch.assert_not_called()

    def test_selector(self):
        for invalid in (None, FS.upper(), FS + ' rw', '00000000-0000-0000-0000-000000000000'):
            with self.subTest(selector=invalid), self.assertRaises(ValueError):
                nv.files(invalid)
        self.tree.selector = OTHER
        with self.assertRaises(ValueError):
            control.boot_nvme(None, None, self.tree, TOKEN)
        self.drivers.assert_not_called()
        self.launch.assert_not_called()

    def test_challenge(self):
        for bad in (None, TOKEN.encode(), TOKEN.upper(), TOKEN[:-1], TOKEN + '0', 'g'*32):
            with self.subTest(token=bad), self.assertRaises(ValueError):
                control.boot_nvme(None, None, self.tree, bad)
        self.users.assert_not_called()
        self.tools['/bin/sh'] += TOKEN.encode()
        self.assertIn(TOKEN.encode(), control.newc(nv.files(FS)))
        with self.assertRaises(ValueError):
            control.boot_nvme(None, None, self.tree, TOKEN)
        self.launch.assert_not_called()


if __name__ == '__main__':
    unittest.main()
