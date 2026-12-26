"""Direct Btrfs fixtures and service receipts. No images of the host or mounts."""
from pathlib import Path
import os
import tempfile
import unittest

if __package__:
    from . import compare as c, root_media as m
else:
    import compare as c
    import root_media as m


class DirectRoot(unittest.TestCase):
    challenge = 'a1b2' * 8

    def test_receipt(self):
        prompt = b'systemd running in system mode\r\nReached target Form control target.\r\n'
        root = b'FORM PID1 ROOT ' + self.challenge.encode() + b'\r\n'
        cmd = b'FORM PID1 CMD ' + c.boot_volume.ROOT_OPTIONS.encode() + b'\r\n'
        tail = (b'FORM PID1 BUS Id=form-check.target\r\nActiveState=active\r\n'
                b'FORM PID1 JOB active 48 inactive 53 1/3 1/3 64:64 64:64\r\n'
                b'FORM PID1 TARGET 42\r\nFORM CONTROL DONE\r\n')
        sample = prompt + root + cmd + tail
        def accepted(data):
            return c.service(data, challenge=self.challenge)
        self.assertTrue(accepted(sample))
        fsid = 'fa452fa5-6406-4b18-ad12-4b8cb72f00e8'
        selected = sample.replace(c.boot_volume.ROOT_OPTIONS.encode(),
                                  c.boot_volume.root_options(fsid).encode())
        self.assertIn(b'CMD root=UUID=' + fsid.encode() + b' ro rootflags=subvol=@ ', selected)
        self.assertNotIn(b'rootfstype=', selected)
        self.assertTrue(c.service(selected, challenge=self.challenge, fsid=fsid))
        self.assertFalse(accepted(selected))
        self.assertFalse(c.service(selected, challenge=self.challenge, fsid=fsid[:-1] + '9'))
        self.assertFalse(c.service(sample, challenge=self.challenge, fsid=fsid))
        for key in (fsid.upper(), fsid + '\n', fsid[:-1] + 'x', '0' * 32,
                    '00000000-0000-0000-0000-000000000000', 123):
            with self.assertRaises(ValueError):
                c.boot_volume.root_options(key)
        self.assertTrue(accepted(sample.replace(b'\r\n', b'\n')))
        self.assertFalse(c.service(sample))
        self.assertFalse(c.service(sample, challenge='0' * 32))
        for bad in (prompt + cmd + tail, prompt + cmd + root + tail,
                    sample.replace(b'active 48', b'active 42'),
                    sample.replace(b'inactive 53', b'failed 53'),
                    sample.replace(b'1/3 1/3', b'1/3 2/3'),
                    sample.replace(b'64:64 64:64', b'64:64 64:128'),
                    sample.replace(b'FORM PID1 JOB active 48 inactive 53 1/3 1/3 64:64 64:64\r\n', b''),
                    root + sample, sample + root, sample + b'FORM PID1 BAD\n',
                    sample.replace(root, b'quoted ' + root), sample.replace(b'a1b2', b'a1\x1b[0mb2'),
                    sample.replace(b'ro ', b'rw '), sample.replace(b'42', b'1'),
                    sample.replace(b'ActiveState=active', b'ActiveState=failed'),
                    sample.replace(b'CMD ', b'CMD initrd=\\initrd '), sample[:-2]):
            self.assertFalse(accepted(bad), bad)

    def test_inputs(self):
        elf = b'\x7fELF test'
        files = c.init_files({'/bin/sh': elf, c.arch_userspace.LOADER: elf,
                              c.arch_userspace.SYSTEMD: elf})
        tree = c.system_tree(files, self.challenge)
        self.assertIn('/init', files)
        self.assertNotIn('/sbin/init', tree)
        self.assertEqual(tree['/sbin'], c.linux_control.Link('usr/bin'))
        self.assertEqual(tree['/usr/bin/init'], c.linux_control.Link('../lib/systemd/systemd'))
        self.assertEqual(tree['/bin'], c.linux_control.Link('usr/bin'))
        self.assertEqual(tree['/usr/bin/sh'], c.linux_control.Link('bash'))
        self.assertEqual(tree['/lib64'], c.linux_control.Link('usr/lib'))
        self.assertEqual(tree['/etc/systemd/system/default.target'], c.linux_control.Link('form-check.target'))
        self.assertNotIn(files['/init'], tree.values())
        self.assertNotIn('/init', tree)
        self.assertNotIn('/initrd', tree)
        for marker in ('/not-selected', '/not-home', '/not-log'):
            self.assertNotIn(marker, tree)
            self.assertIn(b'[ ! -e ' + marker.encode() + b' ]', tree['/etc/form-control.sh'])
        self.assertEqual(tree['/etc/form-root'], self.challenge.encode() + b'\n')
        self.assertNotIn(self.challenge.encode(), tree['/etc/form-control.sh'])
        self.assertIn(b'/etc/form-root', tree['/etc/form-control.sh'])
        archive = m.expected(tree)
        self.assertNotIn(b'sbin/init\0', archive)
        self.assertIn(b'usr/bin/init\0', archive)
        for extra in ({'/sbin': c.linux_control.Link('../usr/bin')},
                      {'/etc/systemd/system/default.target': c.linux_control.Link('/etc/passwd')},
                      {'/usr/bin/init': c.linux_control.Link('../../../../outside')},
                      {'/sbin/init': elf}, {'/bin/sh': elf}):
            with self.assertRaises(ValueError):
                m.expected({**tree, **extra})
        for value in ('a'*33, 'A'*32, 'a'*31+'\n', '0', 5, None):
            with self.assertRaises(ValueError):
                c.system_tree(files, value)
        for reserved in ('/sbin/init', '/initrd', '/not-selected', '/not-home', '/not-log', '/etc/form-root'):
            with self.assertRaises(ValueError):
                c.system_tree({**files, reserved: b'x'}, self.challenge)

    def test_declared_aliases(self):
        elf = b'\x7fELF test'
        tree = c.system_tree(c.init_files({'/bin/sh': elf, c.arch_userspace.LOADER: elf,
                                           c.arch_userspace.SYSTEMD: elf}), self.challenge)
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as name:
            w = Path(name)
            m.prepare(w, tree)
            base = w / 'root/@'
            for path, target in m.ALIASES.items():
                self.assertEqual(os.readlink(base / path[1:]), target)

    def test_invalid_root(self):
        valid = {'/sbin/init': b'#!/bin/sh\n'}
        for extra in ({'/init': b'x'}, {'/initrd': None}, {'/init/sub': b'x'},
                      {'/sbin/init': b'x'}, {'/sbin/init': None}, {'/sbin': b'x'},
                      {'/../host': b'x'}, {'//link': None}, {'/./x': b''},
                      {'/path': c.linux_control.Link('/sbin/init')}, {'/a': b'', '/a/b': b''},
                      {'/a' * 33: None}, {'/' + str(i): b'' for i in range(8191)}):
            with self.assertRaises(ValueError):
                m.expected({**valid, **extra})
        with self.assertRaises(ValueError):
            m.expected({})
        # The directory /sbin and its init each occupy a catalog entry.
        for total in (4096, 4097, 8192):
            with self.subTest(total=total):
                files = {'/' + str(i): b'' for i in range(total - 2)}
                self.assertIn(b'sbin/init\x00', m.expected(valid | files))

    def test_system_geometry(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as name:
            from unittest import mock
            w = Path(name)
            files = {'/sbin/init': b'#!/bin/sh\n', '/etc/marker': b'a'}
            image = m.prepare_system(w, files)
            self.assertEqual(image.archive, m.expected(files))
            self.assertEqual(image.length, (7999474319 * 512) & -4096)
            self.assertLess(image.partition.stat().st_blocks * 512, 512 << 20)
            selected = image.by_uuid()
            self.assertEqual(selected.length, image.length)
            self.assertEqual(selected.selector, image.fsid())
            # No formatter or boot code is needed for this copy check.
            with mock.patch.object(m.volume, 'populate_root') as emit:
                selected.populate(w, b'test kernel')
            emit.assert_called_once_with(w, b'test kernel', fsid=selected.selector, reject_rw=False)
            disk = w / 'nvme.raw'
            self.assertLess(disk.stat().st_blocks * 512, 512 << 20)
            with image.partition.open('rb') as src, disk.open('rb') as dst:
                for offset in (65536, 64 << 20, 256 << 30):
                    src.seek(offset)
                    block = src.read(4096)
                    self.assertEqual(block[64:72], b'_BHRfS_M')
                    self.assertEqual(int.from_bytes(block[48:56], 'little'), offset)
                    self.assertEqual(int.from_bytes(block[112:120], 'little'), image.length)
                    dst.seek(2099200 * 512 + offset)
                    self.assertEqual(dst.read(4096), block)
            with self.assertRaises(ValueError):
                m.SystemTree(image.partition, image.digest, image.archive).fsid()
            other = w / 'change'
            other.mkdir()
            with image.partition.open('r+b') as out:
                out.seek(1 << 40)
                out.write(b'changed')
            with mock.patch.object(m.volume, 'populate_root'):
                with self.assertRaisesRegex(ValueError, 'different root filesystem'):
                    selected.populate(other, b'test kernel')

    def test_tree(self):
        # Only mkfs in a child user namespace. Executable and data permissions
        # correspond to the independent archive, even under restrictive umask.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as name:
            w = Path(name)
            files = {'/sbin/init': b'#!/bin/sh\n', '/bin/probe': b'\x7fELF\0', '/etc/x': b'hello'}
            image = m.prepare(w, files)
            self.assertEqual(image.archive, m.expected(files))
            self.assertEqual(image.partition.stat().st_size, c.boot_volume.ROOT_BYTES)
            for leaf, mode in (('sbin/init', 0o755), ('bin/probe', 0o755), ('etc/x', 0o644)):
                self.assertEqual((w/'root/@'/leaf).stat().st_mode & 0o7777, mode)
            self.assertFalse((w/'root/sbin/init').exists())
            self.assertTrue((w/'root/not-selected').exists())
            with self.assertRaises(FileExistsError):
                m.prepare(w, files)
            selected = image.by_uuid()
            self.assertEqual(selected.selector, image.fsid())
            self.assertEqual(selected.archive, image.archive)
            self.assertEqual(selected.digest, image.digest)
            with self.assertRaisesRegex(ValueError, 'stale filesystem selector'):
                m.SystemTree(image.partition, image.digest, image.archive, 'invalid').populate(w, b'test')
            self.assertFalse((w/'nvme.raw').exists())
            same = w/'stale'
            same.mkdir()
            with self.assertRaisesRegex(ValueError, 'different root filesystem'):
                m.SystemTree(image.partition, '0' * 64, image.archive).populate(same, b'test kernel')


if __name__ == '__main__':
    unittest.main()
