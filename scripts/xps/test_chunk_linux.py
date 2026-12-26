"""Inert fixture checks: no package reads, mkfs or emulator."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import chunk_linux as c
else:
    import chunk_linux as c

GOOD = b'boot\r\nWIDE 2542620639232 4966055936\r\nFORM CONTROL DONE\r\n'


class Allocation(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.parent = Path(temp.name)
        self.work = self.parent / 'population'
        self.image = self.work / 'root.btrfs'

        def prepare(work, files):
            self.assertEqual((work, files), (self.work, {}))
            self.image.write_bytes(b'old')
            return c.root_media.SystemTree(self.image, 'old', b'archive', length=3)

        def stub(module, name, **kwargs):
            p = patch.object(module, name, **kwargs)
            self.addCleanup(p.stop)
            return p.start()

        stub(c.root_media, 'prepare_system', side_effect=prepare)
        stub(c.root_media, 'system_bytes', return_value=3)
        self.closure = stub(c.arch_userspace, '_files', return_value={})
        self.pack = stub(c.linux_control, 'newc', return_value=b'inert')
        self.start = stub(c.sp, 'Popen')
        self.proc = self.start.return_value.__enter__.return_value
        self.serial = stub(c.linux_control, '_serial', return_value=GOOD)

    def test_allocate(self):
        self.serial.side_effect = lambda *_: self.image.write_bytes(b'new') and GOOD
        tree = c.allocate(self.parent, {})
        with self.image.open('rb') as src:
            self.assertEqual(tree.digest, c.sparse_root.stream(src, 3))
        self.assertEqual((tree.archive, tree.length), (b'archive', 3))
        self.closure.assert_called_once_with(('/bin/sh', '/usr/bin/mount', '/usr/bin/umount',
                                              '/usr/bin/fallocate', '/usr/bin/stat', '/usr/bin/sleep'))
        init = self.pack.call_args.args[0]['/init']
        self.assertLess(init.index(b'umount -n /mnt'), init.index(b'FORM CONTROL DONE'))
        self.assertNotIn(b'-x', init)
        cmd, = self.start.call_args.args
        self.assertEqual(self.start.call_args.kwargs['cwd'], self.work)
        self.assertEqual(cmd.count('-drive'), 1)
        for key, value in [('-nic', 'none'), ('-accel', 'tcg,thread=single'), ('-smp', '1'),
                           ('-drive', 'file=root.btrfs,if=none,id=aux,format=raw,cache=writethrough,bps_wr=4194304')]:
            self.assertEqual(cmd[cmd.index(key) + 1], value)
        self.serial.assert_called_once_with(self.proc.stdout, 80)
        self.proc.terminate.assert_called_once_with()
        self.proc.wait.assert_called_once_with(timeout=4)
        with self.assertRaises(FileExistsError):
            c.allocate(self.parent, {})

    def test_parent(self):
        self.parent.chmod(0o755)
        for path in (self.parent, Path('.')):
            with self.assertRaises(ValueError):
                c.allocate(path, {})
        self.start.assert_not_called()

    def test_replace(self):
        def swap(*args):
            self.image.unlink()
            self.image.write_bytes(b'new')
            return GOOD
        self.serial.side_effect = swap
        with self.assertRaises(ValueError):
            c.allocate(self.parent, {})

    def test_growth(self):
        self.serial.side_effect = lambda *_: self.image.write_bytes(b'long') and GOOD
        with self.assertRaises(ValueError):
            c.allocate(self.parent, {})

    def test_limits(self):
        image = Mock()
        info = image.lstat.return_value
        info.st_uid = c.os.geteuid()
        info.st_mode = c.stat.S_IFREG
        info.st_size = 3
        for limit in (96, 512):
            info.st_nlink = 1
            info.st_blocks = limit * 2048
            c._check(image, 3, limit)
            info.st_blocks += 1
            with self.assertRaises(ValueError):
                c._check(image, 3, limit)
            info.st_blocks = 0
            info.st_nlink = 2
            with self.assertRaises(ValueError):
                c._check(image, 3, limit)

    def test_receipts(self):
        for bad in (GOOD * 2, GOOD + b'junk', GOOD.replace(b'4966', b'4967'),
                    GOOD.replace(b'WIDE ', b''), GOOD[:-1], b'+ stat\n' + GOOD):
            with self.assertRaises(ValueError):
                c._receipt(bad)
        self.serial.return_value = b''
        with self.assertRaises(ValueError):
            c.allocate(self.parent, {})
        self.proc.terminate.assert_called_once_with()
