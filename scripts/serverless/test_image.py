"""Check that admission and launch receive one immutable anonymous snapshot."""
import errno
import fcntl
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import paired


class Image(unittest.TestCase):
    def test_sealed_snapshot(self):
        snapshots = []
        def inspect(argv, timeout, directory, *, vm=False, image_fd=-1):
            self.assertEqual(argv[-1], f'/proc/self/fd/{image_fd}')
            self.assertEqual(os.fstat(image_fd).st_nlink, 0)
            required = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL
            self.assertEqual(fcntl.fcntl(image_fd, fcntl.F_GET_SEALS) & required, required)
            with self.assertRaises(PermissionError) as denied:
                os.pwrite(image_fd, b'!', 0x8000)
            self.assertEqual(denied.exception.errno, errno.EPERM)
            snapshots.append((os.fstat(image_fd).st_ino, Path(argv[-1]).read_bytes()))
            if vm:
                return 33, b'201000 1 2a\n202000 1 ff\nFORM BOOT DONE\n'
            return 0, b'42\n255\n'
        with patch.object(paired, 'bounded', inspect):
            result = paired.boot(paired.ROOT / '.lake/serverless/paired.elf',
                                 (41, b'\x01', 1), (0, b'\x02', 1))
        self.assertEqual(result, [42, 255])
        self.assertEqual(len(snapshots), 2)
        self.assertEqual(*snapshots)


    def test_wrong_but_well_formed_receipt(self):
        for bad in [b'201000 1 2b', b'201000 0 00', b'201000 1 ff']:
            with self.subTest(bad=bad), patch.object(paired, 'bounded', side_effect=[
                (0, b'42\n255\n'), (33, bad + b'\n202000 1 ff\nFORM BOOT DONE\n')]):
                with self.assertRaisesRegex(RuntimeError, 'receipt disagrees'):
                    paired.boot(paired.ROOT / '.lake/serverless/paired.elf',
                                (41, b'\x01', 1), (0, b'\x02', 1))


if __name__ == '__main__':
    unittest.main()
