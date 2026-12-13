"""Check that admission and launch receive one immutable anonymous snapshot."""
import errno
import fcntl
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import paired


VALID = (b'0000000000201000 0000000000000001 000000000000002a \n'
         b'0000000000202000 0000000000000001 00000000000000ff \n'
         b'FORM BOOT DONE\n')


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
                return 33, VALID
            return 0, VALID
        with patch.object(paired, 'bounded', inspect):
            result = paired.boot(paired.ROOT / '.lake/serverless/paired.elf',
                                 (41, b'\x01', 1), (0, b'\x02', 1))
        self.assertEqual(result, [42, 255])
        self.assertEqual(len(snapshots), 2)
        self.assertEqual(*snapshots)


    def test_wrong_but_well_formed_receipt(self):
        for bad in [VALID.replace(b'2a ', b'2b '), VALID.replace(b'2a ', b'ff '),
                    VALID.replace(b'1 000000000000002a', b'0 0000000000000000')]:
            with self.assertRaisesRegex(RuntimeError, 'receipt disagrees'):
                paired.receipts(33, bad, VALID)

    def test_reserved_calls_use_strict_profile(self):
        token = paired.lane_lock.set(object())
        try:
            with patch.object(paired, 'bounded', return_value=(1, b'')) as invoke:
                with self.assertRaisesRegex(RuntimeError, 'image rejected'):
                    paired.boot(paired.ROOT / '.lake/serverless/paired.elf',
                                (41, b'\x01', 0), (0, b'\x01', 1))
                invoke.assert_called_once()
                self.assertIn('--service-wire', invoke.call_args.args[0])
        finally:
            paired.lane_lock.reset(token)

    def test_wire_format(self):
        for i in range(len(VALID)):
            with self.subTest(offset=i), self.assertRaises(RuntimeError):
                paired.receipts(33, VALID[:i]+bytes([VALID[i]^1])+VALID[i+1:], VALID)
        for bad in (VALID.upper(), VALID.replace(b' ', b'\t'), VALID.replace(b'\n', b'\r'),
                    VALID[:-1], VALID + b'\n', VALID.replace(b'000000000020', b'0x0000000020')):
            with self.assertRaises(RuntimeError):
                paired.receipts(33, bad, VALID)
        with self.assertRaises(RuntimeError):
            paired.receipts(0, VALID, VALID)

    def test_all_byte_values_and_invalid(self):
        for value in range(256):
            slot = b'0000000000201000 0000000000000000 0000000000000000 \n'
            other = b'0000000000202000 0000000000000001 %016x \n' % value
            self.assertEqual(paired.receipts(33, slot+other+b'FORM BOOT DONE\n',
                                            slot+other+b'FORM BOOT DONE\n'), [None, value])


if __name__ == '__main__':
    unittest.main()
