"""Offline superblock controls with mocked I/O only."""
from pathlib import Path
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

if __package__:
    from . import test_root_media as t
else:
    import test_root_media as t


class SuperCopies(TestCase):
    def test_offsets_and_checksums(self):
        volume = t.compare.boot_volume
        first, count, size, head, tail = volume._layout(direct=True)
        start = (first + count) * 512
        crc = t.btrfs_fixture._crc
        originals = {}
        for address in (65536, 67108864, 274877906944):
            page = bytearray(4096)
            page[48:56] = address.to_bytes(8, 'little')
            page[64:72] = b'_BHRfS_M'
            page[112:120] = t.root_media.system_bytes().to_bytes(8, 'little')
            page[:4] = crc(page[32:])
            originals[start + address] = bytes(page)
        a, b, c = originals

        def read(fd, n, pos):
            self.assertEqual(n, 4096)
            if pos < len(head):
                return head[pos:pos+n]
            if pos >= size - len(tail):
                offset = pos - size + len(tail)
                return tail[offset:offset+n]
            return originals[pos]

        info = SimpleNamespace(st_size=size, st_nlink=1)
        with (patch.object(volume, '_regular'), patch.object(t.os, 'fstat', return_value=info),
              patch.object(t.os, 'pread', read),
              patch.object(t.os, 'pwrite', return_value=4096) as write):
            for bad, offsets in zip(('', 'A', 'B', 'C', 'AB', 'AC', 'BC'),
                                    ([], [a], [b], [c], [a, b], [a, c], [b, c])):
                for conflict in (('', 'metadata', 'address') if bad in ('', 'A') else ('',)):
                    write.reset_mock()
                    t._super_fault(Path.cwd(), bad, conflict)
                    writes = [call.args[1:] for call in write.call_args_list]
                    self.assertEqual([pos for _, pos in writes], offsets + ([c] if conflict else []))
                    for page, pos in writes:
                        expected = bytearray(originals[pos])
                        if pos in offsets:
                            expected[0] ^= 1
                        elif conflict == 'metadata':
                            expected[-1] ^= 1
                            expected[:4] = crc(expected[32:])
                        else:
                            expected = originals[b]
                        self.assertEqual(page, expected)
            write.reset_mock()
            with self.assertRaisesRegex(AssertionError, 'valid free space tree'):
                t._super_fault(Path.cwd(), 'A', '', cache_loss=1)
            write.assert_not_called()
            for pos, raw in originals.items():
                page = bytearray(raw)
                page[180:188] = (0x800000000000000b).to_bytes(8, 'little')
                page[:4] = crc(page[32:])
                originals[pos] = bytes(page)
            for bit in (1, 2):
                write.reset_mock()
                t._super_fault(Path.cwd(), 'A', '', cache_loss=bit)
                writes = [call.args[1:] for call in write.call_args_list]
                self.assertEqual([pos for _, pos in writes], [a, b, c])
                for page, pos in writes:
                    expected = bytearray(originals[pos])
                    if pos == a:
                        expected[0] ^= 1
                    else:
                        expected[180] &= ~bit
                        expected[:4] = crc(expected[32:])
                    self.assertEqual(page, expected)
            write.reset_mock()
            for bad, conflict, loss in (('B', '', 1), ('A', 'metadata', 1), ('A', '', 3)):
                with self.assertRaisesRegex(AssertionError, 'unsupported free space tree'):
                    t._super_fault(Path.cwd(), bad, conflict, cache_loss=loss)
            write.assert_not_called()
            originals[c] = originals[b]
            with self.assertRaisesRegex(AssertionError, 'original superblock C'):
                t._super_fault(Path.cwd(), 'A', '')
            write.assert_not_called()
