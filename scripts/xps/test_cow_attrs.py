"""Offline controls for both attribute commits. No guest, archive build or mount."""
from struct import pack
from types import SimpleNamespace
import unittest
from unittest.mock import call, patch

if __package__:
    from . import test_cow_media as cow
    from .test_cow_reassign import receipt
else:
    import test_cow_media as cow
    from test_cow_reassign import receipt


MARKER, FIRST, SECOND = (s * 32 + b'\n' for s in (b'a', b'b', b'c'))
NOTE = (800, 24, 0x4908be22)
EMPTY = (800, 24, 0x486f2c5e)


def items(epoch, token, edited):
    def attr(name, data):
        return bytes(17) + pack('<QHH', epoch, len(data), len(name)) + b'\x08' + name + data

    # Neither key order nor inode assignment determines which name owns a value.
    tree = {(800, 12, 256): pack('<QH', 2, 6) + b'report',
            (700, 12, 256): pack('<QH', 3, 6) + b'marker',
            (300, 12, 256): pack('<QH', 4, 4) + b'desk',
            (300, 24, 0xc30e662a): attr(b'user.project', token),
            NOTE: attr(b'user.note', token),
            (800, 24, 0x6d66af86): attr(b'user.raw', b'\0\x01\xff\n')}
    if not edited:
        tree[EMPTY] = attr(b'user.empty', b'')
    return tree


class PackedAttributes(unittest.TestCase):
    def test_empty_then_absent(self):
        for edited in (False, True):
            valid = items(10, FIRST, edited)
            cow._attr_items(valid, 10, FIRST, edited=edited)
            with self.assertRaises(ValueError):
                cow._attr_items(valid, 10, FIRST, edited=not edited)

    def test_stale_or_wrong_item(self):
        tree = items(11, SECOND, True)
        note = tree[NOTE]
        for bad in (items(10, SECOND, True), items(11, FIRST, True),
                    tree | {NOTE: note[:-1]}, tree | {NOTE: note + b'\0'},
                    tree | {(700, 24, NOTE[2]): note},
                    tree | {(700, 12, 256): tree[800, 12, 256]}):
            with self.assertRaises(ValueError):
                cow._attr_items(bad, 11, SECOND, edited=True)
        for pos in (0, 17, 25, 27, 29, 30, len(note) - 1):
            with self.subTest(pos=pos), self.assertRaises(ValueError):
                changed = bytearray(note)
                changed[pos] ^= 1
                cow._attr_items(tree | {NOTE: bytes(changed)}, 11, SECOND, edited=True)


class AttributeCommits(unittest.TestCase):
    def setUp(self):
        def stub(module, name, **kwargs):
            return self.enterContext(patch.object(module, name, **kwargs))

        self.token = stub(cow.secrets, 'token_hex', side_effect=['a' * 32, 'b' * 32, 'c' * 32])
        self.start = stub(cow.cow_linux, 'initial', return_value=b'base')
        stub(cow.arch_userspace, '_files', return_value={})
        self.carrier = stub(cow.compare, 'carrier', side_effect=[(x, b'cold') for x in range(4)])
        self.write = receipt(0, b'', b'first')
        self.read = receipt(7, MARKER + FIRST, b'first')
        self.edit = receipt(0, b'', b'next')
        self.verify = receipt(7, MARKER + SECOND, b'next')
        self.boot = stub(cow.vm, '_boot', side_effect=[self.write, self.read, self.edit, self.verify])
        self.transition = stub(cow.cow_media, 'transition', side_effect=[
            SimpleNamespace(fsid=b'fs', slots=(0, 1, n), generation=n) for n in (10, 11)])
        self.leaf = stub(cow.cow_media, '_leaf')
        self.tree = stub(cow.cow_sectors, '_items', side_effect=[items(10, FIRST, False), items(11, SECOND, True)])
        self.linux = stub(cow.cow_attrs_linux, 'verify')
        stub(cow, 'print', create=True)

    def test_two_fresh_readers_and_same_media(self):
        cow.attributes('work', 'loader', 'flat', b'client')
        self.start.assert_called_once_with('work', MARKER)
        self.assertEqual(self.boot.call_args_list, [
            call('work', 'loader', 'flat', (i, b'cold'), disk)
            for i, disk in enumerate((b'base', b'first', b'first', b'next'))])
        for i, mode in enumerate((b'write', b'read', b'edit', b'verify')):
            files = self.carrier.call_args_list[i].args[1]
            self.assertIn(b'/bin/check-attrs ' + mode + b'\n', files['/init'])
            self.assertEqual(files.get('/etc/form-attribute'), (FIRST, None, SECOND, None)[i])
        self.assertEqual(self.transition.call_args_list, [call(b'base', b'first'), call(b'first', b'next')])
        self.assertEqual(self.leaf.call_args_list, [call(d, b'fs', 5, n, n) for d, n in ((b'first', 10), (b'next', 11))])
        self.assertEqual(self.linux.call_args_list, [call('work', b'first', MARKER, FIRST, edited=False),
                                                      call('work', b'next', MARKER, SECOND, edited=True)])

    def test_linux_then_form(self):
        self.boot.side_effect = [self.read, self.edit, self.verify]
        self.transition.side_effect = [SimpleNamespace(fsid=b'fs', slots=(0, 1, 11), generation=11)]
        self.tree.side_effect = [items(11, SECOND, True)]
        with patch.object(cow.cow_attrs_linux, 'create', return_value=b'first') as create:
            cow.attributes('work', 'loader', 'flat', b'client', linux_first=True)
        create.assert_called_once_with('work', MARKER, FIRST)
        self.start.assert_not_called()
        self.assertEqual(self.boot.call_args_list, [
            call('work', 'loader', 'flat', (i, b'cold'), disk)
            for i, disk in enumerate((b'first', b'first', b'next'))])
        for i, mode in enumerate((b'read', b'edit', b'verify')):
            files = self.carrier.call_args_list[i].args[1]
            self.assertIn(b'/bin/check-attrs ' + mode + b'\n', files['/init'])
            self.assertEqual(files.get('/etc/form-attribute'), (None, SECOND, None)[i])
        self.transition.assert_called_once_with(b'first', b'next')
        self.linux.assert_called_once_with('work', b'next', MARKER, SECOND, edited=True)

    def test_linux_recovery_must_not_write(self):
        self.boot.side_effect = [receipt(7, MARKER + FIRST, b'altered')]
        with patch.object(cow.cow_attrs_linux, 'create', return_value=b'first'), \
                self.assertRaisesRegex(ValueError, 'wrote'):
            cow.attributes('work', 'loader', 'flat', b'client', linux_first=True)
        self.transition.assert_not_called()
        self.linux.assert_not_called()

    def test_no_duplicate_challenge(self):
        self.token.side_effect = ['a' * 32] * 3
        with self.assertRaises(ValueError):
            cow.attributes('work', 'loader', 'flat', b'client')
        self.start.assert_not_called()

    def test_no_reader_leak(self):
        for token in (MARKER, FIRST, SECOND):
            self.token.side_effect = ['a' * 32, 'b' * 32, 'c' * 32]
            self.carrier.side_effect = [(0, b'writer'), (1, b'archive' + token)]
            self.transition.side_effect = [SimpleNamespace(fsid=b'fs', slots=(0, 1, 10), generation=10)]
            self.tree.side_effect = [items(10, FIRST, False)]
            self.boot.side_effect = [self.write]
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, 'archive contains'):
                cow.attributes('work', 'loader', 'flat', b'client')
        self.linux.assert_not_called()

    def test_stale_second_result(self):
        self.boot.side_effect = [self.write, self.read, self.edit, receipt(7, MARKER + FIRST, b'next')]
        with self.assertRaises(ValueError):
            cow.attributes('work', 'loader', 'flat', b'client')
        self.linux.assert_called_once_with('work', b'first', MARKER, FIRST, edited=False)

    def test_changed_medium_after_failed_boot(self):
        self.boot.side_effect = [self.write, receipt(7, MARKER + FIRST, b'next')]
        with self.assertRaisesRegex(ValueError, 'wrote to the test filesystem'):
            cow.attributes('work', 'loader', 'flat', b'client')
        self.linux.assert_not_called()


class AttributeCapacity(unittest.TestCase):
    def test_all_keys(self):
        def inode(size=0):
            return pack('<16xQQ20xI104x', size, size, 0o100644 if size else 0o40755)

        full = {'marker': MARKER, **{f'f{i:02d}': b'v' for i in range(31)}}
        for files, value, count in [({'marker': MARKER}, bytes(range(256)) * 16, 15),
                                    (full, FIRST, 170)]:
            # The directory index payloads are opaque to this check.
            tree = {(256, 1, 0): inode(), (256, 12, 256): bytes(12)}
            for ino, (name, data) in enumerate(files.items(), 300):
                tree[ino, 1, 0] = inode(len(data))
                tree[ino, 12, 256] = pack('<QH', ino, len(name)) + name.encode()
                tree[256, 84, ino] = tree[256, 96, ino] = b'index'
                tree[ino, 108, 0] = pack('<QQ5x', 12, len(data)) + data
            attrs = [(bytes([c + 97]), bytes([c])) for c in range(7)]
            for suffix, raw in attrs + [(b'x' * 250, value)]:
                name = b'user.' + suffix
                key = (300, 24, cow.link_layout._hash(name))
                tree[key] = bytes(17) + pack('<QHHB', 12, len(raw), len(name), 8) + name + raw
            self.assertEqual(len(tree), count)
            self.assertEqual(len(tree[key]), len(value) + 285)
            cow._limit_items(tree, 12, files, value)
            without = tree.copy()
            item = without.pop(key)
            for bad in (without, without | {(301, *key[1:]): item}, tree | {key: item[:-1]},
                        tree | {key: item[:-1] + bytes([item[-1] ^ 1])},
                        tree | {(300, 108, 0): tree[300, 108, 0][:-1] + b'!'}):
                with self.assertRaises(ValueError):
                    cow._limit_items(bad, 12, files, value)
            with self.assertRaises(ValueError):
                cow._limit_items(tree, 13, files, value)

    def test_challenges(self):
        for large in (MARKER + bytes(4063), FIRST + bytes(4063)):
            with patch.object(cow.secrets, 'token_bytes', return_value=large), \
                    patch.object(cow.secrets, 'token_hex', side_effect=['a' * 32, 'b' * 32]), \
                    patch.object(cow.cow_linux, 'initial') as start, self.assertRaises(ValueError):
                cow.attribute_limits(None, None, None, b'client')
            start.assert_not_called()
