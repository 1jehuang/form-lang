"""Offline transcript expectations only. No Linux guest or disk access."""
from hashlib import sha256
import unittest
from unittest.mock import patch

if __package__:
    from . import cow_tree as tree
else:
    import cow_tree as tree


TOKEN = b'a' * 32 + b'\n'
UPDATE = bytes(range(256)) * 8
CHANGES = [b'chown 1000:100 /mnt/profile', b'chown 0:81 /mnt/profile/cache',
           b'chown 70000:80000 /mnt/profile/cache/value',
           b'chown -h 1001:1002 /mnt/profile/current']


def digest(data):
    return sha256(data).hexdigest().encode('ascii')


def inventory(initial, owned):
    profile, cache, value, current = (
        (b'1000 100', b'0 81', b'70000 80000', b'1001 1002') if owned else (b'0 0',) * 4)
    reply = digest(TOKEN) + b'  /mnt/profile/cache/value\n'
    rows = [b'/mnt/profile 41ed %s 1' % profile]
    if initial:
        rows.extend([b'/mnt/profile/answer 81a4 0 0 1 91', digest(reply) + b'  /mnt/profile/answer'])
    rows.extend([
        b'/mnt/profile/cache 41ed %s 1' % cache,
        b'/mnt/profile/cache/value 81a4 %s 1 %d' % (value, 33 if initial else 2048),
        digest(TOKEN if initial else UPDATE) + b'  /mnt/profile/cache/value',
        b'/mnt/profile/current a1ff %s 1 11' % current,
        b'/mnt/profile/current -> cache/value',
        b'/mnt/run 41ed 0 0 1',
    ])
    if initial:
        rows.append(b'/mnt/run/empty 41ed 0 0 1')
    else:
        rows.extend([
            b'/mnt/run/session 41ed 0 0 1',
            b'/mnt/run/session/latest a1ff 0 0 1 21',
            b'/mnt/run/session/latest -> ../../profile/current',
            b'/mnt/run/session/value 81a4 0 0 1 10',
            digest(b'new child\n') + b'  /mnt/run/session/value',
        ])
    return rows + [b'/mnt/run/value 81a4 0 0 1 8', digest(b'sibling\n') + b'  /mnt/run/value']


class TreeOwners(unittest.TestCase):
    def test_plain(self):
        self.exchange(tree.populate, tree.verify, False)
        self.assertEqual(tree._rows(TOKEN, initial=True), inventory(True, False))
        self.assertEqual(tree._rows(UPDATE, initial=False), inventory(False, False))

    def test_owned(self):
        self.exchange(tree.populate_owned, tree.verify_owned, True)

    def exchange(self, populate, verify, owned):
        work = object()
        with patch.object(tree, 'cow_linux') as linux, patch.object(tree, 'cow_media') as media:
            linux._START = b''
            linux.initial.return_value = b'seed'
            linux._control.return_value = b'archive'
            linux._check_image.return_value = b'edited'
            self.assertEqual(populate(work, TOKEN), b'edited')
            linux.initial.assert_called_once_with(work, TOKEN)
            linux._check_image.assert_called_once_with(
                work, b'seed', b'archive', inventory(True, owned), exchange=True)
            script, tools = linux._control.call_args.args
            self.assertEqual('/usr/bin/chown' in tools, owned)
            lines = script.splitlines()
            self.assertEqual([s for s in lines if b'chown' in s], CHANGES if owned else [])
            if owned:
                end = lines.index(b'umount -n /mnt')
                self.assertEqual(lines[end - 4:end], CHANGES)
            linux.reset_mock()
            for size in (2047, 2049):
                with self.assertRaises(ValueError):
                    verify(work, b'final', b'x' * size)
            verify(work, b'final', UPDATE)
            media.inspect.assert_called_once_with(b'final')
            linux._control.assert_called_once_with(tree._LIST, ('/usr/bin/readlink',))
            self.assertIn(b'if test -L "$f"; then', tree._LIST)
            self.assertNotIn(b'chown', tree._LIST)
            linux._check_image.assert_called_once_with(
                work, b'final', b'archive', inventory(False, owned))


if __name__ == '__main__':
    unittest.main()
