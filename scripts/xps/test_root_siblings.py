import re
import tempfile
import unittest
from pathlib import Path
from uuid import UUID

if __package__:
    from . import root_media as media
else:
    import root_media as media


class RootSiblings(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.files = {'/sbin/init': b'#!fixture'}

    def test_profiles(self):
        ids = set()
        for build, names in ((media.prepare, {'@', '@home', '@log'}),
                             (media.prepare_default, {'@'})):
            work = self.work / build.__name__
            work.mkdir()
            tree = build(work, self.files)
            self.assertEqual(tree.archive, media.expected(self.files))
            ids.add(str(UUID(tree.fsid())))
            dump = media.run(work, 'btrfs', 'inspect-internal', 'dump-tree',
                             '-t', 'root', 'root.btrfs').decode()
            refs = re.findall(r'FS_TREE ROOT_REF (\d+)\).*\n\s*root ref key dirid 256 sequence \d+ name (\S+)', dump)
            roots = {name: number for number, name in refs}
            self.assertEqual(set(roots), names)
            self.assertEqual(len(set(roots.values())), len(names))
            default = 'FS_TREE' if len(names) == 3 else roots['@']
            self.assertRegex(dump, rf'location key \({default} ROOT_ITEM .*\n.*\n\s*name: default')
            for parent, name in (('', 'not-selected'), ('@home', 'not-home'), ('@log', 'not-log')):
                marker = work / 'root' / parent / name
                if not parent or parent in names:
                    self.assertTrue(marker.is_file())
                    self.assertFalse(marker.is_symlink())
                self.assertFalse((work / 'root/@' / name).exists())
                self.assertNotIn(name.encode(), tree.archive)
        self.assertEqual(len(ids), 2)

    def test_invalid_before_staging(self):
        for extra in ({'/bin': media.linux_control.Link('usr/bin'), '/bin/x': b'x'},
                      {'/bin': media.linux_control.Link('../../outside')},
                      {'/not-home': b'x'}, {'/not-log/x': b'x'}, {'/not-selected': b'x'}):
            with self.assertRaises(ValueError):
                media.prepare(self.work, self.files | extra)
            self.assertFalse(list(self.work.iterdir()))

    def test_superblock_and_aliases(self):
        tree = media.prepare(self.work, self.files)
        original = tree.fsid()
        image = tree.partition
        with image.open('r+b') as f:
            f.seek(65536)
            block = bytearray(f.read(4096))
            for offset, value, repair in ((32, bytes(range(16)), False), (32, bytes(range(16)), True),
                                          (64, bytes(8), True), (32, bytes(16), True)):
                changed = block.copy()
                changed[offset:offset+len(value)] = value
                if repair:
                    changed[:4] = media.btrfs_fixture._crc(changed[32:])
                f.seek(65536)
                f.write(changed)
                f.flush()
                if offset == 32 and any(value) and repair:
                    self.assertEqual(tree.fsid(), str(UUID(bytes=value)))
                    self.assertNotEqual(tree.fsid(), original)
                else:
                    with self.assertRaises(ValueError):
                        tree.fsid()
            f.seek(65536)
            f.write(block)
        alias = self.work / 'alias'
        alias.hardlink_to(image)
        with self.assertRaises(ValueError):
            tree.fsid()
        image.unlink()
        image.symlink_to(alias.name)
        with self.assertRaises(ValueError):
            tree.fsid()
