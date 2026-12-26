"""Offline hard-link receipt tests. No guest, archive builder or media tools."""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import linked_files as links
else:
    import linked_files as links


DONE = b'FORM CONTROL DONE\n'
COUNTS = (b'3:640:base/source\n3:640:base/again\n3:640:other/borrowed\n'
          b'2:755:sbin/init\n2:644:plain\n')
REPORT = b'FORM LINKED\n' + COUNTS + DONE
CONTENT = b'current'
HASH = sha256(CONTENT).hexdigest().encode()
ROWS = [HASH + b'  ' + path + b'\n' for path in
        (b'/base/source', b'/base/again', b'/other/borrowed', b'/distinct')]
HEADER = b'FORM ALIASES\n3:640\n3:640\n1:640\n2:755\n2:644\n'
ANSWER = HEADER + b''.join(ROWS) + DONE


class Receipts(unittest.TestCase):
    def test_frame(self):
        def parse(data):
            return links._frame(data, b'FORM LINKED', COUNTS)

        self.assertEqual(parse(REPORT), b'')
        self.assertEqual(parse(b'log\r\n' + REPORT.replace(b'\n', b'\r\n')), b'log\n')
        for data in (b'log' + REPORT, REPORT[:-1], REPORT + b'\n', REPORT + REPORT,
                     DONE + REPORT, b'FORM LINKED\n' + REPORT,
                     REPORT.replace(b'\n', b'\r', 1), REPORT.replace(b'plain\n', b'plain')):
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, 'hard-link receipt'):
                parse(data)

    def test_reader(self):
        for data in (ANSWER, b'log\n' + ANSWER.replace(b'\n', b'\r\n')):
            self.assertIsNone(links.receipt(data, CONTENT))
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.receipt(ANSWER, b'previous')
        for data in (ANSWER[:-1], ANSWER + ANSWER, ANSWER.replace(b'1:640', b'3:640'),
                     ANSWER.replace(HASH, b'0' * 64, 1), ANSWER.replace(ROWS[1], ROWS[0]),
                     ANSWER.replace(ROWS[0] + ROWS[1], ROWS[1] + ROWS[0]),
                     ANSWER.replace(ROWS[-1], b''), ANSWER.replace(DONE, ROWS[-1] + DONE)):
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, 'hard-link receipt'):
                links.receipt(data, CONTENT)
        for prefix in (*ROWS, b'A' * 64 + b'\t*/distinct\r\n'):
            with self.subTest(prefix=prefix), self.assertRaisesRegex(ValueError, 'duplicate hard-link evidence'):
                links.receipt(prefix + ANSWER, CONTENT)


@dataclass
class Tree:
    partition: Path
    digest: str
    length: int = 256 << 20  # Metadata only. The stand-in is three bytes.
    archive: bytes = b''


class Producer(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.parent = Path(tmp.name)
        self.work = self.parent / 'links'
        self.image = self.work / 'root.btrfs'
        self.files = {}
        self.report = REPORT
        self.after = b'new'

        def stub(module, name, **kwargs):
            mock = patch.object(module, name, **kwargs)
            self.addCleanup(mock.stop)
            return mock.start()

        stub(links.arch_userspace, 'link_files', return_value=self.files)
        stub(links.arch_userspace, 'link_tools', return_value={})
        stub(links.secrets, 'token_bytes', return_value=b'x' * 32)
        stub(links.root_media, 'prepare', side_effect=self.prepare)
        self.expected = stub(links.root_media, 'expected', return_value=b'archive')
        self.newc = stub(links.linux_control, 'newc', return_value=b'inert')
        stub(links.chunk_linux, '_private', side_effect=lambda path: path.stat())
        stub(links.chunk_linux, '_check', side_effect=lambda path, size, limit: path.stat())
        self.populate = stub(links.chunk_linux, '_populate', side_effect=self.populate_root)

    def prepare(self, work, files):
        self.assertEqual(work, self.work)
        self.initial = files.copy()
        self.image.write_bytes(b'old')
        return Tree(self.image, sha256(b'old').hexdigest())

    def populate_root(self, work):
        self.assertEqual((work / 'init').read_bytes(), b'inert')
        self.image.write_bytes(self.after)
        return self.report

    def test_create(self):
        self.report = REPORT.replace(b'\n', b'\r\n')
        tree, content = links.create(self.parent)
        self.assertEqual(tree, Tree(self.image, sha256(b'new').hexdigest(), archive=b'archive'))
        self.assertEqual(content, sha256(b'x' * 32).hexdigest().encode() * 1024)
        self.assertEqual(self.initial['/sbin/init'], links._READ)
        self.assertEqual(self.newc.call_args.args[0]['/init'], links._WRITE)
        for path in ('/base/source', '/distinct'):
            self.assertEqual(self.initial[path], links.linux_control.Mode(content, 0o640))
        groups = (('/base/source', '/base/again', '/other/borrowed'),
                  ('/sbin/init', '/sbin/first'), ('/plain', '/other/empty'))
        final = self.initial.copy()
        for source, *aliases in groups:
            for alias in aliases:
                self.assertNotIn(alias, self.initial)
                final[alias] = final[source]
        self.expected.assert_called_once_with(final, groups=groups)
        self.populate.assert_called_once_with(self.work)

    def test_preexisting_answer(self):
        self.files['/other/borrowed'] = b'planted'
        with self.assertRaisesRegex(ValueError, 'pre-existing hard link'):
            links.create(self.parent)
        self.populate.assert_not_called()

    def test_replaced_inode(self):
        def replace_image(work):
            self.populate_root(work)
            other = work / 'replacement'
            other.write_bytes(self.after)
            other.replace(self.image)
            return REPORT

        self.populate.side_effect = replace_image
        with self.assertRaisesRegex(ValueError, 'replaced test root'):
            links.create(self.parent)

    def test_unchanged(self):
        self.after = b'old'
        with self.assertRaisesRegex(ValueError, 'unchanged link root'):
            links.create(self.parent)

    def test_bad_writer_report(self):
        self.report = REPORT.replace(b'2:755', b'1:755')
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.create(self.parent)


if __name__ == '__main__':
    unittest.main()
