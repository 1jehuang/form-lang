"""Offline link and guest receipt tests. No guest or media tools."""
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
COUNTS = (b'3:660:base/source\n3:660:base/again\n3:660:other/borrowed\n'
          b'2:755:sbin/init\n2:644:plain\n')
OWNERS = b'FORM OWNERS\n' + b'1000:100\n' * 3 + b'0:81\n70000:80000\n1001:1002\n' + b'0:0\n' * 6
MODES = b'FORM MODES\n660\n660\n660\n664\n770\n775\n640\n'
REPORT = b'FORM LINKED\n' + COUNTS + OWNERS + MODES + DONE
CONTENT = b'current'
HASH = sha256(CONTENT).hexdigest().encode()
ROWS = [HASH + b'  ' + path + b'\n' for path in
        (b'/base/source', b'/base/again', b'/other/borrowed', b'/distinct')]
NAME = bytes.fromhex('c3 a9 e2 82 ac f0 9f 8c b1').decode()
ROWS.append(sha256(HASH).hexdigest().encode() + b'  /other/utf8\n')
HEADER = b'FORM ALIASES\n3:660\n3:660\n1:664\n2:755\n2:644\n'
ANSWER = HEADER + b''.join(ROWS) + OWNERS + MODES + DONE


class Receipts(unittest.TestCase):
    def test_frame(self):
        def parse(data):
            return links._frame(data, b'FORM LINKED', COUNTS + OWNERS + MODES)

        self.assertEqual(parse(REPORT), b'')
        self.assertEqual(parse(b'log\r\n' + REPORT.replace(b'\n', b'\r\n')), b'log\n')
        for data in (b'log' + REPORT, REPORT[:-1], REPORT + b'\n', REPORT + REPORT,
                     DONE + REPORT, b'FORM LINKED\n' + REPORT,
                     REPORT.replace(b'\n', b'\r', 1), REPORT.replace(b'plain\n', b'plain')):
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, 'hard-link receipt'):
                parse(data)

    def test_modes(self):
        rows = MODES.splitlines(keepends=True)
        for i, row in enumerate(rows[1:], 1):
            for replacement in (b'', row * 2, b'600\n'):
                bad = b''.join(rows[:i] + [replacement] + rows[i+1:])
                with self.subTest(i=i, replacement=replacement), self.assertRaises(ValueError):
                    links.receipt(ANSWER.replace(MODES, bad), CONTENT)
                with self.assertRaises(ValueError):
                    links._frame(REPORT.replace(MODES, bad), b'FORM LINKED', COUNTS + OWNERS + MODES)
        for prefix in (MODES, b'FORM MODES\n'):
            with self.assertRaises(ValueError):
                links.receipt(prefix + ANSWER, CONTENT)
            with self.assertRaises(ValueError):
                links._frame(prefix + REPORT, b'FORM LINKED', COUNTS + OWNERS + MODES)
        for bad in (b'', MODES * 2, MODES.replace(b'770\n775', b'775\n770')):
            with self.assertRaises(ValueError):
                links.receipt(ANSWER.replace(MODES, bad), CONTENT)
            with self.assertRaises(ValueError):
                links._frame(REPORT.replace(MODES, bad), b'FORM LINKED', COUNTS + OWNERS + MODES)

    def test_ownership(self):
        for bad in (b'', OWNERS * 2, OWNERS.replace(b'70000:80000', b'4464:14464'),
                    OWNERS.replace(b'1000:100', b'0:0', 1), OWNERS.replace(b'0:81', b'81:0'),
                    OWNERS.replace(b'1001:1002', b'0:0'), OWNERS[:-4] + b'1001:1002\n'):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'hard-link receipt'):
                links.receipt(ANSWER.replace(OWNERS, bad), CONTENT)
        with self.assertRaises(ValueError):
            links.receipt(OWNERS + ANSWER, CONTENT)

    def test_reader(self):
        for data in (ANSWER, b'log\n' + ANSWER.replace(b'\n', b'\r\n')):
            self.assertIsNone(links.receipt(data, CONTENT))
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.receipt(ANSWER, b'previous')
        for data in (ANSWER[:-1], ANSWER + ANSWER, ANSWER.replace(b'1:664', b'3:660'),
                     ANSWER.replace(HASH, b'0' * 64, 1), ANSWER.replace(ROWS[1], ROWS[0]),
                     ANSWER.replace(ROWS[0] + ROWS[1], ROWS[1] + ROWS[0]),
                     ANSWER.replace(ROWS[3], b''), ANSWER.replace(DONE, ROWS[3] + DONE),
                     ANSWER.replace(ROWS[-1][:64], HASH), ANSWER.replace(b'/other/utf8', b'/other/bad'),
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


class GuestTarget(unittest.TestCase):
    def test_exact_member(self):
        files = {'/sbin/init': b'#!/bin/sh', '/base/' + NAME: b'data'}
        target = '../base/' + NAME
        archive = links.root_media.expected(files, guest_links=(('/other/utf8', target),))
        self.assertNotIn('/other/utf8', files)
        payload = b'../base/' + bytes.fromhex('c3 a9 e2 82 ac f0 9f 8c b1')
        self.assertEqual(archive.count(payload), 1)
        name = b'other/utf8\0'
        start = archive.index(name) - 110
        self.assertEqual(archive[start:start+6], b'070701')
        self.assertEqual(int(archive[start+14:start+22], 16), 0o120777)
        self.assertEqual(int(archive[start+54:start+62], 16), len(payload))
        data = (start + 110 + len(name) + 3) & -4
        self.assertEqual(archive[data:data+len(payload)], payload)
        link = links.linux_control.ObservedLink(target)
        for fn in (lambda: links.linux_control.Link(target),
                   lambda: links.linux_control._entry(link),
                   lambda: links.linux_control.newc({'/other/utf8': link}),
                   lambda: links.root_media.expected({**files, '/other/utf8': link})):
            with self.assertRaises(ValueError):
                fn()

    def test_invalid_observations(self):
        files = {'/sbin/init': b'#!/bin/sh'}

        def observe(*pairs):
            return links.root_media.expected(files, guest_links=pairs)

        self.assertIn(b'x' * 4091 + NAME[-1].encode(), observe(('/alias', 'x' * 4091 + NAME[-1])))
        for target in ('', b'x', '\0', 'ok\x1f', 'a\x7f', '\x80', '\x9f', '\ud800',
                       'x' * 4092 + NAME[-1]):
            with self.subTest(target=repr(target)[:12]), self.assertRaises(ValueError):
                observe(('/alias', target))
        for pairs in ((('/sbin/init', 'x'),), (('/init', 'x'),), (('/sbin', 'x'),),
                      (('/alias', 'x'), ('/alias', 'y')), (('/alias',),), (('bad', 'x'),)):
            with self.subTest(pairs=pairs), self.assertRaises(ValueError):
                observe(*pairs)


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
        self.oracle = links.root_media.expected
        self.expected = stub(links.root_media, 'expected', wraps=self.oracle)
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
        self.assertEqual(content, sha256(b'x' * 32).hexdigest().encode() * 1024)
        self.assertEqual(self.initial['/sbin/init'], links._READ)
        self.assertEqual(self.newc.call_args.args[0]['/init'], links._WRITE)
        for path in ('/base/source', '/distinct'):
            self.assertEqual(self.initial[path], links.linux_control.Mode(content, 0o640))
        groups = (('/base/source', '/base/again', '/other/borrowed'),
                  ('/sbin/init', '/sbin/first'), ('/plain', '/other/empty'))
        final = {**self.initial, '/base/source': content, '/distinct': content}
        for source, *aliases in groups:
            for alias in aliases:
                self.assertNotIn(alias, self.initial)
                final[alias] = final[source]
        self.assertNotIn('/other/utf8', self.initial)
        self.assertEqual(self.initial['/base/' + NAME], links.linux_control.Mode(sha256(content).hexdigest().encode(), 0o640))
        owners = (('/base/source', 1000, 100), ('/base/again', 1000, 100),
                  ('/other/borrowed', 1000, 100), ('/other', 0, 81),
                  ('/distinct', 70000, 80000), ('/other/utf8', 1001, 1002))
        self.assertIsNone(self.initial['/base'])
        self.assertIsNone(self.initial['/other'])
        modes = tuple((p, 0o660) for p in groups[0]) + (
            ('/distinct', 0o664), ('/base', 0o770), ('/other', 0o775))
        self.expected.assert_called_once_with(final, groups=groups, owners=owners,
                                              observed_modes=modes,
                                              guest_links=(('/other/utf8', '../base/' + NAME),))
        archive = self.oracle(final, groups=groups, owners=owners, observed_modes=modes,
                              guest_links=(('/other/utf8', '../base/' + NAME),))
        self.assertEqual(tree, Tree(self.image, sha256(b'new').hexdigest(), archive=archive))
        for path, mode in (*modes, ('/base/' + NAME, 0o640), ('/sbin/init', 0o755),
                           ('/sbin/first', 0o755), ('/plain', 0o644), ('/other/empty', 0o644),
                           ('/other/utf8', 0o777)):
            start = tree.archive.index(path[1:].encode() + b'\0') - 110
            self.assertEqual(tree.archive[start:start+6], b'070701')
            kind = 0o040000 if path in ('/base', '/other') else 0o100000
            if path == '/other/utf8':
                kind = 0o120000
            self.assertEqual(int(tree.archive[start+14:start+22], 16), kind | mode, path)
        self.populate.assert_called_once_with(self.work)

    def test_guest_scripts(self):
        self.assertNotIn(b'chmod', links._READ)
        self.assertIn(b'/usr/bin/chown -h 1001:1002 other/utf8\n'
                      b'/usr/bin/chmod 0660 base/source\n/usr/bin/chmod 0664 distinct\n'
                      b'/usr/bin/chmod 0770 base\n/usr/bin/chmod 0775 other\n', links._WRITE)
        octets = ''.join('\\%03o' % byte for byte in NAME.encode())
        for script, root in ((links._WRITE, ''), (links._READ, '/')):
            self.assertIn(b"stat -c '%u:%g'", script)
            self.assertIn(b"stat -L -c '%u:%g' other/utf8", script)
            self.assertIn(b"stat -c '%a' base/source base/again other/borrowed distinct base other "
                          b'"base/$name"', script)
            self.assertIn(b'"$owners" "$follow" "$modes"', script)
            text = script.decode('ascii')
            self.assertIn("name=$(printf '%s')" % octets, text)
            self.assertIn(f'test -L {root}other/utf8', text)
            self.assertIn(f'test {root}other/utf8 -ef "{root}base/$name"', text)
        self.assertIn(b'/usr/bin/ln -s "../base/$name" other/utf8', links._WRITE)
        self.assertIn(b'/distinct /other/utf8)', links._READ)

    def test_preexisting_guest_link(self):
        self.files['/other/utf8'] = b'planted'
        with self.assertRaisesRegex(ValueError, 'pre-existing guest link'):
            links.create(self.parent)
        links.root_media.prepare.assert_not_called()
        self.populate.assert_not_called()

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

    def test_wrong_writer_mode(self):
        self.report = REPORT.replace(b'770', b'755')
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.create(self.parent)

    def test_wrong_writer_owner(self):
        self.report = REPORT.replace(b'1001:1002', b'0:0')
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.create(self.parent)

    def test_bad_writer_report(self):
        self.report = REPORT.replace(b'2:755', b'1:755')
        with self.assertRaisesRegex(ValueError, 'hard-link receipt'):
            links.create(self.parent)


if __name__ == '__main__':
    unittest.main()
