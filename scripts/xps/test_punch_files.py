"""Offline receipt and scratch contracts. No guest programs are executed."""
from dataclasses import dataclass
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import Mock, call, patch


SEED = bytes(range(32))
# Each character describes one logical 4 KiB page. U is allocated but unwritten.
PAGES = {
    '/s-all': '00000000', '/s-end': 'DDDD0000', '/s-head': '00DDDDDD',
    '/s-keep': 'DUUDDDDD', '/s-mid': 'DD00DDDD',
}
DONE = b'FORM CONTROL DONE\n'
ALLOC = b''.join(f'GAP /mnt{name} 32768 {8 * (8 - pages.count("0"))}\n'.encode()
                 for name, pages in PAGES.items()) + DONE
READ = b'''FORM SPARSE
c35020473aed1b4642cd726cad727b63fff2824ad68cedd7ffb73c7cbd890479  /s-all
09345fe90b1451b0bb4e11a5e6d1e03d1551cbb4b906a824c8150b1ca68f1d43  /s-end
53c112544c3e649c203ec83d82857e6017b104ee158a0ea2da4d495e7cbf5382  /s-head
d38951f3e5107c228948815f0ecadc7212c67d354d0e90532f9aae53c928db89  /s-keep
9ac35c0d2533e94124d548af58bb3c16150b40a4a4cca73f61407ccb1d6995a5  /s-mid
''' + DONE


def subject(package):
    prefix = '_offline_punch.' if package else ''
    with patch.dict(sys.modules):
        if package:
            pkg = ModuleType(prefix[:-1])
            pkg.__path__ = []
            sys.modules[pkg.__name__] = pkg
        for name in ('arch_userspace', 'linux_control', 'root_media', 'sparse_root'):
            sys.modules[prefix + name] = ModuleType(prefix + name)
        for name in ('chunk_linux', 'punch_files'):
            spec = spec_from_file_location(prefix + name, Path(__file__).with_name(name + '.py'))
            mod = module_from_spec(spec)
            sys.modules[spec.name] = mod
            spec.loader.exec_module(mod)
            if name == 'chunk_linux':
                mod._populate = Mock(return_value=ALLOC)
        return mod


@dataclass(frozen=True)
class Tree:
    partition: Path
    length: int
    digest: str
    archive: bytes = b''


class ScriptTests(unittest.TestCase):
    package = False

    def setUp(self):
        self.p = subject(self.package)
        self.source = self.p._files(SEED)
        self.logical = self.p._logical(self.source)

    def test_pages(self):
        self.assertEqual(self.source.keys(), PAGES.keys())
        self.assertEqual(self.logical.keys(), PAGES.keys())
        for name, pages in PAGES.items():
            data = sha256(SEED + name.encode()).hexdigest().encode() * 64
            self.assertEqual(self.source[name], data * 8)
            self.assertEqual(self.logical[name], b''.join(
                data if page == 'D' else bytes(4096) for page in pages))
            for invalid in (data * 7, data * 9, b'\0' + data[1:] + data * 7):
                with self.assertRaises(ValueError):
                    self.p._logical({**self.source, name: invalid})
            for i in range(8):
                changed = bytearray(self.logical[name])
                changed[4096 * i] ^= 1
                with self.assertRaises(ValueError):
                    self.p.receipt(READ, {**self.logical, name: changed})

    def test_transcripts(self):
        for transcript, check in ((ALLOC, self.p._populated),
                                  (READ, lambda out: self.p.receipt(out, self.logical))):
            check(transcript)
            check(b'boot\r\n' + transcript.replace(b'\n', b'\r\n'))
            lines = transcript.splitlines(True)
            for i, line in enumerate(lines):
                for replacement in (b'', line * 2, line[:-2] + b'\n', b'extra\n' + line):
                    if not i and replacement.startswith(b'extra'):
                        continue  # boot chatter before the marker is permitted
                    with self.subTest(line=line, replacement=replacement), self.assertRaises(ValueError):
                        check(b''.join(lines[:i] + [replacement] + lines[i+1:]))
            for bad in (transcript[:-1], transcript + b'extra\n', b'x' + transcript,
                        transcript * 2, DONE + transcript):
                with self.assertRaises(ValueError):
                    check(bad)
        with self.assertRaises(ValueError):
            self.p._populated(b'GAP /mnt/other 32768 0\n' + ALLOC)
        with self.assertRaises(ValueError):
            self.p.receipt(READ, self.p._logical(self.p._files(SEED[::-1])))

    def test_read_prefix(self):
        rows = READ.splitlines(True)[1:-1]
        digest = b'a' * 64
        chatter = (b'[    0.000000] Linux version 6.12.0\r\n'
                   b'[    0.123456] digest: ' + digest + b'\r\n'
                   + digest + b'  /boot/vmlinuz-linux\r\n'
                   b'[    1.000000] Run /sbin/init as init process\r\n')
        self.p.receipt(chatter + READ.replace(b'\n', b'\r\n'), self.logical)
        stale = self.p._logical(self.p._files(SEED[::-1]))
        for name, row in zip(PAGES, rows, strict=True):
            old = sha256(stale[name]).hexdigest().encode() + b'  ' + name.encode()
            for prefix in (row, row * 2, row[:-1] + b'.old\n', old + b'\r\n',
                           b'[    0.100000] ' + digest + b' *' + name.encode() + b'\n'):
                with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                    self.p.receipt(chatter + prefix + chatter + READ, self.logical)
        with self.assertRaises(ValueError):
            self.p.receipt(b''.join(reversed(rows)) + READ, self.logical)

    def scratch(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.parent = Path(tmp.name).absolute()
        self.work = self.parent / 'punch'
        self.image = self.work / 'root.btrfs'
        p = self.p
        p.secrets = SimpleNamespace(token_bytes=Mock(return_value=SEED))
        p.arch_userspace.sparse_files = dict
        p.arch_userspace.allocation_files = dict
        p.linux_control.Link = str
        p.linux_control.newc = Mock(return_value=b'inert')
        p.root_media.volume = SimpleNamespace(_directory=lambda path: path)
        p.root_media.expected = Mock(return_value=b'archive')
        p.root_media.prepare = Mock(side_effect=self.prepare)
        chunk = p.chunk_linux
        chunk._private = Mock(wraps=chunk._private)
        # Only identity is real. The compact length and allocation limits are arguments.
        chunk._check = Mock(side_effect=lambda path, size, limit: self.image.lstat())
        chunk._populate.side_effect = self.populate

    def prepare(self, work, files):
        self.assertEqual(work, self.work)
        self.assertEqual(work.stat().st_mode & 0o777, 0o700)
        self.assertEqual({k: files[k] for k in PAGES}, self.source)
        self.assertEqual(files['/sbin/init'], self.p._READ)
        self.image.write_bytes(b'before')
        return Tree(self.image, 256 << 20, sha256(b'before').hexdigest())

    def populate(self, work):
        self.assertEqual(work, self.work)
        self.assertEqual((work / 'init').read_bytes(), b'inert')
        self.image.write_bytes(b'after')
        return ALLOC

    def test_create(self):
        self.scratch()
        tree, files = self.p.create(self.parent)
        self.assertEqual(tree, Tree(self.image, 256 << 20, sha256(b'after').hexdigest(), b'archive'))
        self.assertEqual({k: files[k] for k in PAGES}, self.logical)
        self.p.receipt(READ, files)
        self.p.root_media.expected.assert_called_once_with(files)
        self.p.secrets.token_bytes.assert_called_once_with(32)
        chunk = self.p.chunk_linux
        self.assertEqual(chunk._private.call_args_list, [call(self.parent)] + [call(self.work)] * 4)
        self.assertEqual(chunk._check.call_args_list,
                         [call(self.image, 256 << 20, n) for n in (96, 128, 128, 128)])

    def test_exclusive_work(self):
        self.scratch()
        with self.assertRaises(ValueError):
            self.p.create(Path('relative'))
        self.parent.chmod(0o750)
        with self.assertRaises(ValueError):
            self.p.create(self.parent)
        self.parent.chmod(0o700)
        target = self.parent / 'target'
        target.mkdir(mode=0o700)
        self.work.symlink_to(target)
        with self.assertRaises(FileExistsError):
            self.p.create(self.parent)
        self.assertFalse(list(target.iterdir()))
        self.work.unlink()
        self.work.mkdir(mode=0o700)
        with self.assertRaises(FileExistsError):
            self.p.create(self.parent)
        self.p.root_media.prepare.assert_not_called()

    def test_changed_receipt(self):
        self.scratch()
        self.p.chunk_linux._populate.side_effect = lambda w: self.populate(w).replace(b' 64\n', b' 48\n')
        with self.assertRaisesRegex(ValueError, 'receipt'):
            self.p.create(self.parent)
        self.p.root_media.expected.assert_not_called()
        with self.assertRaises(FileExistsError):
            self.p.create(self.parent)

    def test_unchanged(self):
        self.scratch()
        self.p.chunk_linux._populate.side_effect = None
        with self.assertRaisesRegex(ValueError, 'not updated'):
            self.p.create(self.parent)

    def test_replaced_image(self):
        self.scratch()

        def swap(work):
            self.image.rename(work / 'old')
            return self.populate(work)

        self.p.chunk_linux._populate.side_effect = swap
        with self.assertRaisesRegex(ValueError, 'replaced'):
            self.p.create(self.parent)


class PackageTests(ScriptTests):
    package = True


if __name__ == '__main__':
    unittest.main()
