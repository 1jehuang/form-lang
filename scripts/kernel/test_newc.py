"""Scoped Linux x86-64 tests. Only the synthetic IO driver is unverified."""
from hashlib import sha256
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import unittest

K = Path(__file__).resolve().parent
FORM = K.parents[1] / 'form'


def entry(name, data=b'', mode=0o100755, links=1, major=0, minor=0):
    name += b'\0'
    fields = (1, mode, 0, 0, links, 0, len(data), 0, 0, major, minor, len(name), 0)
    head = b'070701' + b''.join(b'%08X' % i for i in fields) + name
    return head + bytes(-len(head) % 4) + data + bytes(-len(data) % 4)


INIT = entry(b'./init', b'abc', mode=0o100755)
END = entry(b'TRAILER!!!', mode=0)


class Newc(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.d = Path(tmp.name)
        profile = (K / 'Architecture.form').read_bytes()
        if not profile.startswith(b'architecture 2\nmodule Entry '):
            raise AssertionError('expected v2 kernel profile')
        modules = re.findall(r'^module (\w+) ', profile.decode(), re.M)
        request, = re.findall(r'^string modules "(2:[0-9a-f]{64} .+)"$',
                              (K / 'Build.form').read_text(), re.M)
        expected = '2:' + sha256(profile).hexdigest() + ' ' + ' '.join(modules)
        if request != expected:
            raise AssertionError('builder and production profile differ')
        subprocess.run([FORM, '--assembly-set', '--architecture', request,
                        K / 'Entry.form', cls.d], cwd=K, check=True, stdout=subprocess.DEVNULL)
        if {p.stem for p in cls.d.glob('*.s')} != set(modules):
            raise AssertionError('incomplete kernel assembly set')
        subprocess.run([FORM, '--unverified', '--assembly', K / 'NewcFixture.form',
                        cls.d / 'NewcFixture.s'], check=True, stdout=subprocess.DEVNULL)
        objects = []
        for stem in ('Archive', 'NewcName', 'Names', 'ApiMount', 'GroupIndex', 'GroupMake', 'GroupPid',
                     'Identity', 'ProcBoot', 'Ramdisk', 'TtyNodes', 'NewcFixture'):
            asm = cls.d / (stem + '.s')
            objects.append(asm.with_suffix('.o'))
            subprocess.run(['as', '-o', objects[-1], asm], check=True)
        cls.exe = cls.d / 'fixture'
        subprocess.run(['ld', '-o', cls.exe, *objects], check=True)

    def translate(self, raw, expected=0, *, direct=False):
        command = [self.exe, 'direct'] if direct else [self.exe]
        result = subprocess.run(command, input=raw, capture_output=True, timeout=5)
        self.assertEqual(result.returncode, expected)
        return result.stdout

    def test_direct_root(self):
        root = entry(b'sbin/init', b'systemd')
        self.translate(root + END, 1)
        self.translate(INIT + END, 1, direct=True)
        for other in (entry(b'sbin/inity'), entry(b'bin/init'), entry(b'sbin/init', mode=0o100644)):
            self.translate(other + END, 1, direct=True)
        for archive in (root + END, INIT + root + END, root + INIT + END):
            output = self.translate(archive, direct=True)
            argv, env = struct.unpack_from('<QQ', output, 64)
            self.assertEqual(output[argv:argv+11], b'/sbin/init\0')
            self.assertEqual(output[env:env+19], b'PATH=/bin:/usr/bin\0')
        output = self.translate(root + INIT + END)
        argv, = struct.unpack_from('<Q', output, 64)
        self.assertEqual(output[argv:argv+6], b'/init\0')

    def test_merged_usr(self):
        # The image index still contains exactly the physical symlink and
        # regular entries. The fixture separately checks the live argv[0].
        link = entry(b'sbin', b'usr/bin', mode=0o120777)
        target = entry(b'usr/bin/init', b'../lib/systemd/systemd', mode=0o120777)
        target += entry(b'usr/lib/systemd/systemd', b'ELF')
        for raw in (link + target, target + link, INIT + link + target):
            result = self.translate(raw + END, direct=True)
            self.assertNotIn(b'/sbin/init\0', result)
        self.translate(link + target + END, 1)
        for wrong in (entry(b'sbin', b'usr/bin'), entry(b'sbin', mode=0o40755),
                      entry(b'sbin0', b'usr/bin', mode=0o120777)):
            self.translate(wrong + target + END, 1, direct=True)

    def test_device_modes(self):
        # Even a permissive marker cannot relax the raw console's 0600.
        # The fixture checks each resulting vnode (including null's 0666).
        self.translate(INIT + entry(b'dev/console', mode=0o20666, major=5, minor=1)
                       + entry(b'dev/null', mode=0o20000, major=1, minor=3) + END)

    def test_abi(self):
        raw = (entry(b'.', mode=0o40755, links=2) + entry(b'dev', mode=0o40755)
               + entry(b'dev/console', mode=0o20600, major=5, minor=1)
               + entry(b'./dev/null', mode=0o20600, major=1, minor=3)
               + INIT + entry(b'bin/x', b'\0\xff') + entry(b'empty') + END + bytes(512))
        image = self.translate(raw)
        self.assertEqual(struct.unpack_from('<8s7Q', image),
                         (b'FORMABI1', len(image), 3, 1, 1, 3000, 0, 0))
        argv, env = struct.unpack_from('<QQ', image, 64)
        self.assertEqual(image[argv:argv+6], b'/init\0')
        self.assertEqual(image[env:env+19], b'PATH=/bin:/usr/bin\0')
        for i, (name, data) in enumerate([(b'/init', b'abc'), (b'/bin/x', b'\0\xff'), (b'/empty', b'')]):
            path, off, size, flags = struct.unpack_from('<4Q', image, 80 + 32*i)
            self.assertEqual(image[path:path+len(name)+1], name + b'\0')
            self.assertEqual((size, flags, image[off:off+size]), (len(data), 0, data))

    def test_dispatch(self):
        image = self.translate(INIT + END)
        for tag in (b'FORMABI1', b'FORMABI2', b'FORMABIR'):
            packet = tag + image[8:]
            self.assertEqual(self.translate(packet), packet)
            self.translate(packet[:-1], 1)
        self.translate(b'FORMABI3' + image[8:], 1)
        multi = self.translate(INIT + entry(b'x') + END)
        for tag in (b'FORMABI2', b'FORMABIR'):
            self.translate(tag + multi[8:], 1)

    def test_links(self):
        for target in (b'x', b'./x', b'/x', b'a' * 4095):
            image = self.translate(entry(b'init', target, mode=0o120000) + entry(b'x', b'abc') + END)
            path, off, size, flags = struct.unpack_from('<4Q', image, 80)
            self.assertEqual(image[path:path+6], b'/init\0')
            self.assertEqual((size, flags), (len(target), 0))
            self.assertEqual(image[off:off+size+1], target + b'\0')
        for target in (b'', b'a' * 4096, b'\0a', b'a\0b', b'a\0'):
            self.translate(INIT + entry(b'l', target, mode=0o120777) + END, 1)
        for count in (0, 2):
            self.translate(INIT + entry(b'l', b'x', mode=0o120777, links=count) + END, 1)
        link = entry(b'l', b'../x', mode=0o120777)
        for other in (entry(b'./l'), entry(b'l/x')):
            self.translate(INIT + link + other + END, 1)
            self.translate(INIT + other + link + END, 1)

    def test_rejected(self):
        for extra in (entry(b'init'), entry(b'./init', mode=0o40755), entry(b'x', links=2),
                      entry(b'x', mode=0o120777), entry(b'dev/null', mode=0o20600, major=1, minor=5),
                      entry(b'x', b'y', mode=0o40755), entry(b'x', mode=0o10644)):
            self.translate(INIT + extra + END, 1)
        for path in (b'', b'./', b'/x', b'x//y', b'../x', b'x/..', b'x/.', b'x/', b'a\0b'):
            self.translate(INIT + entry(path) + END, 1)
        for raw in (b'', END, INIT, INIT + END[:-1], INIT + END + b'\0!', INIT + END * 2,
                    INIT[:-1] + b'!' + END, INIT[:117] + b'!' + INIT[118:] + END):
            self.translate(raw, 1)
        for offset, patch in ((5, b'2'), (6, b'G'), (54, b'FFFFFFFF'), (94, b'FFFFFFFF'), (109, b'1')):
            self.translate(INIT[:offset] + patch + INIT[offset+len(patch):] + END, 1)

    def test_namespace(self):
        tree = (entry(b'./bin/x', b'x', mode=0o100640) + entry(b'bin', mode=0o40710)
                + entry(b'var/empty', mode=0o40700) + entry(b'z', mode=0o100000))
        self.translate(INIT + tree + END)
        # Explicit directory before its child must retain the requested mode.
        self.translate(INIT + entry(b'opt', mode=0o40710) + entry(b'opt/x') + END)
        for a, b in ((b'a', b'a/b'), (b'a/b', b'a'), (b'./a', b'a')):
            self.translate(INIT + entry(a) + entry(b) + END, 1)
        self.translate(INIT + entry(b'a') + entry(b'a/b', mode=0o40700) + END, 1)
        self.translate(entry(b'init', b'abc', mode=0o100644) + END, 1)
        self.translate(INIT + entry(b'a' * 4095) + END, 1)
        self.translate(INIT + entry(b'a' * 4094) + END)

    def test_direct_flags(self):
        raw = self.translate(INIT + END)
        self.assertEqual(self.translate(raw), raw)
        for bit in range(64):
            self.translate(raw[:104] + struct.pack('<Q', 1 << bit) + raw[112:], 1)

    def test_padding_counts_bytes(self):
        # Place nonzero header and body bytes immediately after every pad size.
        for n in range(4):
            x = entry(b'x' * (n + 1), b'X' * (n + 1))
            self.translate(INIT + x + entry(b'z', b'Z') + END + bytes(17))
        for i in (0, 1, 3, 7, 8, 15, 16):
            self.translate(INIT + END + bytes(i) + b'!' + bytes(16 - i), 1)

    def test_limit(self):
        records = INIT + b''.join(entry(str(i).encode()) for i in range(8191))
        self.translate(records + END)
        self.translate(records + entry(b'overflow') + END, 1)

    def test_repinned_mutants(self):
        # Refresh only the private source pin. The independent flow must reject.
        source = (K / 'Archive.form').read_text()
        profile = (K / 'Architecture.form').read_text()
        for peer in K.glob('*.form'):
            (self.d / peer.name).write_bytes(peer.read_bytes())
        for old, new, cut in [('x < 110', 'x < 109', 'record'), ('newcClear next x', 'newcClear next 0', 'record'),
                              ('x != 2 goto record', 'x != 1 goto record', ''),
                              ('0x696e692f6e696273', '0x696e692f6e696272', 'indexName'),
                              ('if kind != 40960 goto publish', 'if kind == 40960 goto publish', 'indexName'),
                              ('x != 0x6e696273 goto publish', 'x != 0x6e696272 goto publish', 'indexName'),
                              ('store32 name 0x7469 8', 'store32 name 0x7469 7', None),
                              ('x != 0x6e goto ready', 'x != 0x6f goto ready', None),
                              ('rdLink data len out', 'rdLink data len path', 'indexName'),
                              ('kind == 40960 goto admitted', 'kind == 32768 goto admitted', 'indexName'),
                              ('rdLink data len', 'rdLink data 1', 'indexName'),
                              ('entries == 8192', 'entries == 8193', 'ordinary'),
                              ('kind != 8192', 'kind != 40960', 'indexName'),
                              ('x = x & 73', 'x = x & 511', 'indexName'),
                              ('magic == 0x324942414d524f46 goto validate', 'magic == 0x314942414d524f46 goto validate', None),
                              ('magic == 0x524942414d524f46 goto ready', 'magic == 0x314942414d524f46 goto ready', None)]:
            self.assertEqual(source[source.index('proc newcBoot '):].count(old), 1)
            path = self.d / 'Archive.form'
            prefix, tail = source.split('proc newcBoot ')
            path.write_text(prefix + 'proc newcBoot ' + tail.replace(old, new))
            frame = self.d / 'Architecture.form'
            frame.write_text(profile)
            r = subprocess.run([FORM, '--check', path], text=True, capture_output=True)
            self.assertNotEqual(r.returncode, 0)
            digest = re.search(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                               r.stderr + r.stdout)
            self.assertIsNotNone(digest, r.stderr + r.stdout)
            frame.write_text(re.sub(r'module Archive [a-f0-9]{64}', 'module Archive ' + digest[1], profile))
            r = subprocess.run([FORM, '--check', path], text=True, capture_output=True)
            self.assertNotEqual(r.returncode, 0)
            law = 'ArchFlow_newcBoot_' + cut if cut else 'ArchFlow_imageBoot'
            if cut == '': law = 'ArchFlow_newcBoot'
            self.assertIn(law + ' failed', r.stderr + r.stdout)


if __name__ == '__main__':
    unittest.main()
