"""Scoped Linux x86-64 tests. Only the synthetic IO driver is unverified."""
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from .guest_admission import admit
else:
    from guest_admission import admit

K = Path(__file__).resolve().parent
FORM = K.parents[1] / 'form'


def entry(name, data=b'', mode=0o100755, links=1, major=0, minor=0, *, ino=1, dev=(0, 0), uid=0, gid=0):
    name += b'\0'
    fields = (ino, mode, uid, gid, links, 0, len(data), *dev, major, minor, len(name), 0)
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
        _, assembly = admit(K, FORM)
        for name, data in assembly:
            (cls.d / name).write_bytes(data)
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

    def test_archive_ownership(self):
        # Both boot paths see identical records. Only direct imports IDs.
        roots = INIT + entry(b'sbin/init', b'systemd', ino=2)
        tree = (entry(b'owned', mode=0o40755, ino=3, gid=41)
                + entry(b'owned/file', b'x', ino=4, uid=0xfffffffe)
                + entry(b'owned/link', b'file', mode=0o120777, ino=5,
                        uid=0x80000001, gid=0xfffffffe))
        for direct in (False, True):
            self.translate(roots + tree + END, direct=direct)

        def member(name, data=b'', uid=0x80000002, gid=71, dev=(3, 4)):
            return entry(name, data, links=2, ino=17, dev=dev, uid=uid, gid=gid)

        # Interleave two device tuples sharing an inode and probe index.
        b = member(b'beta', b'B', 0, 0xfffffffe, (4, 3))
        y = member(b'yankee', b'', 0, 0xfffffffe, (4, 3))
        for first, last in ((b'alpha', b'zeta'), (b'zeta', b'alpha')):
            for left, right in ((b'A', b''), (b'', b'A')):
                a, z = member(first, left), member(last, right)
                self.translate(roots + a + b + tree + z + y + END, direct=True)
                self.translate(roots + a + z + END, 1)
        for uid, gid in ((0x80000003, 71), (0x80000002, 72)):
            self.translate(roots + member(b'alpha', b'A')
                           + member(b'zeta', uid=uid, gid=gid) + END, 1, direct=True)

    def test_owner_boundaries(self):
        roots = INIT + entry(b'sbin/init', b'systemd', ino=2)
        for invalid in (entry(b'owned', uid=0xffffffff), entry(b'owned', gid=0xffffffff),
                        entry(b'dev/null', mode=0o20666, major=1, minor=3, uid=7)):
            self.translate(roots + invalid + END, 1, direct=True)
        # The final legal name has a nonzero group and no UID. Its cell must
        # be distinct from both the first name and the group consensus table.
        padding = b''.join(entry(str(i).encode()) for i in range(8192 - 3))
        last = entry(b'owned', mode=0o40755, ino=3, gid=41)
        self.translate(roots + padding + last + END, direct=True)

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

    def test_inode_groups(self):
        def member(name, data=b'', links=2, mode=0o100755, dev=(3, 4), ino=17):
            return entry(name, data, mode, links, ino=ino, dev=dev)

        for first, last in ((b'abc', b''), (b'', b'abc')):
            image = self.translate(member(b'init', first) + member(b'x', last) + END)
            argv, = struct.unpack_from('<Q', image, 64)
            self.assertEqual(image[argv:argv+6], b'/init\0')
            for i, name in enumerate((b'/init\0', b'/x\0')):
                path, off, size, flags = struct.unpack_from('<4Q', image, 80 + 32*i)
                self.assertEqual(image[path:path+len(name)], name)
                self.assertEqual((image[off:off+size], flags), (b'abc', 0))

        a, b = member(b'a'), member(b'b')
        self.translate(INIT + a + b + END)
        # Same probe index, different device. Neither group may absorb the other.
        self.translate(INIT + a + member(b'c', dev=(4, 3)) + b
                       + member(b'd', dev=(4, 3)) + END)
        for bad in (a + b + member(b'c'), a + member(b'b', links=3),
                    a + member(b'b', mode=0o100644), member(b'a', links=0),
                    member(b'a', b'x') + member(b'b', b'x'),
                    a + member(b'b', ino=18), a + member(b'b', dev=(3, 5)),
                    a + member(b'b', dev=(4, 4))):
            self.translate(INIT + bad + END, 1)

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

    def test_repinned_groups(self):
        cases = (
            ('Archive', 'if len != 2 goto otherOwner', 'if len != 1 goto otherOwner',
             'ArchFlow_newcBoot_publish', 'NewcFlow', 'eq src (lit 0x2) disk ram',
             'eq src (lit 0x1) disk ram', 'NcOtherChecked'),
            ('Archive', 'store64 x ok 0x140070', 'store64 x ok 0x140068',
             'ArchFlow_newcBoot_publish', 'NewcFlow', 'store dst (lit 0x140070) ids ok',
             'store dst (lit 0x140068) ids ok', 'NcSaveChecked'),
            ('NewcName', 'x = load64 owner 0x180000', 'x = load64 owner 0x180008',
             'ArchFlow_acJoin_probe', 'InodeGroupPlan', 'read64 owner (lit 0x180000)',
             'read64 owner (lit 0x180008)', 'GroupOwnerConflictChecked'),
            ('Names', 'if kind <= n goto bad', 'if kind < n goto bad',
             'ArchFlow_fsInit_attached', 'NamesFlow', 'lt floor ino insert fail',
             'lt ino floor fail insert', 'AcFreshChecked'),
            ('Names', 'store64 info ids 48', 'store64 info ids 40',
             'ArchFlow_fsInit_attached', 'NamesFlow', 'store info (lit 0x30) ids next',
             'store info (lit 0x28) ids next', 'AcCellsChecked'),
            ('Stat', 'store64 dst ids 20', 'store64 dst ids 24', 'ArchFlow_stampRead',
             'StatFlow', 'put (lit 0x14) ids times', 'put (lit 0x18) ids times', 'ImportedStatChecked'),
            ('Stat', 'store64 dst ids 28', 'store64 dst ids 32', 'ArchFlow_stampRead',
             'StatFlow', 'put (lit 0x1c) ids times', 'put (lit 0x20) ids times', 'ImportedStatChecked'),
            ('Archive', 'acClose f entries\nif ok != 1', 'acClose f entries\nif ok == 1', 'ArchFlow_newcBoot_record',
             'NewcFlow', 'close f entries (fun (ok : V) => eq ok one yes no)', 'close f entries (fun (ok : V) => eq ok one no yes)', 'ncUnsealedChecked'),
            ('NewcName', 'if seen != count goto bad', 'if seen == count goto bad', 'ArchFlow_acClose_scan',
             'InodeGroupPlan', 'eq seen count (patch slot) (ret z)',
             'eq seen count (ret z) (patch slot)', 'GroupIncompleteChecked'),
            ('NewcName', 'x = x + 1\nstore64 info x 56', 'x = x + 2\nstore64 info x 56', 'ArchFlow_acBind',
             'RamOwner', 'plus count (lit 0x1)', 'plus count (lit 0x2)', 'AcAliasChecked'),
            ('NewcName', 'if base != 1 goto bad', 'if base != 2 goto bad', 'ArchFlow_acRam',
             'RamOwner', 'eq source one', 'eq source (lit 0x2)', 'RamGateChecked'),
            ('NewcName', 'if x != 0 goto bad\nx = mode', 'if x == 0 goto bad\nx = mode', 'ArchFlow_acRam',
             'RamOwner', 'eq attached z\n          (eq (band mode (lit 0xf0c9)) (lit 0x8080) (ret one) no) no',
             'eq attached z no (eq (band mode (lit 0xf0c9)) (lit 0x8080) (ret one) no)', 'RamGateChecked'),
            ('NewcName', 'mode & 0xf0c9', 'mode & 0xf0c8', 'ArchFlow_acRam',
             'RamOwner', 'eq (band mode (lit 0xf0c9))', 'eq (band mode (lit 0xf0c8))', 'RamGateChecked'),
            ('NewcName', 'kCopy fresh data size', 'kCopy fresh data cap', 'ArchFlow_acOwner',
             'RamOwner', 'copyBytes fresh payload size (fun', 'copyBytes fresh payload cap (fun', 'RamPublishChecked'),
            ('Names', 'phase = 1', 'phase = 0', 'ArchFlow_fsInit_fileLoop',
             'NamesFlow', 'loop state buf z one', 'loop state buf z z', 'AcBoundaryChecked'),
        )
        profile = (K / 'Architecture.form').read_text()
        for module, old, new, flow, plan, before, after, law in cases:
            for paired in (False, True):
                with self.subTest(module=module, mutation=old, paired=paired):
                    for peer in K.glob('*.form'):
                        (self.d / peer.name).write_bytes(peer.read_bytes())
                    path = self.d / (module + '.form')
                    source = path.read_text()
                    self.assertEqual(source.count(old), 1)
                    path.write_text(source.replace(old, new))
                    if paired:
                        spec = self.d / (plan + '.form')
                        text = spec.read_text()
                        # Change the plan only, not the corresponding replay inside
                        # the theorem, even when both spell a memory access alike.
                        if law == 'GroupOwnerConflictChecked':
                            text, sep, proof = text.partition('\ntheorem ' + law + ' ')
                            self.assertTrue(sep)
                            self.assertIn(before, proof)
                        else:
                            sep = proof = ''
                        self.assertEqual(text.count(before), 1)
                        spec.write_text(text.replace(before, after) + sep + proof)
                    out = self.d / 'rejected.s'
                    for repinned in (False, True):
                        r = subprocess.run([FORM, '--assembly', path, out], text=True, capture_output=True)
                        msg = r.stderr + r.stdout
                        self.assertNotEqual(r.returncode, 0, msg)
                        self.assertFalse(out.exists())
                        if not repinned:
                            digest = re.search(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})', msg)
                            self.assertIsNotNone(digest, msg)
                            prefix = 'module ' + module + ' '
                            (self.d / 'Architecture.form').write_text(re.sub(
                                prefix + r'[a-f0-9]{64}', prefix + digest[1], profile))
                        else:
                            expected = law if paired else flow
                            self.assertEqual(msg.strip(), f'declaration {expected} failed type checking')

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
