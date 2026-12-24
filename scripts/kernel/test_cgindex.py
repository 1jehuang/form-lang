"""Group row ownership, stale handles, rollback and prune admission."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class GroupIndex(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def tool(self, *args):
        timeout = 600 if '--proof-frame' in args or ('--assembly' in args and '--unverified' not in args) else 30
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=timeout)

    def test_native(self):
        def proc(module, name):
            text = (HERE / module).read_text()
            start = text.index('proc ' + name)
            return text[start:text.index('\nend', start) + 4]

        source = ['''system
machine .text
machine .globl _start
machine _start:
machine call probe
machine mov %eax, %edi
machine jmp finish
machine fk_0_fail:
machine mov $1, %edi
machine finish:
machine mov $60, %eax
machine syscall
machine ud2''']
        source.extend(('space archiveState 40', 'space fdStore 30720', 'const FD_MAX 256',
                       proc('Fd.form', 'fdSlot'), proc('Fd.form', 'fdLookup'),
                       'space arena 128', proc('Archive.form', 'imageOwner'), proc('Identity.form', 'imageUid'), proc('Archive.form', 'kStrEq'), proc('Names.form', 'nsSlot'),
                       proc('Names.form', 'nsInside'),
                       (HERE / 'GroupIndex.form').read_text().split('system implements Architecture')[1]))
        # Native stimulus: one membership slot, empty or occupied. The
        # real task scan is exercised separately by the guest probe.
        source.append('''space nsState 72
space tableData 1048576
space member 8
space nodes 1024
string rootName "/sys/fs/cgroup"
string groupName "/sys/fs/cgroup/a"
string childName "/sys/fs/cgroup/a/b"
string peerName "/sys/fs/cgroup/ab"
proc cgBusy dir
local p who prefix path x
p = addr member
who = load64 p
if who == 0 goto empty
prefix = load64 dir
path = load64 who
x = call nsInside prefix path
return x
empty:
return 0
end''')
        body = ['proc probe', 'local base row root dir other node fresh cell slot p q x occ last',
                'p = addr nsState', 'q = addr tableData', 'store64 p q 16',
                'occ = addr member', 'base = addr cgRows', 'row = base + 64', 'last = base + 8128',
                'root = addr nodes', 'dir = root + 64', 'other = root + 128', 'fresh = root + 192',
                'p = addr rootName', 'store64 root p', 'p = addr groupName', 'store64 dir p',
                'p = addr childName', 'store64 other p', 'node = root + 256', 'store64 node p']

        def expect(expr, want):
            body.extend((f'x = {expr}', f'if x != {want} goto bad'))

        def inspect(file='node', tag=0, key='0xffffffffffffffff'):
            expect(f'call cgInspect {file} 0', tag)
            expect(f'call cgInspect {file} 1', key)

        busy = '0xfffffffffffffff0'
        expect('call cgFind 0', 'base')
        body.append('store64 base root')
        expect('call cgFind 0', 'row')
        expect('call cgPrune root', busy)
        expect('call cgPrune dir', '0xffffffffffffffff')
        inspect('0')
        for address in ('0', '1', '0xffffffffffffffff', 'base + 8200'):
            body.extend((f'cell = {address}', 'store64 node cell 8'))
            inspect()
        for offset in (0, 8, 9, 16, 24, 32, 40, 48, 56):
            body.extend((f'cell = base + {offset}', 'store64 node cell 8', 'store64 cell node'))
            if offset in (8, 16, 32):
                inspect('node', 23 + offset // 8, 0)
            else:
                inspect()
            body.extend(('store64 cell 0', 'store64 base root'))
        body.extend(('cell = row + 8', 'store64 node cell 8', 'store64 cell node'))
        inspect()  # no owner
        body.extend(('store64 row dir', 'store64 dir 0'))
        inspect()  # detached owner
        body.extend(('p = addr groupName', 'store64 dir p', 'store64 cell 0'))
        inspect()  # no backlink
        files = ['procs', 'controllers', 'events', 'subtree_control', 'type']
        for i, name in enumerate(files):
            source.append(f'string f{i} "/sys/fs/cgroup/a/cgroup.{name}"')
            body.extend((f'node = root + {256 + 64*i}', f'p = addr f{i}', 'store64 node p',
                         f'cell = row + {8 + 8*i}', 'store64 node cell 8', 'store64 cell node',
                         'slot = call nsSlot p', 'store64 slot node'))
            inspect('node', 24 + i, 'dir')
        body.append('store64 node 0')
        inspect()  # detached file with an otherwise valid link
        body.extend(('store64 node p', 'store64 occ dir'))
        expect('call cgPrune dir', busy)
        body.extend(('store64 occ 0', 'store64 last other'))
        expect('call cgFind other', 'last')
        expect('call cgPrune dir', busy)
        body.extend(('p = addr peerName', 'store64 other p'))
        expect('call cgPrune dir', 0)
        body.append('p = addr groupName')
        expect('load64 dir', 'p')
        expect('call cgFind 0', 'row')
        for i in range(5):
            body.extend((f'node = root + {256 + 64*i}', f'p = addr f{i}', 'slot = call nsSlot p'))
            expect('load64 slot', 1)
            expect('load64 node', 0)
            expect(f'load64 row {8 + 8*i}', 0)
            inspect()
        # Reuse the last cell with a distinct vnode. Even restoring the
        # stale name cannot grant access through the old data pointer.
        body.extend(('store64 row dir', 'store64 fresh p', 'store64 fresh cell 8',
                     'store64 cell fresh', 'store64 slot fresh'))
        inspect('fresh', 28, 'dir')
        inspect()
        body.append('store64 node p')
        inspect()
        expect('call cgErase row', 0)
        expect('load64 slot', 1)
        expect('load64 fresh', 0)
        expect('load64 row', 0)
        body.extend(('p = base', 'fill:', 'store64 p root', 'p = p + 64',
                     'if p != last goto fill'))
        expect('call cgFind 0', 0)
        body.extend(('return 0', 'bad:', 'return 1', 'end'))
        source.extend(body)
        original = '\n'.join(source) + '\n'

        def native(text):
            (self.cwd / 'Probe.form').write_text(text)
            for args in [(FORM, '--assembly', 'Probe.form', 'probe.s', '--unverified'),
                         ('as', '--64', 'probe.s', '-o', 'probe.o'),
                         ('ld', '-static', '-o', 'probe', 'probe.o')]:
                result = self.tool(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
            return self.tool('./probe').returncode

        self.assertEqual(native(original), 0)
        for guard in ('if x != node goto bad', 'if role == 24 goto bad', 'store64 row 0',
                      'x = call nsInside name path'):
            with self.subTest(guard=guard):
                self.assertEqual(original.count(guard), 1)
                mutation = 'x = call nsInside path name' if 'nsInside' in guard else ''
                self.assertEqual(native(original.replace(guard, mutation)), 1)

    def test_repinned(self):
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'GroupIndex.form'
        flow = self.cwd / 'GroupIndexFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for law, before, after, old, new in [
            ('CIF', 'limit = row + 8192', 'limit = row + 8128',
             'step dir base (plus base (lit 0x2000))', 'step dir base (plus base (lit 0x1fc0))'),
            ('CIFStep', 'row = row + 64', 'row = row + 32',
             'plus row (lit 0x40)', 'plus row (lit 0x20)'),
            ('CIE', 'limit = row + 48', 'limit = row + 40',
             'plus row (lit 0x30)', 'plus row (lit 0x28)'),
            ('CIEStep', 'store64 slot 1', 'store64 slot 0',
             'write64 s z (lit 0x1)', 'write64 s z (lit 0x0)'),
            ('CIEStep', 'store64 node 0', 'store64 node 1',
             'write64 node z z', 'write64 node z (lit 0x1)'),
            ('CII', 'limit = base + 8192', 'limit = base + 8256',
             'lt cell (plus base (lit 0x2000))', 'lt cell (plus base (lit 0x2040))'),
            ('CII', 'delta & 7', 'delta & 3', 'band delta (lit 0x7)', 'band delta (lit 0x3)'),
            ('CII', 'role >= 48', 'role >= 56', 'lt role (lit 0x30)', 'lt role (lit 0x38)'),
            ('CII', 'x != node', 'x == node', 'eq v node owner fail', 'eq v node fail owner'),
            ('CII', 'role == 24', 'role == 16', 'eq role (lit 0x18)', 'eq role (lit 0x10)'),
            ('CII', 'path = load64 node\nif path == 0', 'path = load64 node\nif path == 1',
             'eq path z fail (read64 node', 'eq path (lit 0x1) fail (read64 node'),
            ('CII', 'path = load64 dir', 'path = load64 dir 8',
             'read64 dir z (fun (path', 'read64 dir (lit 0x8) (fun (path'),
            ('CIP', 'row == p goto busy', 'row == dir goto busy',
             'eq row base stop', 'eq row dir stop'),
            ('CIP', 'call cgBusy dir', 'call cgBusy row', 'busy dir (fun', 'busy row (fun'),
            ('CIPStep', 'call nsInside name path', 'call nsInside path name',
             'inside name path', 'inside path name'),
            ('CIPStep', 'call cgErase row', 'call cgErase p', 'erase row (fun', 'erase p (fun'),
        ]:
            with self.subTest(change=after):
                self.assertEqual(code.count(before), 1)
                self.assertEqual(plan.count(old), 1)
                source.write_text(code.replace(before, after))
                flow.write_text(plan.replace(old, new))
                profile.write_text(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(r'(?m)^module GroupIndex [0-9a-f]{64}$',
                                         'module GroupIndex ' + digest[1].decode(), original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {law}Checked failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
