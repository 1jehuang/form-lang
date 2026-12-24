"""Directory fd to installed task key, including path-only and stale handles."""
import re
import shutil
import unittest

import test_cgindex as index


PROBE = r'''
#include <assert.h>
#include <stdint.h>
typedef uintptr_t U;
extern U archiveState[], cgRows[], fdStore[];
extern U *fdSlot(U);
extern intptr_t cgTarget(U);

int main(void) {
    U tag = 0x524942414d524f46;
    U root[8] = {(U)"/sys/fs/cgroup"}, group[8] = {(U)"/sys/fs/cgroup/a"};
    U file[8] = {(U)"/sys/fs/cgroup/a/cgroup.procs", (U)&cgRows[1017]};
    U *desc = &fdStore[512];
    *fdSlot(255) = (U)desc;
    desc[4] = 1;
    desc[0] = cgRows[0] = (U)root;
    assert(cgTarget(255) == -1);
    archiveState[0] = (U)&tag;
    assert(cgTarget(255) == 0);
    assert(cgTarget(254) == -9);
    assert(cgTarget(256) == -9);
    assert(cgTarget(0x1000000ff) == -9);
    desc[3] = 1;
    assert(cgTarget(255) == -9);
    desc[0] = 1;
    assert(cgTarget(255) == -9);
    desc[3] = 0;
    assert(cgTarget(255) == -9);
    desc[0] = 0;
    assert(cgTarget(255) == -9);
    desc[0] = (U)group;
    assert(cgTarget(255) == -9);
    cgRows[1016] = (U)group;
    assert(cgTarget(255) == (intptr_t)group);
    desc[2] = 0x210000;
    assert(cgTarget(255) == (intptr_t)group);
    desc[0] = cgRows[1017] = (U)file;
    assert(cgTarget(255) == -9);
    desc[0] = (U)group;
    group[0] = 0;
    assert(cgTarget(255) == -9);
    cgRows[1016] = (U)root;
    assert(cgTarget(255) == -9);
    return 0;
}
'''


class GroupTarget(unittest.TestCase):
    setUp = index.GroupIndex.setUp
    tool = index.GroupIndex.tool

    def test_native(self):
        units = []
        for name in ('GroupIndex', 'Fd', 'Archive'):
            asm = self.cwd / (name + '.s')
            result = self.tool(index.FORM, '--assembly', index.HERE / (name + '.form'), asm)
            self.assertEqual(result.returncode, 0, result.stderr)
            asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                  r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
            units.append(asm)
        (self.cwd / 'probe.c').write_text(PROBE)
        result = self.tool('cc', '-no-pie', '-Wl,--gc-sections', 'probe.c', *units, '-o', 'probe')
        self.assertEqual(result.returncode, 0, result.stderr)
        result = self.tool('./probe')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_repinned(self):
        for src in index.HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'GroupIndex.form'
        flow = self.cwd / 'GroupIndexFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(index.FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, old, new in [
            ('uid != 0', 'uid != 1', 'eq uid z', 'eq uid (lit 0x1)'),
            ('fd >= 0x100000000', 'fd >= 0x200000000', 'lt fd (lit 0x100000000)', 'lt fd (lit 0x200000000)'),
            ('call fdLookup fd', 'call fdLookup 0', 'lookup fd (fun', 'lookup z (fun'),
            ('desc == 0', 'desc == 1', 'eq desc z bad', 'eq desc (lit 0x1) bad'),
            ('kind != 0', 'kind != 1', 'eq kind z', 'eq kind (lit 0x1)'),
            ('node == 0 goto bad\nrow', 'node == 1 goto bad\nrow', 'eq node z bad', 'eq node (lit 0x1) bad'),
            ('call cgFind node', 'call cgFind desc', 'find node (fun', 'find desc (fun'),
            ('row == 0 goto bad', 'row == 1 goto bad', 'eq row z bad', 'eq row (lit 0x1) bad'),
            ('name == 0 goto bad', 'name == 1 goto bad', 'eq name z bad', 'eq name (lit 0x1) bad'),
            ('row == base goto root', 'row == node goto root', 'eq row base (ret z)', 'eq row node (ret z)'),
            ('return node', 'return row', '(ret z) (ret node)', '(ret z) (ret row)'),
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
                self.assertEqual(rejected.stderr, b'declaration CITChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
