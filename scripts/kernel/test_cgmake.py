"""Guest row transactions, native namespace exhaustion and repinned laws."""
import re
import shutil
import unittest

import test_apizone as zone


PROBE = r'''
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uintptr_t U;
extern U archiveState[], nsState[], cgRows[], notifyPool[];
extern U apiBoot(void), cgSeed(void), cgMake(char *, U), watchAttach(U *, U *, U);
extern U *fsNode(char *), *nsAdd(char *, U, U, U, U), *cgFind(U);
void *fk_1_kAlloc(U n) { return calloc(1, n); }
void *fk_3_kCopy(void *d, void *s, U n) { return memcpy(d, s, n); }
U fk_2_kZero(void *d, U n) { memset(d, 0, n); return 0; }
#define ROOT "/sys/fs/cgroup"
#define CHILD ROOT "/child"

static void inspect(char *path, U *row, int root, int present) {
    char *names[] = {"procs", "controllers", "events", "subtree_control", "type"};
    U *dir = fsNode(path);
    if (present) {
        assert(dir && dir[4] == (root ? 0x41ed : 0x41c0));
        assert(row[0] == (U)dir && cgFind((U)dir) == row);
    } else {
        assert(!row[0] && (root || !dir));
    }
    for (int i = 0; i < 5; i++) {
        char buf[4096];
        assert(snprintf(buf, sizeof buf, "%s/cgroup.%s", path, names[i]) < sizeof buf);
        U *node = fsNode(buf), *cell = row + i + 1;
        assert(*cell == (U)node);
        if (!present || (root && (i == 2 || i == 4))) {
            assert(!node);
        } else {
            assert(node && node[1] == (U)cell && !node[2] && !node[3]);
            assert(node[4] == (i ? 0x8124 : 0x81a4));
        }
    }
    assert(!row[6] && !row[7]);
}

int main(int argc, char **argv) {
    U header = 0;
    archiveState[0] = (U)&header;
    nsState[0] = (U)calloc(1024, sizeof(U));
    nsState[2] = (U)calloc(131072, sizeof(U));
    assert(nsState[0] && nsState[2]);
    assert(cgSeed() == 1 && !nsState[1] && !cgRows[0]);
    header = 0x524942414d524f46;
    assert(!cgSeed() && apiBoot());
    int stop = atoi(argv[1]);
    if (stop == 10) {
        // An existing child belongs to the image, not to this transaction.
        U *old = nsAdd(ROOT "/cgroup.subtree_control", 0x8124, (U)&header, 8, 8);
        assert(old && !cgSeed() && fsNode(ROOT));
        assert(fsNode(ROOT "/cgroup.subtree_control") == old && old[1] == (U)&header);
        assert(!fsNode(ROOT "/cgroup.procs") && !fsNode(ROOT "/cgroup.controllers"));
        for (int i = 0; i < 8; i++) assert(!cgRows[i]);
        return 0;
    }
    if (stop < 3) {
        nsState[1] = 65536 - stop;
        assert(!cgSeed() && nsState[1] == 65536 && fsNode(ROOT));
        inspect(ROOT, cgRows, 1, 0);
        return 0;
    }
    assert(nsAdd(ROOT "/unknown", 0x41ed, 0, 0, 0));
    assert(cgSeed());
    inspect(ROOT, cgRows, 1, 1);
    nsState[5] = 1;
    notifyPool[0] = 1;
    assert(watchAttach(notifyPool, fsNode(ROOT), 256) == 1);
    char child[] = CHILD;
    if (stop < 9) {
        // Exhaust the real namespace just before each possible insertion.
        nsState[1] = 65536 - (stop - 3);
        assert(cgMake(child, 0x41c0) == (U)-28 && nsState[1] == 65536);
        assert(!strcmp(child, CHILD) && !notifyPool[3]);
        inspect(CHILD, cgRows + 8, 0, 0);
        inspect(ROOT, cgRows, 1, 1);
        return 0;
    }
    U count = nsState[1], cell = 0;
    extern U cgPut(U *, U, char *, U);
    assert(!cgPut(&cell, 4073, "/cgroup.subtree_control", 0x8124));
    assert(!cgPut(&cell, 4072, "/cgroup.subtree_controlX", 0x8124));
    assert(!cell && nsState[1] == count);
    assert(cgMake(ROOT "/", 0x41c0) == (U)-22);
    assert(cgMake(ROOT "/cgroup.extra", 0x41c0) == (U)-22);
    assert(cgMake(ROOT "/cgroup.", 0x41c0) == (U)-22);
    assert(cgMake(ROOT "/bad\n", 0x41c0) == (U)-22);
    assert(cgMake(ROOT "/missing/sub", 0x41c0) == (U)-2);
    assert(cgMake(ROOT "/unknown/sub", 0x41c0) == (U)-2);
    char edge[4096] = ROOT "/";
    memset(edge + 15, 'x', 4073 - 15);
    edge[4073] = 0;
    assert(cgMake(edge, 0x41c0) == (U)-36);
    assert(nsState[1] == count && !notifyPool[3]);
    assert(!cgMake(child, 0x41c0) && !strcmp(child, CHILD));
    inspect(CHILD, cgRows + 8, 0, 1);
    assert(notifyPool[3] == 1 && notifyPool[32] == 0x4000010000000001ULL);
    assert(!strcmp((char *)(notifyPool + 34), "child"));
    assert(!cgMake(CHILD "/cgroup", 0x41c0));
    inspect(CHILD "/cgroup", cgRows + 16, 0, 1);
    edge[4072] = 0;
    assert(!cgMake(edge, 0x41c0));
    inspect(edge, cgRows + 24, 0, 1);
    for (int i = 4; i < 128; i++) {
        char path[64];
        snprintf(path, sizeof path, ROOT "/%d", i);
        assert(!cgMake(path, 0x41c0));
    }
    count = nsState[1];
    assert(cgMake(ROOT "/extra", 0x41c0) == (U)-28 && nsState[1] == count);
    assert(!fsNode(ROOT "/extra"));
    inspect(ROOT, cgRows, 1, 1);
    return 0;
}
'''


class GroupMake(unittest.TestCase):
    setUp = zone.ApiZone.setUp
    tool = zone.ApiZone.tool

    def test_native(self):
        # Place procedures in individual sections so the linker discards
        # unrelated kernel entry points without supplying dummy definitions.
        units = []
        for name in ('ApiMount', 'Names', 'Archive', 'GroupIndex', 'Notify', 'GroupMake',
                     'GroupPid', 'GroupTask', 'Task'):
            asm = self.cwd / (name + '.s')
            result = self.tool(zone.FORM, '--assembly', zone.HERE / (name + '.form'), asm)
            self.assertEqual(result.returncode, 0, result.stderr)
            asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                  r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
            units.append(asm)
        (self.cwd / 'probe.c').write_text(PROBE)
        result = self.tool('cc', '-no-pie', '-Wl,--gc-sections', 'probe.c', *units, '-o', 'probe')
        self.assertEqual(result.returncode, 0, result.stderr)
        for stop in range(11):
            with self.subTest(stop=stop):
                result = self.tool('./probe', str(stop))
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_repinned(self):
        for src in zone.HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'GroupMake.form'
        flow = self.cwd / 'GroupMakeFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(zone.FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for law, before, after, old, new in [
            ('Clean', 'n < 7', 'n < 6', 'lt n (lit 0x7)', 'lt n (lit 0x6)'),
            ('Scan', 'c == 10', 'c == 11', 'eq c (lit 0xa)', 'eq c (lit 0xb)'),
            ('Put', 'len > 23', 'len > 24', 'lt (lit 0x17) len', 'lt (lit 0x18) len'),
            ('Put', 'nsAdd buf mode cell 0 0', 'nsAdd buf mode cell 0 1',
             'nsAdd cgPath mode cell z z', 'nsAdd cgPath mode cell z (lit 0x1)'),
            ('Put', 'store64 cell v', 'store64 cell 0', 'write64 cell z v', 'write64 cell z z'),
            ('Fill', 'cell = row + 40', 'cell = row + 48', 'put 0x28 cgT', 'put 0x30 cgT'),
            ('Fill', 'suffix 0x81a4', 'suffix 0x8124', 'cgP 0x81a4', 'cgP 0x8124'),
            ('Fill', 'call cgErase row', 'call cgErase dir', 'cgErase row (fun', 'cgErase dir (fun'),
            ('Seed', 'if v != 0 goto done', 'if v != 1 goto done', 'eq u z', 'eq u (lit 0x1)'),
            ('Seed', 'cgFill row dir 14 1', 'cgFill row dir 14 0',
             'cgFill row dir (lit 0xe) (lit 0x1)', 'cgFill row dir (lit 0xe) (lit 0x0)'),
            ('Make', 'n > 4072 goto long', 'n > 4073 goto long',
             'lt (lit 0xfe8) n (ret', 'lt (lit 0xfe9) n (ret'),
            ('Make', 'cgFind parent', 'cgFind 0', 'cgFind parent (fun', 'cgFind z (fun'),
            ('Make', 'store64 slot 1', 'store64 slot 0', 'write64 slot z one', 'write64 slot z z'),
            ('Make', 'store64 dir 0', 'store64 dir 1', 'write64 dir z z', 'write64 dir z one'),
            ('Make', 'if v == 0 goto undo', 'if v == 1 goto undo',
             'cgFill row dir n z (fun (v : V) => eq v z', 'cgFill row dir n z (fun (v : V) => eq v one'),
            ('Make', 'watchEvent dir 256', 'watchEvent dir 512',
             'watchEvent dir (lit 0x100)', 'watchEvent dir (lit 0x200)'),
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
                updated, count = re.subn(r'(?m)^module GroupMake [0-9a-f]{64}$',
                                         'module GroupMake ' + digest[1].decode(), original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration GM{law}Ok failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
