"""Root-only directory registration and mount crossing on native checked code."""
import re
import shutil
import unittest

import test_apizone as zone


PROBE = r'''
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uintptr_t U;
U volumeLive[1];
extern U archiveState[], nsState[], apiBoot(void), apiSide(char *), apiCross(char *, char *);
extern U *fsNode(char *), *nsAdd(char *, U, U, U, U);
void *fk_1_kAlloc(U n) { return calloc(1, n); }
void *fk_3_kCopy(void *d, void *s, U n) { return memcpy(d, s, n); }
int main(int argc, char **argv) {
    char *dirs[] = {"/run", "/sys", "/sys/fs", "/sys/fs/cgroup"};
    U modes[] = {0x41ed, 0x416d, 0x416d, 0x41ed};
    char *paths[] = {"/tmp", "/proc", "/dev/null", "/dev/shm/a", "/run/x", "/sys/fs",
                     "/sys/fs/cgroup/a", "/dev/pts/0", "/sys/fs/cgroupx", "/dev/shmx", "/runx"};
    U ids[] = {0, 0, 2, 3, 4, 5, 6, 7, 5, 2, 0};
    U header = 0;
    archiveState[0] = (U)&header;
    nsState[0] = (U)calloc(1024, sizeof(U));
    nsState[2] = (U)calloc(131072, sizeof(U));
    assert(nsState[0] && nsState[2]);
    assert(apiBoot() == 1 && !nsState[1]);
    assert(!apiSide("/run") && !apiCross("/run", "/dev"));
    header = 0x524942414d524f46;
    for (U i = 0; i < sizeof ids / sizeof *ids; i++) {
        assert(apiSide(paths[i]) == ids[i]);
        for (U j = 0; j < sizeof ids / sizeof *ids; j++)
            assert(apiCross(paths[i], paths[j]) == (ids[i] != ids[j]));
    }
    char *members[] = {"/persist", "/persist/a", "/persist/a/b", "/persistx", "/tmp/persist", "/"};
    for (U live = 0; live <= 1; live++) {
        volumeLive[0] = live;
        for (U i = 0; i < 6; i++) {
            assert(apiCross(members[i], "/run") == 1);
            for (U j = 0; j < 6; j++)
                assert(apiCross(members[i], members[j]) == (live && ((i < 3) != (j < 3))));
        }
        assert(volumeLive[0] == live);
    }
    volumeLive[0] = 0;
    U stop = atoi(argv[1]);
    if (stop < 4) assert(nsAdd(dirs[stop], 0x8124, (U)&header, 8, 8));
    assert(apiBoot() == (stop == 4));
    assert(nsState[1] == stop + (stop < 4));
    for (U i = 0; i < stop; i++) {
        U *node = fsNode(dirs[i]);
        assert(node && node[4] == modes[i] && node[5] == i + 1 + (stop < 4));
    }
    for (U i = stop + 1; i < 4; i++) assert(!fsNode(dirs[i]));
    if (stop == 4) assert(apiBoot() == 1 && nsState[1] == 4);
    return 0;
}
'''


class ApiSeed(unittest.TestCase):
    setUp = zone.ApiZone.setUp
    tool = zone.ApiZone.tool

    def test_native(self):
        # Place procedures in individual sections so the linker discards
        # unrelated kernel entry points without supplying dummy definitions.
        units = []
        for name in ('ApiMount', 'Names', 'Archive', 'GroupPid', 'GroupTask', 'Task', 'GroupMake'):
            asm = self.cwd / (name + '.s')
            result = self.tool(zone.FORM, '--assembly', zone.HERE / (name + '.form'), asm)
            self.assertEqual(result.returncode, 0, result.stderr)
            asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                  r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
            units.append(asm)
        (self.cwd / 'probe.c').write_text(PROBE)
        result = self.tool('cc', '-no-pie', '-Wl,--gc-sections', 'probe.c', *units, '-o', 'probe')
        self.assertEqual(result.returncode, 0, result.stderr)
        for stop in range(5):
            result = self.tool('./probe', str(stop))
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_repinned(self):
        for src in zone.HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'ApiMount.form'
        flow = self.cwd / 'ApiMountFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(zone.FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for law, before, after, old, new in [
            ('Side', 'apiZone path n 0', 'apiZone path n 1', 'zone path n (lit 0x0)', 'zone path n (lit 0x1)'),
            ('Cross', 'apiSide dst', 'apiSide src', 'side dst', 'side src'),
            ('Cross', 'if p == 0 goto equal', 'if p == 1 goto equal',
             'eq flag (lit 0x0)', 'eq flag (lit 0x1)'),
            ('Cross', 'nsInside p dst', 'nsInside p src', 'inside root dst', 'inside root src'),
            ('Cross', 'if a == b goto equal', 'if a == a goto equal', 'eq x y', 'eq x x'),
            ('Boot', 'imageUid\nif v != 0 goto done', 'imageUid\nif v != 1 goto done', 'eq u (lit 0x0)', 'eq u (lit 0x1)'),
            ('Boot', 'apiFs\nv = call nsDir p 0x416d', 'apiFs\nv = call nsDir p 0x41ed',
             'step fs 0x416d', 'step fs 0x41ed'),
            ('Boot', 'if v == 0 goto bad\np = addr arena\nv = load64 p 72',
             'if v == 0 goto done\np = addr arena\nv = load64 p 72',
             'step group 0x41ed extra', 'dir group (lit 0x41ed) (fun (v : V) => eq v (lit 0x0) ok extra)'),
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
                updated, count = re.subn(r'(?m)^module ApiMount [0-9a-f]{64}$',
                                         'module ApiMount ' + digest[1].decode(), original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration Seed{law}Checked failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
