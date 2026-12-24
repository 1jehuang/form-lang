"""Checked proc bootstrap ABI: archive gate, stable tags and fail-closed publication."""
import re
import unittest

import test_apizone as zone
import test_mountproc as base


PROBE = r'''
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uintptr_t U;
extern U archiveState[], nsState[], procBoot(void), procTag(U);
extern U *fsNode(char *), *nsAdd(char *, U, U, U, U);
void *fk_1_kAlloc(U n) { return calloc(1, n); }
void *fk_3_kCopy(void *d, void *s, U n) { return memcpy(d, s, n); }

int main(int argc, char **argv) {
    char *paths[] = {"/proc/1", "/proc/self/cgroup", "/proc/1/cgroup", "/proc/cmdline"};
    char *legacy[] = {"/proc/self/cmdline", "/proc/self/environ", "/proc/self/auxv",
        "/proc/self/comm", "/proc/self/status", NULL, "/proc/self/maps", "/proc/self/statm",
        "/proc/meminfo", "/proc/uptime", "/proc/version", "/proc/sys/kernel/hostname",
        "/proc/sys/kernel/ostype", "/proc/sys/kernel/osrelease", "/proc/sys/kernel/domainname",
        "/proc/sys/kernel/pid_max", "/proc/self/mountinfo", "/proc/self/mounts", "/proc/filesystems"};
    assert(argc == 2);
    // 0..3 collide with each new entry in turn, 4 succeeds, 5 is ordinary.
    int stop = atoi(argv[1]);
    // Place the new files across a slab boundary on a second success run.
    int padding = stop == 6 ? 40 : 0;
    if (padding) stop = 4;
    U header = stop == 5 ? 0 : 0x524942414d524f46;
    archiveState[0] = (U)&header;
    nsState[0] = (U)calloc(1024, sizeof(U));
    nsState[2] = (U)calloc(131072, sizeof(U));
    assert(nsState[0] && nsState[2]);
    for (int i = 0; i < padding; i++) {
        char name[32];
        snprintf(name, sizeof name, "/pad%d", i);
        assert(nsAdd(name, 0x8124, (U)&header, 8, 8));
    }
    U *other = nsAdd("/proc/other", 0x8124, (U)&header, 8, 8);
    assert(other && !procTag((U)other));
    if (stop < 4) assert(nsAdd(paths[stop], 0x8124, (U)&header, 8, 8));
    U initial = nsState[1];
    assert(procBoot() == (stop >= 4));
    assert(nsState[1] == initial + 21 + (stop == 5 ? 0 : stop));
    assert(!procTag(0) && !procTag((U)other) && !procTag(UINTPTR_MAX));
    assert(!procTag((U)fsNode("/proc/mounts")));
    for (U i = 0; i < 19; i++) {
        if (!legacy[i]) continue;
        U *v = fsNode(legacy[i]);
        assert(v && procTag((U)v) == (stop >= 4 ? i + 1 : 0));
    }
    for (int i = 0; i < 4; i++) {
        U *v = fsNode(paths[i]);
        if (stop == 5 || i > stop) { assert(!v); continue; }
        assert(v && procTag((U)v) == (stop == 4 && i ? 19 + i : 0));
        if (i == stop) { assert(v[1] == (U)&header); continue; }
        assert(v[4] == (i ? 0x8124 : 0x416d));
        assert(!v[2] && !v[3] && !procTag((U)(v + 1)));
        if (i) assert(v[1] && !strcmp((char *)v[1], paths[i]));
        else assert(!v[1]);
    }
    return 0;
}
'''


class CgEntries(unittest.TestCase):
    setUp = zone.ApiZone.setUp
    tool = zone.ApiZone.tool
    check_mutations = base.MountProc.check_mutations

    def test_native(self):
        # Keep only reachable checked procedures, as in test_apiseed.
        units = []
        for name in ('ProcBoot', 'ApiMount', 'Names', 'Archive',
                     'GroupPid', 'GroupTask', 'Task', 'GroupMake'):
            asm = self.cwd / (name + '.s')
            result = self.tool(zone.FORM, '--assembly', zone.HERE / (name + '.form'), asm)
            self.assertEqual(result.returncode, 0, result.stderr)
            asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                  r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
            units.append(asm)
        (self.cwd / 'probe.c').write_text(PROBE)
        result = self.tool('cc', '-no-pie', '-Wl,--gc-sections', 'probe.c', *units, '-o', 'probe')
        self.assertEqual(result.returncode, 0, result.stderr)
        for stop in range(7):
            with self.subTest(stop=stop):
                result = self.tool('./probe', str(stop))
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_repinned(self):
        boot = 'PBRegistrationChecked'
        tag = 'PBMembershipChecked'
        self.check_mutations([
            ('ProcBoot', boot, 'v != 0 goto done', 'v != 1 goto done',
             ('eq u z root done', 'eq u (lit 0x1) root done')),
            ('ProcBoot', boot, 'pbInit\nv = call nsDir p 0x416d', 'pbInit\nv = call nsDir p 0x41ed',
             ('directory pbInit (lit 0x416d)', 'directory pbInit (lit 0x41ed)')),
            ('ProcBoot', boot, 'store64 t v 152', 'store64 t v 160',
             ('pbSelfCg (lit 0x8124) (lit 0x98)', 'pbSelfCg (lit 0x8124) (lit 0xa0)')),
            ('ProcBoot', boot, 'if v == 0 goto bad\nstore64 t v 168',
             'if v == 0 goto done\nstore64 t v 168',
             ('add pbBootArgs (lit 0x8124) (lit 0xa8) done',
              'insert pbBootArgs (lit 0x8124) pbBootArgs z z (fun (v : V) => '
              'eq v z done (write64 t (lit 0xa8) v done))')),
            ('ProcBoot', boot, 'store64 t 1 176', 'store64 t 0 176',
             ('write64 t (lit 0xb0) (lit 0x1)', 'write64 t (lit 0xb0) z')),
            ('ProcBoot', tag, 'v == 0 goto absent', 'v == 1 goto absent',
             ('eq v z miss s0', 'eq v (lit 0x1) miss s0')),
            ('ProcBoot', tag, 'load64 t 160', 'load64 t 152',
             ('test (lit 0xa0)', 'test (lit 0x98)')),
            ('ProcBoot', tag, 'return 22', 'return 21',
             ('(lit 0x16) (miss)', '(lit 0x15) (miss)')),
        ])


if __name__ == '__main__':
    unittest.main()
