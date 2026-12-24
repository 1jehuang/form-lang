"""Live numeric proc membership: native ABI and repinned CPS mutations."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


SRC = Path(__file__).resolve().parent
FORM = SRC.parents[1] / 'form'

PROBE = r'''
#include <assert.h>
#include <stdint.h>
#include <string.h>

typedef uintptr_t W;
extern W pgFind(const char *), fsProbe(const char *), pgTag(W);
static W tasks[256][1024], pages[3][512], count, denied, uid, ordinary;
static W *const parent = tasks[0], *const child = tasks[255];
enum { CACHE = 1504 / 8 };
W fk_1_taskAt(W i) { assert(i < 256); return (W)tasks[i]; }
W fk_0_taskSelf(void) { return (W)parent; }
W fk_0_imageUid(void) { return uid; }
W fk_1_kAlloc(W n) {
    assert(n == 192 && count < 3);
    return denied ? 0 : (W)pages[count++];
}
void *fk_3_kCopy(void *dst, const void *src, W n) { return memcpy(dst, src, n); }
W fk_1_nsLen(const char *p) { return strlen(p); }
W fk_2_nsInside(const char *dir, const char *p) {
    W n = strlen(dir);
    return !strncmp(dir, p, n) && (!p[n] || p[n] == '/');
}
W fk_2_kStrEq(const char *p, const char *q) { return !strcmp(p, q); }
W fk_1_fsNode(const char *p) { return ordinary ? ordinary : pgFind(p); }
static void check(W addr, const char *dir, const char *file, W pid) {
    W *d = (W *)addr, *f = d + 8;
    assert(addr && fsProbe(dir) == addr && pgFind(dir) == addr);
    assert(fsProbe(file) == (W)f && pgFind(file) == (W)f);
    assert(!strcmp((char *)d[0], dir) && !strcmp((char *)f[0], file));
    assert(!d[1] && !d[2] && !d[3] && d[4] == 0x416d);
    assert(f[1] && !f[2] && !f[3] && f[4] == 0x8124);
    assert(d[5] == 65536 + 2 * pid && f[5] == d[5] + 1);
    assert(!pgTag(addr) && pgTag((W)f) == pid + 32);
    W forged[8];
    memcpy(forged, f, sizeof forged);
    assert(!pgTag((W)forged));
}
int main(void) {
    char path[] = "/proc/2";
    const char *file = "/proc/2/cgroup";
    parent[0] = 1; parent[1] = 2; parent[2] = (W)parent;
    tasks[1][0] = 1; tasks[1][1] = 3; tasks[1][2] = (W)parent;
    parent[CACHE] = 1;
    assert(!pgTag(0) && !pgFind(NULL) && !pgFind(path) && !fsProbe(file));
    uid = 1000;
    assert(!fsProbe(path));
    uid = 0;
    ordinary = (W)child;
    assert(fsProbe(path) == ordinary && !pgTag(ordinary));
    ordinary = 0;
    denied = 1;
    assert(!fsProbe(path) && parent[CACHE] == 1);
    denied = 0;
    W d = fsProbe(path);
    memset(path, 0, sizeof path);
    assert(d && parent[CACHE] == d && count == 1);
    check(d, "/proc/2", file, 2);
    W saved[512];
    memcpy(saved, pages[0], sizeof saved);
    const char *bad[] = {"", "/proc", "/proc/", "/proc/0", "/proc/1", "/proc/02",
        "/proc/3", "/proc/3/cgroup", "/proc/2/", "/proc/2/cgroup/", "/proc/2/cgroupx",
        "/proc/2/status", "/proc/+2", "/proc2/2", "/proc/2\n", "/proc//2",
        "/proc/2147483648", "/proc/18446744073709551618"};
    for (W i = 0; i < sizeof bad / sizeof *bad; i++)
        assert(!pgFind(bad[i]) && !fsProbe(bad[i]));
    uid = 1000;
    assert(!pgFind(file) && !pgTag(d + 64));
    uid = 0;
    child[0] = 5; child[1] = 2147483647; child[2] = (W)child;
    memcpy(child + 128, parent + 128, 7168);
    const char *max = "/proc/2147483647";
    assert(!pgFind(max) && count == 1);
    W c = fsProbe(max);
    assert(c && c != d && count == 2);
    check(c, max, "/proc/2147483647/cgroup", child[1]);
    parent[0] = 4;
    assert(!pgTag(d + 64) && !pgFind(file) && !fsProbe("/proc/2"));
    parent[0] = 1; parent[1] = 7;
    assert(!pgFind("/proc/7") && !pgTag(d + 64));
    W other = fsProbe("/proc/7");
    assert(other && other != d && count == 3);
    check(other, "/proc/7", "/proc/7/cgroup", 7);
    assert(!memcmp(saved, pages[0], sizeof saved));
}
'''


class GroupPid(unittest.TestCase):
    def test_native(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'probe.c').write_text(PROBE)
            for name in ('GroupTask', 'GroupPid'):
                asm = root / (name + '.s')
                subprocess.run([FORM, '--assembly', name + '.form', asm], cwd=SRC,
                               check=True, stdout=subprocess.PIPE, timeout=30)
                # Drop unrelated calls such as cgMove's user memory validation.
                asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                      r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
            subprocess.run(['cc', '-Wall', '-Wextra', '-Werror', '-Wl,-z,noexecstack,--gc-sections',
                            'probe.c', 'GroupTask.s', 'GroupPid.s', '-o', 'probe'],
                           cwd=root, check=True, timeout=30)
            subprocess.run([root / 'probe'], cwd=root, check=True, timeout=10)

    def test_repinned(self):
        cases = (
            ('A', 'if x == 48', 'if x == 49', 'eq b (lit 0x30)', 'eq b (lit 0x31)'),
            ('A', 'x != 0 goto bad\np = addr', 'x != 1 goto bad\np = addr',
             'eq u z', 'eq u (lit 0x1)'),
            ('B', 'pid < 2', 'pid < 1', 'lt pid (lit 0x2)', 'lt pid (lit 0x1)'),
            ('B', '2147483647', '2147483648', '0x7fffffff', '0x80000000'),
            ('B', 'x != pid goto bad\nreturn t', 'x == pid goto bad\nreturn t',
             'eq x pid (ret t) no', 'eq x pid no (ret t)'),
            ('C', 'i & 2040', 'i & 2032', '0x7f8', '0x7f0'),
            ('D', 'load64 v 128', 'load64 v 120', 'read64 v (lit 0x80)', 'read64 v (lit 0x78)'),
            ('D', 'x != v goto bad', 'x != t goto bad', 'eq x v', 'eq x t'),
            ('E', 'v = v + 64\nreturn v', 'v = v + 32\nreturn v',
             'ret (plus v (lit 0x40))', 'ret (plus v (lit 0x20))'),
            ('F', 'node != v', 'node != t', 'eq node (plus v (lit 0x40))', 'eq node t'),
            ('G', '0x8124', '0x81ff', '0x8124', '0x81ff'),
            ('G', 'store64 t v 1504', 'store64 t v 1496', 'store t (lit 0x5e0)', 'store t (lit 0x5d8)'),
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ('Words', 'Architecture', 'GroupPid', 'GroupPidFlow', 'GroupPidLaw'):
                shutil.copyfile(SRC / (name + '.form'), root / (name + '.form'))
            frame = root / 'frame'
            profile = root / 'Architecture.form'
            original = profile.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'GroupPid.form', frame], cwd=root,
                                      capture_output=True, text=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, plan, change in cases:
                with self.subTest(change=new):
                    profile.write_text(original)
                    for name, before, after in (('GroupPid.form', old, new),
                                                ('GroupPidFlow.form', plan, change)):
                        text = (SRC / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module GroupPid [0-9a-f]{64}$',
                                             'module GroupPid ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration GP{law}Ok failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
