"""Mount statx admission checks and a native/guest Linux ABI regression."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'


PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ORD 0x1000u
#define UNIQUE 0x4000u
static unsigned long long ids[2];
static int query(int fd, const char *name, int flags, int guest) {
    unsigned masks[] = {0, STATX_BASIC_STATS, ORD, UNIQUE, ORD|UNIQUE,
                        STATX_BASIC_STATS|ORD|UNIQUE, 0x2000};
    for (unsigned i = 0; i < sizeof masks / sizeof *masks; i++) {
        struct statx st;
        unsigned m = masks[i], u = !!(m & UNIQUE);
        CHECK(!syscall(SYS_statx, fd, name, flags, m, &st));
        CHECK((st.stx_mask & (ORD|UNIQUE)) == (u ? UNIQUE : ORD));
        CHECK(st.stx_mnt_id != 0);
        if (!ids[u]) ids[u] = st.stx_mnt_id;
        CHECK(st.stx_mnt_id == ids[u]);
        if (guest) {
            CHECK(st.stx_dev_major == 0 && st.stx_dev_minor == 1);
            CHECK(st.stx_mnt_id == (u ? 0x80000001ULL : 1));
            CHECK(st.stx_mask == (STATX_BASIC_STATS | (u ? UNIQUE : ORD)));
        }
    }
    return 0;
}
int main(int argc, char **argv) {
    int guest = argc > 1;
if (guest) CHECK(mkdir("/persist", 0700) == 0 || errno == EEXIST);
    const char *paths[] = {guest ? "/" : ".", argv[0], "/persist", "/dev/null"};
    for (int i = 0; i < (guest ? 4 : 2); i++) {
        int rc = query(AT_FDCWD, paths[i], 0, guest);
        if (rc) return rc;
        int fd = open(paths[i], O_PATH);
        CHECK(fd >= 0);
        rc = query(fd, "", AT_EMPTY_PATH, guest);
        if (rc) return rc;
        CHECK(!close(fd));
        struct statx st;
        CHECK(syscall(SYS_statx, fd, "", AT_EMPTY_PATH, UNIQUE, &st) == -1 && errno == EBADF);
    }
    CHECK(ids[0] != ids[1]);
    struct statx st = {.stx_mnt_id = 42};
    CHECK(syscall(SYS_statx, AT_FDCWD, paths[0], 0, 0x80004000u, &st) == -1 && errno == EINVAL);
    CHECK(syscall(SYS_statx, AT_FDCWD, paths[0], 0x6000, ORD, &st) == -1 && errno == EINVAL);
    CHECK(st.stx_mnt_id == 42);
    CHECK(syscall(SYS_statx, AT_FDCWD, paths[0], 0, UNIQUE, (void *)1) == -1 && errno == EFAULT);
    puts("mount ids ok");
    return 0;
}
'''


class MountIds(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def native(self):
        (self.cwd / 'probe.c').write_text(PROBE)
        binary = self.cwd / 'mountids'
        self.run_tool('cc', '-O2', '-x', 'c', self.cwd / 'probe.c', '-o', binary)
        native = self.run_tool(binary).stdout
        self.assertEqual(native, b'mount ids ok\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = self.run_tool(KERNEL, backend, '--report', '--memory', '256',
                                       '--elf', '/mountids', binary, '--', '/mountids', 'guest', check=False)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Stat.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Stat.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        flow = self.cwd / 'StatFlow.form'
        marker = b'def StatMount : Prop :='
        plan, law = flow.read_bytes().split(marker)
        guards = [
            (b'if mask >= 0x80000000', b'if mask >= 0x40000000',
             b'lt requested (lit 0x80000000)', b'lt requested (lit 0x40000000)'),
            (b'accessMode = mask', b'accessMode = 0',
             b'flags requested (lit StatZero)', b'flags (lit StatZero) (lit StatZero)'),
            (b'allowed = 0x7900', b'allowed = 0x6900',
             b'band flags (lit 0x7900)', b'band flags (lit 0x6900)'),
        ]
        validated = [
            (b'if tmp != 0 goto result', b'if tmp == 0 goto result',
             b'eq v z (statMount node dst nr access bind ret) (ret v)',
             b'eq v z (ret v) (statMount node dst nr access bind ret)'),
            (b'call statMount node dst nr accessMode', b'call statMount node dst nr 0',
             b'statMount node dst nr access bind ret', b'statMount node dst nr (lit StatZero) bind ret'),
        ]
        numbers = [
            (b'if nr != 332 goto classicMount', b'if nr != 262 goto classicMount',
             b'eq nr (lit StatWordStatx) wide (write64', b'eq nr (lit StatWordNewfstatat) wide (write64'),
            (b'tmp = accessMode & 0x4000\nif tmp != 0 goto uniqueMount', b'tmp = accessMode & 0x1000\nif tmp != 0 goto uniqueMount',
             b'let choose := eq (band access (lit 0x4000)', b'let choose := eq (band access (lit 0x1000)'),
            (b'uniqueMount:\nstore32 dst 0x47ff', b'uniqueMount:\nstore32 dst 0x57ff',
             b'mount (lit 0x47ff)', b'mount (lit 0x57ff)'),
            (b'store64 dst ok 144', b'store64 dst 2 144',
             b'mount (lit 0x17ff) minor', b'mount (lit 0x17ff) (lit 0x2)'),
            (b'tmp = i + 0x80000001', b'tmp = i + 0x80000000',
             b'plus i (lit 0x80000001)', b'plus i (lit 0x80000000)'),
            (b'i = call mntProc node', b'i = call mntProc 0',
             b'mntProc node (fun', b'mntProc (lit StatZero) (fun'),
            (b'store32 dst ok 140', b'store32 dst 1 140',
             b'(lit 0x8c) minor', b'(lit 0x8c) (lit 0x1)'),
            (b'classicMount:\nstore64 dst ok', b'classicMount:\nstore64 dst 1',
             b'write64 dst z minor times', b'write64 dst z (lit 0x1) times'),
            (b'store64 dst tmp 8\nstore64 dst 0x2000 56', b'store64 dst tmp 8\nstore64 dst 0x1000 56',
             b'(lit StatWordOff56) (lit StatWordChar) choose', b'(lit StatWordOff56) (lit 0x1000) choose'),
            (b'store64 dst tmp 8', b'store64 dst 0 8',
             b'write64 dst (lit StatWordEight) attr', b'write64 dst (lit StatWordEight) (lit StatZero)'),
        ]
        proc_hit = (b'(bootActive (lit StatWordOne) (fun (a : V) => eq a (lit StatZero) '
                    b'(ret (lit StatZero)) (ret (lit StatWordChar))))')
        proc_lookup = b'(fsNode procPath (fun (q : V) => eq node q ' + proc_hit + b' api))'
        roots = [
            (b'if p == 1 goto root', b'if p == 0 goto root',
             b'eq a (lit 0x1) (ret (lit 0x2000))', b'eq a (lit 0x0) (ret (lit 0x2000))'),
            (b'if node == p goto root\n', b'if node != p goto root\n',
             b'eq node p hit ' + proc_lookup, b'eq node p ' + proc_lookup + b' hit'),
            (b'if node == p goto procRoot', b'if node != p goto procRoot',
             b'eq node q ' + proc_hit + b' api', b'eq node q api ' + proc_hit),
            (b'if node == 0 goto other', b'if node == 0 goto root',
             b'eq node (lit StatZero) miss (fsNode', b'eq node (lit StatZero) hit (fsNode'),
        ]
        cases = [(case, law_name) for mutations, law_name in (
            (guards, b'StatMountRequestChecked'), (validated, b'StatMountChecked'),
            (numbers, b'StatFieldsChecked'), (roots, b'StatRootChecked')) for case in mutations]
        for (before, after, old, new), failed in cases:
            with self.subTest(mutation=after):
                self.assertEqual(plan.count(old), 1)
                flow.write_bytes(plan.replace(old, new) + marker + law)
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 b'declaration ' + failed + b' failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
