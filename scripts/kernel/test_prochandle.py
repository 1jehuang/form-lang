"""Proc nodes cannot export root handles."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define FAIL(x,e) CHECK((x) == -1 && errno == (e))
struct handle { unsigned size; int type; unsigned char data[129]; };
#define NAME(d,p,h,m,f) syscall(SYS_name_to_handle_at,d,p,h,m,f)
int main(void) {
    struct handle h, before;
    memset(&h, 0x5a, sizeof h);
    h.size = 16;
    memcpy(&before, &h, sizeof h);
    int m = -1;
    FAIL(NAME(AT_FDCWD,"/proc",&h,&m,0), EOPNOTSUPP);
    FAIL(NAME(AT_FDCWD,"/proc/self",&h,&m,0), EOPNOTSUPP);
    FAIL(NAME(AT_FDCWD,"/proc/self/status",&h,&m,AT_SYMLINK_FOLLOW), EOPNOTSUPP);
    FAIL(NAME(AT_FDCWD,"/proc/version",0,0,0), EOPNOTSUPP);
    FAIL(NAME(AT_FDCWD,"/proc/absent-prochandle",&h,&m,0), ENOENT);
    int dir = open("/proc", O_PATH | O_DIRECTORY);
    CHECK(dir >= 0);
    FAIL(NAME(dir,"version",&h,&m,0), EOPNOTSUPP);
    int fd = openat(dir,"version", O_PATH | O_NOFOLLOW);
    CHECK(fd >= 0);
    FAIL(NAME(fd,"",&h,&m,AT_EMPTY_PATH), EOPNOTSUPP);
    CHECK(m == -1 && !memcmp(&h,&before,sizeof h));
    h.size = before.size = 0;
    FAIL(NAME(dir,"",&h,&m,AT_EMPTY_PATH), EOPNOTSUPP);
    CHECK(m == -1 && !memcmp(&h,&before,sizeof h));
    CHECK(!close(fd) && !close(dir));
    puts("handles");
    return 0;
}
'''


class ProcHandle(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'prochandle'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'handles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/prochandle', binary, '--', '/prochandle'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        body = self.cwd / 'FileHandle.form'
        flow = self.cwd / 'FileHandleFlow.form'
        frame = self.cwd / 'frame'
        pinned, code, plan = (p.read_bytes() for p in (profile, body, flow))

        def check():
            return subprocess.run([FORM, '--proof-frame', body.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        ok = check()
        self.assertEqual(ok.returncode, 0, ok.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
# Mutate the body alone, then in lockstep with its CPS plan.
        guard = b'call mntProc node' + bytes([10]) + b'if t != 0'
        bypass = guard[:-1] + b'1'
        cases = [
            ('ArchFlow_fhNode', guard, bypass, None, None),
            ('HandlePublic', guard, bypass, b'eq v z (read64 node', b'eq v (lit 0x1) (read64 node'),
            ('HandlePublic', b'call mntProc node', b'call mntProc frame', b'onProc node', b'onProc frame'),
        ]
        for name, a, b, x, y in cases:
            with self.subTest(name=name):
                self.assertIn(a, code)
                body.write_bytes(code.replace(a, b))
                if x:
                    self.assertEqual(plan.count(x), 1)
                flow.write_bytes(plan.replace(x, y) if x else plan)
                profile.write_bytes(pinned)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module FileHandle [0-9a-f]{64}$',
                                         b'module FileHandle ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
