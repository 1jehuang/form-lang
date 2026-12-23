"""Queue alias close and inode ioctl path filtering: native differential and coordinated mutation tests."""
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
#include <signal.h>
#include <sys/syscall.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(x,e) do { errno = 0; CHECK((x) == -1 && errno == (e)); } while (0)
int main(void) {
    char name[48];
    snprintf(name, sizeof name, "formnotice%d", getpid());
    long limits[8] = {0, 2, 32};
    int q = syscall(SYS_mq_open, name, O_CREAT|O_EXCL|O_RDWR, 0600, limits);
    CHECK(q >= 0);
    CHECK(!syscall(SYS_mq_unlink, name));
    int alias = dup(q);
    CHECK(alias >= 0);
    struct sigevent ev = {.sigev_notify = SIGEV_NONE};
    CHECK(!syscall(SYS_mq_notify, q, &ev));
    FAIL(syscall(SYS_mq_notify, alias, &ev), EBUSY);
    CHECK(!close(alias));
    CHECK(!syscall(SYS_mq_notify, q, &ev));
    alias = dup(q);
    CHECK(alias >= 0 && dup2(q, alias) == alias);
    CHECK(!syscall(SYS_mq_notify, q, &ev));
    CHECK(!close(alias) && !close(q));
    int path = open("/", O_PATH);
    CHECK(path >= 0);
    FAIL(ioctl(path, 0x80086601UL, (void *)1), EBADF);
    FAIL(ioctl(path, 0x40086602UL, (void *)1), EBADF);
    CHECK(!close(path));
    puts("noticeflagsfd");
    return 0;
}
'''

class NoticeFlagsFD(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'noticeflagsfd'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'noticeflagsfd\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/noticeflagsfd', binary, '--', '/noticeflagsfd'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=180)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Fd.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=180)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = (
            ('Fd', 'Slot', 'fdAssign', 'NoticeCloseChecked',
             'refs != 15 goto releaseOld', 'refs != 14 goto releaseOld',
             'kind (lit 0xf) (flush old', 'kind (lit 0xe) (flush old'),
            ('Fd', 'Fd', 'fdCall_controlIO', 'FlagsRouteChecked',
             '0x80086601 goto inodeFlags', '0x80086602 goto inodeFlags',
             '0x80086601) flags', '0x80086602) flags'),
        )
        for module, flow, segment, law, before, after, old, new in cases:
            source = self.cwd / (module + '.form')
            plan = self.cwd / (flow + 'Flow.form')
            code, model = source.read_text(), plan.read_text()

            self.assertEqual(code.count(before), 1)
            self.assertEqual(model.count(old), 1)
            source.write_text(code.replace(before, after))
            for coordinated in (False, True):
                with self.subTest(before=before, coordinated=coordinated):
                    if coordinated:
                        plan.write_text(model.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)


if __name__ == '__main__':
    unittest.main()
