"""Canonical descriptor reopen, native path comparison and repinned proof checks."""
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
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x, e) CHECK((x) == -1 && errno == (e))
static char path[64];
static void select_fd(int fd) {
    snprintf(path, sizeof path, "/proc/self/fd/%d", fd);
}
static long scoped(int dir, unsigned flags, unsigned resolve) {
    unsigned long how[] = {flags, 0, resolve};
    return syscall(437, dir, path, how, sizeof how);
}
int main(int argc, char **argv) {
    (void)argv;
    int guest = argc > 1;
    char buf[8], bad[64];
    struct stat st;
    int src = open("item", O_CREAT|O_EXCL|O_RDWR|O_APPEND, 0600);
    CHECK(src >= 0 && write(src, "abcd", 4) == 4);
    select_fd(src);
    int fd = open(path, O_RDONLY|O_CLOEXEC);
    CHECK(fd >= 0 && fd != src && fcntl(fd, F_GETFD) == FD_CLOEXEC);
    CHECK(!(fcntl(fd, F_GETFL) & O_APPEND));
    CHECK(read(fd, buf, 2) == 2 && !memcmp(buf, "ab", 2));
    CHECK(lseek(src, 0, SEEK_CUR) == 4 && !close(src));
    ERROR(open(path, O_RDONLY), ENOENT);
    CHECK(read(fd, buf, 2) == 2 && !memcmp(buf, "cd", 2));
    int h = open("item", O_PATH|O_CLOEXEC);
    CHECK(h == src);
    snprintf(bad, sizeof bad, "/proc/self/fd/0%d", h);
    ERROR(open(bad, O_RDONLY), ENOENT);
    ERROR(open(path, O_NOFOLLOW|O_TRUNC|O_WRONLY), ELOOP);
    ERROR(open(path, O_CREAT|O_EXCL|O_WRONLY|O_TRUNC, 0600), EEXIST);
    ERROR(open(path, O_DIRECTORY), ENOTDIR);
    ERROR(open(path, O_PATH|O_DIRECTORY), ENOTDIR);
    ERROR(scoped(AT_FDCWD, O_WRONLY|O_TRUNC, 2), ELOOP);
    ERROR(scoped(AT_FDCWD, O_PATH, 4), ELOOP);
    ERROR(scoped(AT_FDCWD, O_RDONLY, 8), EXDEV);
    int root = open("/", O_PATH|O_DIRECTORY);
    CHECK(root >= 0);
    ERROR(scoped(root, O_RDONLY, 16), EXDEV);
    CHECK(!close(root));
    int proc = open("/proc/self/fd", O_PATH|O_DIRECTORY);
    CHECK(proc >= 0);
    int relative = openat(proc, strrchr(path, '/') + 1, O_RDONLY);
    CHECK(relative >= 0 && read(relative, buf, 1) == 1 && buf[0] == 'a');
    CHECK(!close(relative) && !close(proc));
    if (guest) {
        /* This kernel has no synthetic link vnode or cached magic walk. */
        ERROR(open(path, O_PATH|O_NOFOLLOW), ELOOP);
        ERROR(scoped(AT_FDCWD, O_RDONLY, 32), EAGAIN);
    }
    CHECK(!fstat(fd, &st) && st.st_size == 4);
    int pathfd = scoped(AT_FDCWD, O_PATH, 0);
    CHECK(pathfd >= 0 && fcntl(pathfd, F_GETFL) == O_PATH);
    CHECK(!close(h));
    select_fd(pathfd);
    CHECK(!symlink(path, "ref"));
    int writer = open("ref", O_WRONLY|O_TRUNC);
    CHECK(writer >= 0 && !fstat(fd, &st) && st.st_size == 0);
    CHECK(write(writer, "z", 1) == 1 && !close(writer));
    CHECK(lseek(fd, 0, SEEK_CUR) == 4 && !close(fd));
    CHECK(!unlink("item"));
    if (guest) {
        ERROR(open(path, O_RDONLY), ENOENT);
        int replacement = open("item", O_CREAT|O_EXCL|O_WRONLY, 0600);
        CHECK(replacement >= 0 && !close(replacement));
        ERROR(open(path, O_RDONLY), ENOENT);
    }
    CHECK(!close(pathfd));
    int dir = open(".", O_PATH|O_DIRECTORY);
    CHECK(dir >= 0);
    select_fd(dir);
    ERROR(open(path, O_WRONLY), EISDIR);
    int copy = open(path, O_RDONLY|O_DIRECTORY);
    CHECK(copy >= 0 && !close(dir));
    fd = openat(copy, "new", O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(fd >= 0 && !close(fd) && !close(copy));
    if (guest) {
        int p[2];
        CHECK(!pipe(p));
        select_fd(p[0]);
        ERROR(open(path, O_RDONLY|O_NONBLOCK), ENOENT);
        CHECK(!close(p[0]) && !close(p[1]));
        h = open("ref", O_PATH|O_NOFOLLOW);
        CHECK(h >= 0);
        select_fd(h);
        ERROR(open(path, O_PATH), ENOENT);
        CHECK(!close(h));
        h = open("/proc/self/status", O_PATH);
        CHECK(h >= 0);
        select_fd(h);
        fd = open(path, O_RDONLY);
        CHECK(fd >= 0 && read(fd, buf, 5) == 5 && !memcmp(buf, "Name:", 5));
        CHECK(!close(fd) && !close(h));
    }
    puts("procfdopen ok");
    return 0;
}
'''


class ProcFdOpen(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'procfdopen ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe', 'strict'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        source, plans = self.cwd / 'Open.form', self.cwd / 'OpenFlow.form'
        how = self.cwd / 'OpenHowFlow.form'
        code, flow, fields = source.read_text(), plans.read_text(), how.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Open.form', frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Change executable and plan together, keeping the independent laws.
        for failed, old, new, pair in [
            ('ApiOpenChecked', 'call statIndex canon', 'call statIndex mode',
             ('indexOf canon', 'indexOf mode')),
            ('ApiOpenChecked', 'if check < FD_MAX goto reopen', 'if check < 255 goto reopen',
             ('lt i (lit 0x100)', 'lt i (lit 0xff)')),
            ('HowScopeChecked', 'fdOpen dir b flags mode v', 'fdOpen dir b flags mode 0',
             ('openFile dir b flags mode policy', 'openFile dir b flags mode z')),
            ('WalkScopeChecked', 'scope = scope & 31', 'scope = scope & 30',
             ('band policy (lit 0x1f)', 'band policy (lit 0x1e)')),
            ('WalkScopeChecked', 'access = scope', 'access = 0',
             ('jlookup slot p f mode policy', 'jlookup slot p f mode z')),
            ('ReopenChecked', 'call statHandle check', 'call statHandle num',
             ('live i (fun', 'live num (fun')),
            ('ReopenChecked', 'if check == 0 goto missing', 'if check == 1 goto missing',
             ('eq entry z missing', 'eq entry (lit 0x1) missing')),
            ('ReopenChecked', 'node = load64 check', 'node = load64 check 8',
             ('read64 entry z', 'read64 entry (lit 0x8)')),
            ('ReopenChecked', 'if canon == 0 goto missing', 'if canon == 1 goto missing',
             ('eq name z missing', 'eq name (lit 0x1) missing')),
            ('ReopenChecked', 'if check != node goto missing', 'if check != num goto missing',
             ('eq linked target guarded', 'eq linked num guarded')),
            ('ReopenChecked', 'if check == 0xc0 goto exists', 'if check == 0x80 goto exists',
             ('(lit 0xc0) (fail 0x11)', '(lit 0x80) (fail 0x11)')),
            ('ReopenChecked', 'flags & 0x20000\nif bits != 0 goto looped',
             'flags & 0x10000\nif bits != 0 goto looped',
             ('band options (lit 0x20000)', 'band options (lit 0x10000)')),
            ('ReopenChecked', 'access & 6', 'access & 4',
             ('band policy (lit 0x6)', 'band policy (lit 0x4)')),
            ('ReopenChecked', 'access & 25', 'access & 9',
             ('band policy (lit 0x19)', 'band policy (lit 0x9)')),
            ('ReopenChecked', 'access != 0 goto retryMagic', 'access != 32 goto retryMagic',
             ('eq policy z typed', 'eq policy (lit 0x20) typed')),
            ('ReopenChecked', 'bits != 0x8000 goto missing', 'bits != 0xa000 goto missing',
             ('eq t (lit 0x8000)', 'eq t (lit 0xa000)')),
            ('ReopenChecked', 'bits == 0x4000 goto ordinaryHandle', 'bits == 0x1000 goto ordinaryHandle',
             ('eq t (lit 0x4000)', 'eq t (lit 0x1000)')),
            ('ReopenChecked', 'bits == 0 goto existing', 'bits == 1 goto existing',
             ('0x200000)) z (jexisting', '0x200000)) (lit 0x1) (jexisting')),
            ('ArchFlow_fdOpen_reopen', 'call statHandle check', 'call statHandle flags', None),
        ]:
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 1, old)
                source.write_text(code.replace(old, new))
                plans.write_text(flow)
                how.write_text(fields)
                if pair:
                    plan = how if failed == 'HowScopeChecked' else plans
                    data = plan.read_text()
                    self.assertEqual(data.count(pair[0]), 1)
                    plan.write_text(data.replace(*pair))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {failed} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
