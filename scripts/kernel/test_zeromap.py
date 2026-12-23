"""Device mmap differential and paired repinned guard mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static void failure(void *addr, int flags, int fd, off_t offset) {
    void *p = mmap(addr, 4096, 3, flags, fd, offset);
    printf("%d ", p == MAP_FAILED ? errno : 0);
}

int main(void) {
    int r = open("/dev/zero", O_RDONLY);
    int w = open("/dev/zero", O_WRONLY);
    int rw = open("/dev/zero", O_RDWR);
    int full = open("/dev/full", O_RDWR);
    if (r < 0 || w < 0 || rw < 0 || full < 0) return 1;
    unsigned char *p = mmap(NULL, 4096, 3, MAP_PRIVATE, r, 4096);
    unsigned char *s = mmap(NULL, 4096, 3, MAP_SHARED, rw, 0);
    unsigned char *t = mmap(NULL, 4096, 3, MAP_SHARED, rw, 0);
    unsigned char *u = mmap(NULL, 4096, 1, MAP_SHARED, r, 0);
    if (p == MAP_FAILED || s == MAP_FAILED || t == MAP_FAILED || u == MAP_FAILED) return 2;
    if (*p || *s || *t || *u || s[4095]) return 3;
    *p = 9;
    *s = 7;
    failure(p, MAP_FIXED | MAP_SHARED, r, 0);
    failure(NULL, MAP_PRIVATE, w, 0);
    failure(NULL, MAP_SHARED, w, 0);
    failure(NULL, MAP_PRIVATE, full, 0);
    failure(NULL, MAP_SHARED, full, 0);
    failure(NULL, MAP_PRIVATE, r, 1);
    failure(NULL, MAP_SHARED, -1, 0);
    close(r); close(w); close(rw); close(full);
    if (mprotect(u, 4096, 3) == 0) return 4;
    printf("%d\n", errno);
    pid_t child = fork();
    if (child < 0) return 5;
    if (!child) {
        if (*p != 9 || *s != 7 || *t || *u) _exit(1);
        *p = 10;
        *s = 8;
        _exit(0);
    }
    int status;
    if (waitpid(child, &status, 0) != child || status) return 6;
    printf("%d %d %d %d\n", *p, *s, *t, *u);
    return munmap(p, 4096) || munmap(s, 4096) || munmap(t, 4096) || munmap(u, 4096);
}
'''


class ZeroMap(unittest.TestCase):
    def test_linux_abi(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'zeromap'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'13 13 13 19 19 22 9 13\n9 8 0 0\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/zeromap', binary, '--', '/zeromap'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_zero(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Memory', 'Frame', 'HeapFlow', 'MapFlow', 'VmaGuardLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Memory.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for old, new, guard, change in (
                ('t == 17 goto zero', 't == 18 goto zero', 'eq kind (lit 0x11)', 'eq kind (lit 0x12)'),
                ('count == 1 goto denied', 'count == 0 goto denied',
                 'eq access (lit 0x1)', 'eq access (lit 0x0)'),
                ('if count == 2 goto writable', 'if count == 0 goto writable',
                 'eq access (lit 0x2)', 'eq access (lit 0x0)'),
                ('replace src 0', 'replace 0 0', '(sharedMap e)', '(sharedMap z)'),
                ('off != 0 goto unsupported', 'off != 1 goto unsupported',
                 'route (eq off z', 'route (eq off (lit 0x1)'),
            ):
                with self.subTest(old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Memory.form', old, new), ('MapFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Memory [0-9a-f]{64}$',
                                             b'module Memory ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = b'declaration ZeroAdmissionChecked failed type checking\n'
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
