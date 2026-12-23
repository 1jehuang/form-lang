"""Ring mmap differential and paired repinned guard mutations."""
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
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <linux/io_uring.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static int attempt(int fd, size_t n, int flags, off_t off) {
    void *p = mmap(NULL, n, 3, flags, fd, off);
    if (p == MAP_FAILED) return errno;
    munmap(p, n);
    return 0;
}

int main(int argc, char **argv) {
    struct io_uring_params p = {0};
    int fd = syscall(SYS_io_uring_setup, 8, &p);
    if (fd < 0) { perror("setup"); return 77; }
    if (!(p.features & IORING_FEAT_SINGLE_MMAP)) return 1;
    size_t n = p.sq_off.array + 4 * p.sq_entries;
    size_t c = p.cq_off.cqes + sizeof(struct io_uring_cqe) * p.cq_entries;
    if (c > n) n = c;
    size_t m = sizeof(struct io_uring_sqe) * p.sq_entries;
    int flags = MAP_SHARED | MAP_POPULATE;
    char *a = mmap(NULL, n, 3, flags, fd, IORING_OFF_SQ_RING);
    char *b = mmap(NULL, n, 3, MAP_SHARED_VALIDATE, fd, IORING_OFF_CQ_RING);
    volatile char *s = mmap(NULL, m, 3, flags, fd, IORING_OFF_SQES);
    if (a == MAP_FAILED || b == MAP_FAILED || s == MAP_FAILED) return 2;
    if (*(unsigned *)(a+p.sq_off.ring_entries) != 8 ||
        *(unsigned *)(b+p.cq_off.ring_entries) != 16) return 3;
    if (attempt(fd, n, flags, 0x40000000) != EINVAL) return 4;
    // One-page limits and private rejection are guest policy.
    if (argc > 1) {
        if (attempt(fd, 4097, flags, 0) != EINVAL ||
            attempt(fd, 4097, flags, IORING_OFF_SQES) != EINVAL ||
            attempt(fd, n, MAP_PRIVATE, 0) != EINVAL) return 5;
        if (attempt(-1, n, flags | MAP_ANONYMOUS, 0) != EOPNOTSUPP) return 6;
    }
    close(fd);
    *(volatile unsigned *)(a+p.sq_off.array) = 7;
    s[0] = 31;
    if (*(volatile unsigned *)(b+p.sq_off.array) != 7 || s[0] != 31) return 7;
    if (munmap(a,n) || munmap(b,n) || munmap((void *)s,m)) return 8;
    puts("ring mappings ok");
    return 0;
}
"""


class RingMap(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ringmap'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        result = subprocess.run([self.probe()], capture_output=True, timeout=30)
        if result.returncode == 77:
            self.skipTest(result.stderr.decode())
        self.assertEqual((result.returncode, result.stdout), (0, b'ring mappings ok\n'))

    def test_guest(self):
        binary = self.probe()
        native = b'ring mappings ok\n'
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringmap', binary, '--', '/ringmap', 'strict'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_ring(self):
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
            for old, new, guard, change, law in (
                ('t == 19 goto ring', 't == 18 goto ring', 'eq kind (lit 0x13)', 'eq kind (lit 0x12)', 'ZeroAdmissionChecked'),
                ('t == 0 goto invalid\nerr = call ringMap', 't != 0 goto invalid\nerr = call ringMap',
                 'z invalid (ring a n prot replace e off complete)', 'z (ring a n prot replace e off complete) invalid', 'ZeroAdmissionChecked'),
                ('replace src off', 'replace src 0', 'replace e off complete', 'replace e z complete', 'ZeroAdmissionChecked'),
                ('flags & 0x8000', 'flags & 0x4000', 'band flags (lit 0x8000)', 'band flags (lit 0x4000)', 'ZeroAdmissionChecked'),
                ('0x12d833', '0x125833', 'band flags (lit 0x12d833)', 'band flags (lit 0x125833)', 'mapPrefixChecked'),
                ('t > 3 goto unsupported', 't > 4 goto unsupported', 'lt (lit 0x3) kind', 'lt (lit 0x4) kind', 'mapPrefixChecked'),
            ):
                with self.subTest(old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Memory.form', old, new), ('MapFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 2 if before == 'flags & 0x8000' else 1)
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
                    expected = f'declaration {law} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
