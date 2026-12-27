"""Detached files, monotone seals and mapped-writer interlocks."""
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
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(expr) do { if (!(expr)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(expr, code) CHECK((expr) == -1 && errno == (code))
#define CREATE(name, flags) syscall(SYS_memfd_create, name, flags)
#define ADD(fd, bits) fcntl(fd, F_ADD_SEALS, bits)
#define GET(fd) fcntl(fd, F_GET_SEALS)
int main(void) {
    char name[251], buf[4];
    memset(name, 'x', 250);
    name[250] = 0;
    FAIL(CREATE(name, 0), EINVAL);
    FAIL(CREATE((void *)1, 0), EFAULT);
    FAIL(CREATE((void *)1, 0x80), EINVAL);
    FAIL(CREATE("a", 0x80), EINVAL);
    name[249] = 0;
    int a = CREATE(name, MFD_CLOEXEC);
    CHECK(a >= 0 && fcntl(a, F_GETFD) == FD_CLOEXEC && GET(a) == F_SEAL_SEAL);
    FAIL(ADD(a, 0), EPERM);
    CHECK(write(a, "abc", 3) == 3);
    int b = CREATE("", MFD_ALLOW_SEALING);
    CHECK(b >= 0 && fcntl(b, F_GETFD) == 0 && GET(b) == 0);
    CHECK(fcntl(b, F_GETFL) == 0x8002);
    struct stat sa, sb;
    CHECK(!fstat(a, &sa) && !fstat(b, &sb));
    CHECK(sa.st_ino != sb.st_ino && sa.st_size == 3 && sb.st_size == 0);
    CHECK(sb.st_mode == (S_IFREG | 0777));
    int d = dup(b);
    CHECK(d >= 0 && !ADD(d, 0));
    FAIL(ADD(d, 0x80 | F_SEAL_GROW), EINVAL);
    CHECK(GET(b) == 0 && !ftruncate(b, 8192));
    CHECK(pread(d, buf, 4, 4096) == 4 && !memcmp(buf, "\0\0\0\0", 4));
    CHECK(!ADD(d, F_SEAL_GROW) && !ADD(b, F_SEAL_GROW));
    FAIL(ftruncate(d, 8193), EPERM);
    FAIL(pwrite(b, "z", 1, 8192), EPERM);
    CHECK(!ftruncate(d, 4096) && !ADD(b, F_SEAL_SHRINK));
    CHECK(GET(d) == 6 && !ftruncate(d, 4096));
    FAIL(ftruncate(d, 0), EPERM);
    CHECK(write(b, "done", 4) == 4 && !ADD(d, F_SEAL_WRITE));
    FAIL(write(b, "?", 1), EPERM);
    FAIL(pwrite(d, "?", 1, 0), EPERM);
    CHECK(!ADD(d, F_SEAL_SEAL) && GET(b) == 15 && !close(b));
    FAIL(ADD(d, F_SEAL_WRITE), EPERM);
    CHECK(pread(d, buf, 4, 0) == 4 && !memcmp(buf, "done", 4));
    CHECK(!close(d) && !close(a));
    puts("names flags dup data resize seals ok");

    int f = CREATE("mapped", MFD_ALLOW_SEALING | MFD_CLOEXEC);
    CHECK(f >= 0 && !ftruncate(f, 4096));
    char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, f, 0);
    CHECK(p != MAP_FAILED);
    FAIL(ADD(f, F_SEAL_WRITE | F_SEAL_GROW), EBUSY);
    CHECK(GET(f) == 0 && !ADD(f, F_SEAL_FUTURE_WRITE));
    p[0] = 'k';
    CHECK(pread(f, buf, 1, 0) == 1 && buf[0] == 'k');
    FAIL(pwrite(f, "!", 1, 0), EPERM);
    CHECK(mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, f, 0) == MAP_FAILED && errno == EPERM);
    FAIL(ADD(f, F_SEAL_WRITE), EBUSY);
    CHECK(!munmap(p, 4096) && !ADD(f, F_SEAL_WRITE) && GET(f) == 24);
    CHECK(!ftruncate(f, 0) && !close(f));
    puts("pinned retry future write ok");
    return 0;
}
'''


class Memfd(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def reference(self):
        binary = self.cwd / 'memfd'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((native.returncode, native.stdout),
                         (0, b'names flags dup data resize seals ok\npinned retry future write ok\n'), native.stderr)
        return binary, native.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, oracle = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/memfd', binary, '--', '/memfd'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + oracle +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for peer in HERE.glob('*.form'):
            shutil.copyfile(peer, self.cwd / peer.name)
        profile = self.cwd / 'Architecture.form'
        module = self.cwd / 'MemFile.form'
        plan = self.cwd / 'MemFileFlow.form'
        frame = self.cwd / 'frame'
        baseline, body, flow = profile.read_text(), module.read_text(), plan.read_text()

        def check():
            return subprocess.run([FORM, '--proof-frame', module.name, frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        admitted = check()
        self.assertEqual(admitted.returncode, 0, admitted.stderr)
        original = frame.read_bytes()
        self.assertTrue(original)
        # The final coordinated mutations preserve exact flow equivalence.
        # Only the independently stated safety obligations reject them.
        for declaration, before, after, old, new in (
            ('ArchFlow_memTemp', 'if durable != 0 goto volume', 'if durable == 0 goto volume', None, None),
            ('ArchFlow_memBind', 'if rc == 1 goto ordinary', 'if rc == 0 goto ordinary', None, None),
            ('TempDirectory', 'if durable != 0 goto volume', 'if durable != 1 goto volume',
             'eq durable z (issue', 'eq durable (lit 0x1) (issue'),
            ('TempDirectory', 'vuOpen num dir flags mode', 'vuOpen num dir flags flags',
             'openVolume num dir flags selected', 'openVolume num dir flags flags'),
            ('TempTarget', 'if rc == 1 goto ordinary', 'if rc == 2 goto ordinary',
             'eq rc (lit 0x1)\n    (side', 'eq rc (lit 0x2)\n    (side'),
            ('TempTarget', 'vuBind dst node mode meta', 'vuBind dst node mode node',
             'bindVolume dst node mode meta', 'bindVolume dst node mode node'),
            ('ArchFlow_memName_scan', 'userOk p 1 0', 'userOk p 0 0', None, None),
            ('ArchFlow_memFile', 'store64 node meta 56', 'store64 node meta 48', None, None),
            ('ArchFlow_memSeals', 'kind != 1', 'kind != 2', None, None),
            ('MemCheckedByte', 'userOk p 1 0', 'userOk p 0 0', 'user p one z', 'user p z z'),
            ('MemCommit', 'bits = old | value', 'bits = old ^ value', 'bor old value', 'bxor old value'),
            ('MemCommit', 'writers = load64 meta 24', 'writers = load64 meta 16',
             'read64 meta (lit 0x18)', 'read64 meta (lit 0x10)'),
            ('MemCommit', 'bits = old & 1', 'bits = old & 2', 'band old (lit 0x1)', 'band old (lit 0x2)'),
            ('TempIssue', 'node = call kAlloc 128\nif node == 0 goto exhausted\nbuf = call kAlloc 4096',
             'node = call kAlloc 128\nif node == 1 goto exhausted\nbuf = call kAlloc 4096',
             'eq node z fail', 'eq node (lit 0x1) fail'),
            ('TempIssue', 'if buf == 0 goto exhausted', 'if buf == 1 goto exhausted',
             'eq data z fail', 'eq data (lit 0x1) fail'),
            ('TempIssue', 'store64 node mode 32', 'store64 node mode 16',
             'write64 node (lit 0x20) mode', 'write64 node (lit 0x10) mode'),
            ('TempIssue', 'flags = flags | 0x8000', 'flags = flags | 0x4000',
             'bor flags (lit 0x8000)', 'bor flags (lit 0x4000)'),
            ('TempIssue', 'err = call fdInstall num node flags 0', 'err = call fdInstall num node flags 1',
             'install num node (bor flags (lit 0x8000)) z', 'install num node (bor flags (lit 0x8000)) (lit 0x1)'),
            ('TempIssue', 'grant = flags & 128', 'grant = flags & 64',
             'band flags (lit 0x80)', 'band flags (lit 0x40)'),
            ('TempIssue', 'store64 node info 56', 'store64 node info 48',
             'write64 node (lit 0x38) (plus node', 'write64 node (lit 0x30) (plus node'),
            ('TempSource', 'if v == 128 goto resolve', 'if v == 0 goto resolve',
             'eq tag (lit 0x80) place', 'eq tag z place'),
            ('TempSource', 'if v == 1 goto cross', 'if v == 2 goto cross',
             'eq tag (lit 0x1) cross', 'eq tag (lit 0x2) cross'),
            ('TempSource', 'v = load64 meta 56', 'v = load64 meta 16',
             'read64 info (lit 0x38)', 'read64 info (lit 0x10)'),
            ('TempSource', 'if v == 0 goto missing\nresolve:', 'if v == 1 goto missing\nresolve:',
             'eq count z no place', 'eq count (lit 0x1) no place'),
            ('TempSource', 'nsResolve dir name 1 2', 'nsResolve dir name 1 0',
             'resolve dir name (lit 0x1) (lit 0x2)', 'resolve dir name (lit 0x1) z'),
            ('TempSource', 'if rc != 0 goto done\n# Only success', 'if rc == 0 goto done\n# Only success',
             'eq rc z (write64 info z z (ret rc)) (ret rc)', 'eq rc z (ret rc) (write64 info z z (ret rc))'),
            ('TempSource', 'store64 meta 0\ndone:', 'store64 meta 128\ndone:',
             'write64 info z z', 'write64 info z (lit 0x80)'),
            ('TempTarget', 'if v != 0 goto exists', 'if v != 1 goto exists',
             'eq entry z', 'eq entry (lit 0x1)'),
            ('TempTarget', 'call nsInside p dst', 'call nsInside dst p',
             'inside persist dst', 'inside dst persist'),
            ('TempTarget', 'v = call nsReserved dst\nif v != 0', 'v = call nsReserved dst\nif v != 1',
             'eq sealed z', 'eq sealed (lit 0x1)'),
            ('TempTarget', 'p = p + 8192', 'p = p + 4096',
             'plus buffers (lit 0x2000)', 'plus buffers (lit 0x1000)'),
            ('TempTarget', 'v = v & 0xf0c0', 'v = v & 0xf040',
             'band perms (lit 0xf0c0)', 'band perms (lit 0xf040)'),
            ('TempTarget', 'hardCommit dst node mode meta', 'hardCommit dst node mode node',
             'commit dst node mode meta', 'commit dst node mode node'),
            ('TempDirectory', 'ok != 0x4000', 'ok != 0x8000',
             '0xf000)) (lit 0x4000)', '0xf000)) (lit 0x8000)'),
            ('TempDirectory', 'field & 0xc0', 'field & 0x80',
             'band bits (lit 0xc0)', 'band bits (lit 0x80)'),
            ('TempDirectory', 'if ok != 0 goto denied', 'if ok != 1 goto denied',
             'eq seal z', 'eq seal (lit 0x1)'),
            ('TempDirectory', 'call nsInside field p', 'call nsInside p field',
             'inside persist path', 'inside path persist'),
            ('TempDirectory', 'field = field ^ 511', 'field = field ^ 255',
             'bxor mask (lit 0x1ff)', 'bxor mask (lit 0xff)'),
            ('MemWritable', 'seals & 24', 'seals & 8', 'band seals (lit 0x18)', 'band seals (lit 0x8)'),
            ('MemResizable', 'seals & 4', 'seals & 2', 'band seals (lit 0x4)', 'band seals (lit 0x2)'),
            ('MemResizable', 'aliases != 0', 'aliases != 1', 'eq aliases z', 'eq aliases (lit 0x1)'),
        ):
            with self.subTest(change=after):
                self.assertEqual(body.count(before), 1)
                module.write_text(body.replace(before, after))
                if old:
                    self.assertEqual(flow.count(old), 1)
                plan.write_text(flow.replace(old, new) if old else flow)
                profile.write_text(baseline)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(r'(?m)^module MemFile [0-9a-f]{64}$',
                                         'module MemFile ' + digest[1].decode(), baseline)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertIn(f'declaration {declaration} failed type checking'.encode(), rejected.stderr)
                self.assertEqual(frame.read_bytes(), original)


if __name__ == '__main__':
    unittest.main()
