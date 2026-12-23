"""Compare ring description lifetime and refusal paths with Linux."""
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
#include <linux/io_uring.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <sys/uio.h>

static long enter(int fd) {
    return syscall(SYS_io_uring_enter, fd, 0, 0, 0, NULL, 0);
}
#define SHOW(expr) do { errno = 0; long r = (expr); printf("%ld:%d\n", r, errno); } while (0)
int main(void) {
    struct io_uring_params p = {0};
    int fd = syscall(SYS_io_uring_setup, 2, &p);
    if (fd < 0) { perror("setup"); return 1; }
    int alias = dup(fd);
    if (alias < 0 || dup2(fd, alias) != alias || close(fd)) return 2;
    SHOW(enter(fd));
    SHOW(enter(alias));
    unsigned long n = 1;
    struct iovec v = {&n, sizeof n};
    SHOW(read(alias, &n, sizeof n));
    SHOW(write(alias, &n, sizeof n));
    SHOW(pread(alias, &n, sizeof n, 0));
    SHOW(pwrite(alias, &n, sizeof n, 0));
    SHOW(readv(alias, &v, 1));
    SHOW(writev(alias, &v, 1));
    SHOW(lseek(alias, 7, SEEK_SET));
    SHOW(lseek(alias, 0, SEEK_CUR));
    SHOW(enter(alias));
    SHOW(close(alias));
    SHOW(enter(alias));
    return n != 1;
}
'''


class RingDescriptors(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ringfd'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'-1:9\n0:0\n' + (b'-1:22\n' * 2 + b'-1:29\n' * 2) * 2
                         + b'0:0\n0:0\n-1:9\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringfd', binary, '--', '/ringfd'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_rings(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for file in HERE.glob('*.form'):
                shutil.copyfile(file, root / file.name)
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                # The unchanged Fd proof can exceed 30 s under load. Keep the
                # same host timeout as the other descriptor mutation tests.
                return subprocess.run([FORM, '--proof-frame', 'Fd.form', frame],
                                      cwd=root, capture_output=True, timeout=180)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, flow, source, plan in (
                ('HandleCloseChecked', 'SlotFlow', 'kind == 19 goto ringRelease',
                 'eq kind (lit 0x13) (ringClose d finish)'),
                ('HandleTransferChecked', 'FileIOFlow', 'kind != 19 goto ordinaryIO',
                 'eq kind (lit 0x13)\n      (lt pos'),
            ):
                with self.subTest(law=declaration):
                    profile.write_bytes(pinned)
                    for name, before, after in (
                        ('Fd', source, source.replace('19', '20')),
                        (flow, plan, plan.replace('0x13', '0x14')),
                    ):
                        file = HERE / (name + '.form')
                        text = file.read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / file.name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Fd [0-9a-f]{64}$',
                                             b'module Fd ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)
                    shutil.copyfile(HERE / (flow + '.form'), root / (flow + '.form'))


if __name__ == '__main__':
    unittest.main()
