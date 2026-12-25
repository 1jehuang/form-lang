"""Compare ring description lifetime and refusal paths with Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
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
        from test_machine import FormArchitecture

        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            self.healthy_outputs = {}
            for module, law, flow, source, plan in (
                ('Fd', 'HandleCloseChecked', 'SlotFlow', 'kind == 19 goto ringRelease',
                 'eq kind (lit 0x13) (ringClose d finish)'),
                ('Device', 'HandleTransferChecked', 'FileIOFlow', 'kind != 19 goto ordinaryIO',
                 'eq kind (lit 0x13)\n      (lt pos'),
            ):
                with self.subTest(law=law):
                    baseline = FormArchitecture._valid_frame(self, module)
                    for name, before, after in (
                        (module, source, source.replace('19', '20')),
                        (flow, plan, plan.replace('0x13', '0x14')),
                    ):
                        path = self.cwd / (name + '.form')
                        text = path.read_text()
                        self.assertEqual(text.count(before), 1)
                        path.write_text(text.replace(before, after))
                    FormArchitecture._assert_repinned_rejected(self, baseline, law.encode())


if __name__ == '__main__':
    unittest.main()
