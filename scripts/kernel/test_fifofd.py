"""Named FIFO open description and pipe control regressions."""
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
#include <fcntl.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
int main(void) {
    char c = 0;
    int n = -1, p[2];
    CHECK(syscall(SYS_mknodat, AT_FDCWD, "fifo", S_IFIFO|0600, 0) == 0);
    ERR(open("fifo", O_WRONLY|O_NONBLOCK), ENXIO);
    int r = open("fifo", O_RDONLY|O_NONBLOCK);
    CHECK(r >= 0 && read(r, &c, 1) == 0);
    int w = open("fifo", O_WRONLY|O_NONBLOCK);
    CHECK(w >= 0);
    int alias = dup(w);
    CHECK(alias >= 0 && close(w) == 0);
    ERR(read(r, &c, 1), EAGAIN);
    ERR(read(alias, &c, 1), EBADF);
    ERR(write(r, "!", 1), EBADF);
    CHECK(write(alias, "xy", 2) == 2);
    CHECK(ioctl(r, FIONREAD, &n) == 0 && n == 2);
    ERR(ioctl(alias, FIONREAD, (void *)1), EFAULT);
    ERR(lseek(r, 0, SEEK_SET), ESPIPE);
    ERR(pread(r, &c, 1, 0), ESPIPE);
    ERR(pwrite(alias, "!", 1, 0), ESPIPE);
    ERR(ftruncate(alias, 0), EINVAL);
    ERR(fsync(alias), EINVAL);
    ERR(fdatasync(r), EINVAL);
    int size = fcntl(r, F_GETPIPE_SZ);
    CHECK(size >= 4096 && size == fcntl(alias, F_GETPIPE_SZ));
    CHECK(read(r, &c, 1) == 1 && c == 'x');
    CHECK(ioctl(alias, FIONREAD, &n) == 0 && n == 1);
    CHECK(close(alias) == 0);
    CHECK(read(r, &c, 1) == 1 && c == 'y');
    CHECK(read(r, &c, 1) == 0 && close(r) == 0);
    CHECK(unlink("fifo") == 0 && pipe(p) == 0);
    CHECK(fcntl(p[0], F_GETPIPE_SZ) == fcntl(p[1], F_GETPIPE_SZ));
    CHECK(fcntl(p[0], F_GETPIPE_SZ) >= 4096);
    puts("fifo fd ok");
}
'''


def native(root):
    binary = root / 'probe'
    subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                   input=PROBE.encode(), check=True, timeout=30)
    return binary, subprocess.check_output([binary], cwd=root, timeout=30)


class FifoFd(unittest.TestCase):
    def test_linux(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary, expected = native(Path(tmp))
            self.assertEqual(expected, b'fifo fd ok\n')
            for backend in ('--kvm', '--tcg'):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe'],
                                        cwd=tmp, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_guards(self):
        from test_machine import FormArchitecture

        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            self.healthy_outputs = {}
            for module, flow, source, plan, law in (
                ('Fd', 'SlotFlow', '23 goto fifoRelease', '0x17) (fifoClose d', 'HandleCloseChecked'),
                ('Device', 'FileIOFlow', '23 goto pipeIO', '0x17) (route pipe)', 'HandleTransferChecked'),
                ('Fd', 'FdFlow', 'truncate:\nif kind == 23', 'let resizeFile := eq kind (lit 0x17)', 'FifoMetaChecked'),
                ('Fd', 'FdFlow', '23 goto buffered', '0x17) buffered', 'FifoCountChecked'),
                ('Fd', 'FdFlow', '23 goto badPipe', '0x17) capacity', 'PipeCapacityChecked'),
            ):
                with self.subTest(law=law):
                    baseline = FormArchitecture._valid_frame(self, module)
                    for name, before, after in (
                        (module, source, source.replace('23', '24')),
                        (flow, plan, plan.replace('0x17', '0x18')),
                    ):
                        path = self.cwd / (name + '.form')
                        text = path.read_text()
                        self.assertEqual(text.count(before), 1)
                        path.write_text(text.replace(before, after))
                    FormArchitecture._assert_repinned_rejected(self, baseline, law.encode())


if __name__ == '__main__':
    unittest.main()
