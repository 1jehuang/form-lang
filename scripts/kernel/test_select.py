"""Compare the fourth syscall argument (exceptfds in R10) with Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

static void probe(long nr, unsigned long *r, unsigned long *w, unsigned long *x) {
    long zero[2] = {0};  // timeval and timespec coincide for zero on x86-64
    errno = 0;
    long rc = syscall(nr, 256, r, w, x, zero, NULL);
    printf("%ld %d", rc, errno);
    unsigned long *sets[] = {r, w, x};
    for (int i = 0; i < 3; ++i)
        if (sets[i] && sets[i] != (void *)1)
            for (int j = 0; j < 4; ++j) printf(" %lx", sets[i][j]);
    puts("");
}
int main(void) {
    int p[2];
    if (pipe(p) || p[0] != 3 || p[1] != 4 || write(p[1], "a", 1) != 1) return 1;
    if (dup2(p[0], 255) != 255) return 2;
    long calls[] = {SYS_select, SYS_pselect6};
    for (int i = 0; i < 2; ++i) {
        unsigned long r[4] = {8}, w[4] = {16}, x[4] = {8, 0, 0, 1UL << 63};
        probe(calls[i], r, w, x);
        probe(calls[i], NULL, NULL, NULL);
        probe(calls[i], NULL, NULL, (void *)1);
        x[3] = 1UL << 62;  // closed fd 254: EBADF observes copy-in
        probe(calls[i], NULL, NULL, x);
    }
}
'''


class Select(unittest.TestCase):
    def test_linux_abi(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'select'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, 2 * (b'2 0 8 0 0 0 10 0 0 0 0 0 0 0\n0 0\n-1 14\n'
                                      b'-1 9 0 0 0 4000000000000000\n'))
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/select', binary, '--', '/select'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
