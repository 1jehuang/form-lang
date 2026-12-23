"""Compare level-triggered PTY readiness with native x86-64 Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>

static void sample(int fd, int events, int timeout) {
    struct pollfd p = {fd, events, 0};
    int n = poll(&p, 1, timeout);
    printf("%d %x\n", n, p.revents);
}

int main(void) {
    int flags = O_RDWR | O_NONBLOCK | O_NOCTTY;
    int m = posix_openpt(flags);
    char path[128], buf[4];
    if (m < 0 || grantpt(m) || unlockpt(m) || ptsname_r(m, path, sizeof path)) return 1;
    int s = open(path, flags);
    if (s < 0) return 2;
    int all = POLLIN | POLLRDNORM | POLLOUT | POLLWRNORM;
    sample(m, all, 0);
    sample(s, all, 0);
    if (write(m, "x", 1) != 1) return 3;
    sample(m, POLLIN, 1000);
    sample(m, all, 0);
    sample(s, POLLIN, 0);
    if (write(m, "\n", 1) != 1) return 4;
    sample(s, POLLIN, 1000);
    sample(s, all, 0);
    if (read(s, buf, sizeof buf) != 2) return 5;
    sample(s, all, 0);
    if (close(m)) return 6;
    sample(s, 0, 0);
    sample(s, all, 0);
    return close(s);
}
'''


class TtyProof(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_guard(self):
        for coordinated in (False, True):
            with self.subTest(coordinated=coordinated):
                baseline = self._valid_frame('Poll')
                proc = self.cwd / 'Poll.form'
                proc.write_text(proc.read_text().replace('21 goto ttyFd', '22 goto ttyFd'))
                if coordinated:
                    flow = self.cwd / 'PollFlow.form'
                    flow.write_text(flow.read_text().replace('0x15) (tty', '0x16) (tty'))
                self._assert_repinned_rejected(baseline, b'HandleReadinessChecked' if coordinated
                                               else b'ArchFlow_fdReady')


class TtyPoll(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'ttypoll'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=PROBE.encode(), check=True, timeout=30)
        self.native = subprocess.check_output([self.binary], cwd=tmp.name, timeout=30)

    def test_native(self):
        self.assertEqual(self.native, b'1 104\n1 104\n1 1\n1 145\n0 0\n1 1\n1 145\n1 104\n1 18\n1 15d\n')

    def test_guest(self):
        binary, native = self.binary, self.native
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttypoll', binary, '--', '/ttypoll'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
