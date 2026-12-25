"""Compare read-only proc snapshot readiness with native x86-64 Linux."""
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

static void probe(int fd) {
    sample(fd, 0x7fff, 0);
    sample(fd, POLLIN | POLLRDNORM, 0);
    sample(fd, POLLOUT | POLLWRNORM, 0);
    sample(fd, POLLPRI, 0);
    sample(fd, 0, 0);
}

int main(void) {
    char buf[128];
    int fd = open("/proc/self/comm", O_RDONLY);
    if (fd < 0) return 1;
    probe(fd);
    if (read(fd, buf, sizeof buf) <= 0 || read(fd, buf, sizeof buf) != 0) return 2;
    probe(fd);
    return close(fd);
}
'''


class ProcProof(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_guard(self):
        self.healthy_outputs = {}
        for coordinated in (False, True):
            with self.subTest(coordinated=coordinated):
                baseline = self._valid_frame('Poll')
                proc = self.cwd / 'Poll.form'
                self.assertEqual(proc.read_text().count('call procEvent desc 0'), 1)
                proc.write_text(proc.read_text().replace('call procEvent desc 0', 'call procEvent desc 1'))
                if coordinated:
                    flow = self.cwd / 'PollFlow.form'
                    peek = 'mount desc (lit 0x0) finish'
                    self.assertEqual(flow.read_text().count(peek), 1)
                    flow.write_text(flow.read_text().replace(peek, 'mount desc (lit 0x1) finish'))
                self._assert_repinned_rejected(baseline, b'ProcPollChecked' if coordinated
                                               else b'ArchFlow_fdReady')


class ProcPoll(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'procpoll'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=PROBE.encode(), check=True, timeout=30)
        self.native = subprocess.check_output([self.binary], cwd=tmp.name, timeout=30)

    def test_native(self):
        self.assertEqual(self.native, b'1 145\n1 41\n1 104\n0 0\n0 0\n' * 2)

    def test_guest(self):
        binary, native = self.binary, self.native
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procpoll', binary, '--', '/procpoll'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
