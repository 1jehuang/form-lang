"""Compare level-triggered ring readiness with native x86-64 Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <linux/io_uring.h>
#include <poll.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static void sample(int fd, short events) {
    struct pollfd p = {fd, events, 0};
    int n = poll(&p, 1, 0);
    printf("%d %x\n", n, p.revents);
}
int main(void) {
    struct io_uring_params p = {0};
    int fd = syscall(SYS_io_uring_setup, 1, &p);
    if (fd < 0 || !(p.features & IORING_FEAT_SINGLE_MMAP)) return 1;
    char *r = mmap(NULL, 4096, 3, MAP_SHARED, fd, IORING_OFF_SQ_RING);
    struct io_uring_sqe *sq = mmap(NULL, 4096, 3, MAP_SHARED, fd, IORING_OFF_SQES);
    if (r == MAP_FAILED || sq == MAP_FAILED) return 2;
    const short all = POLLIN | POLLRDNORM | POLLOUT | POLLWRNORM;
    sample(fd, all);
    sample(fd, POLLIN);
    sq[0] = (struct io_uring_sqe){.opcode=IORING_OP_NOP, .fd=-1, .user_data=42};
    *(unsigned *)(r + p.sq_off.array) = 0;
    __atomic_store_n((unsigned *)(r + p.sq_off.tail), 1, __ATOMIC_RELEASE);
    sample(fd, all);
    if (syscall(SYS_io_uring_enter, fd, 1, 1, IORING_ENTER_GETEVENTS, NULL, 0) != 1) return 3;
    sample(fd, all);
    sample(fd, POLLIN);
    struct io_uring_cqe *cq = (void *)(r + p.cq_off.cqes);
    if (__atomic_load_n((unsigned *)(r + p.cq_off.tail), __ATOMIC_ACQUIRE) != 1 ||
        cq->user_data != 42 || cq->res != 0) return 4;
    __atomic_store_n((unsigned *)(r + p.cq_off.head), 1, __ATOMIC_RELEASE);
    sample(fd, all);
    sample(fd, POLLIN);
    return close(fd);
}
'''


class RingProof(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_guard(self):
        for coordinated in (False, True):
            with self.subTest(coordinated=coordinated):
                baseline = self._valid_frame('Poll')
                proc = self.cwd / 'Poll.form'
                proc.write_text(proc.read_text().replace('19 goto ringFd', '20 goto ringFd'))
                if coordinated:
                    flow = self.cwd / 'PollFlow.form'
                    flow.write_text(flow.read_text().replace('0x13) (ring', '0x14) (ring'))
                self._assert_repinned_rejected(baseline, b'HandleReadinessChecked' if coordinated
                                               else b'ArchFlow_fdReady')


class RingPoll(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'ringpoll'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=PROBE.encode(), check=True, timeout=30)
        self.native = subprocess.check_output([self.binary], cwd=tmp.name, timeout=30)

    def test_native(self):
        self.assertEqual(self.native, b'1 104\n0 0\n0 0\n1 145\n1 1\n1 104\n0 0\n')

    def test_guest(self):
        binary, native = self.binary, self.native
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ringpoll', binary, '--', '/ringpoll'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
