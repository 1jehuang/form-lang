"""Forked priority batch on an unlinked POSIX queue."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <mqueue.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

static int publish(mqd_t q, int done) {
    CHECK(!mq_send(q, "normal", 6, 1));
    CHECK(!mq_send(q, "urgent", 6, 9));
    CHECK(!mq_send(q, "retry", 5, 9));
    CHECK(mq_send(q, "overflow", 8, 10) == -1 && errno == EAGAIN);
    struct pollfd p = {q, POLLIN | POLLOUT, 0};
    CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLIN);
    CHECK(!mq_close(q));
    CHECK(!eventfd_write(done, 3));
    return 0;
}

int main(void) {
    char name[64], buf[8];
    snprintf(name, sizeof name, "/form-batch-%d", getpid());
    struct mq_attr attr = {.mq_maxmsg = 3, .mq_msgsize = 8};
    mqd_t q = mq_open(name, O_CREAT | O_EXCL | O_RDWR | O_NONBLOCK, 0600, &attr);
    CHECK(q != (mqd_t)-1);
    CHECK(!mq_unlink(name));
    CHECK(mq_open(name, O_RDONLY | O_NONBLOCK) == (mqd_t)-1 && errno == ENOENT);
    int done = eventfd(0, EFD_NONBLOCK), ep = epoll_create1(0);
    CHECK(done >= 0 && ep >= 0);
    struct epoll_event ev = {.events = EPOLLIN, .data.fd = done};
    CHECK(!epoll_ctl(ep, EPOLL_CTL_ADD, done, &ev));
    CHECK(epoll_wait(ep, &ev, 1, 0) == 0);
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) _exit(publish(q, done));
    int status;
    CHECK(waitpid(pid, &status, 0) == pid && status == 0);
    CHECK(epoll_wait(ep, &ev, 1, 0) == 1 && ev.events == EPOLLIN && ev.data.fd == done);
    eventfd_t count;
    CHECK(!eventfd_read(done, &count) && count == 3);
    CHECK(epoll_wait(ep, &ev, 1, 0) == 0);
    const char *jobs[] = {"urgent", "retry", "normal"};
    unsigned priorities[] = {9, 9, 1};
    printf("jobs:");
    for (unsigned i = 0; i < count; ++i) {
        unsigned priority = 0;
        ssize_t n = mq_receive(q, buf, sizeof buf, &priority);
        CHECK(n == (ssize_t)strlen(jobs[i]) && priority == priorities[i]);
        CHECK(!memcmp(buf, jobs[i], n));
        printf(" %.*s", (int)n, buf);
    }
    CHECK(mq_receive(q, buf, sizeof buf, NULL) == -1 && errno == EAGAIN);
    struct pollfd p = {q, POLLIN | POLLOUT, 0};
    CHECK(poll(&p, 1, 0) == 1 && p.revents == POLLOUT);
    CHECK(!mq_close(q) && !close(ep) && !close(done));
    puts("");
    return 0;
}
'''
EXPECTED = b'jobs: urgent retry normal\n'


class SharedQueueApp(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'batch'

    def native(self, source):
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-lrt', '-o', self.binary],
                       input=source.encode(), check=True, timeout=15)
        return subprocess.run([self.binary], cwd=self.binary.parent, stdin=subprocess.DEVNULL,
                              capture_output=True, timeout=5)

    def test_native(self):
        good = self.native(PROBE)
        self.assertEqual((good.returncode, good.stdout), (0, EXPECTED), good.stderr)
        # Promote retry above urgent. The consumer must reject the reordered batch.
        bad = self.native(PROBE.replace('"retry", 5, 9', '"retry", 5, 10'))
        line = next(i for i, s in enumerate(PROBE.splitlines(), 1) if 'CHECK(n ==' in s)
        self.assertEqual(bad.returncode, line)

    def test_linux_abi(self):
        result = self.native(PROBE)
        native = result.stdout
        self.assertEqual((result.returncode, native), (0, EXPECTED), result.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/batch', self.binary, '--', '/batch'],
                                        cwd=self.binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
