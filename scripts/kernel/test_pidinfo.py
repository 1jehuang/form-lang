"""Sized x86-64 PIDFD_GET_INFO for leaders and retained descriptors."""
import subprocess
import unittest
import os
from pathlib import Path
import tempfile

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/sched.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#define INFO(n) _IOC(_IOC_READ | _IOC_WRITE, 0xff, 11, (n))
enum { PID = 1, CREDS = 2 };
struct info {
    uint64_t mask, cgroup;
    uint32_t pid, tgid, ppid, ids[8];
    unsigned char extra[36];
};
_Static_assert(sizeof(struct info) == 96, "v3 plus guard");
static int guest;
static unsigned uid, gid;
static int valid(const struct info *p, unsigned n, unsigned pid, unsigned parent) {
    if ((p->mask & (PID | CREDS)) != (PID | CREDS)) return 0;
    if (guest && (p->mask != (PID | CREDS) || p->cgroup)) return 0;
    if (p->pid != pid || p->tgid != pid || p->ppid != parent) return 0;
    /* Ordinary non-setid launch: real, effective, saved and fs IDs coincide. */
    for (int i = 0; i < 8; i += 2)
        if (p->ids[i] != uid || p->ids[i+1] != gid) return 0;
    const unsigned char *bytes = (const unsigned char *)p;
    for (unsigned i = 60; i < sizeof(*p); i++)
        if (bytes[i] != (i < n ? 0 : 0xa5)) return 0;
    return 1;
}
static int live(int fd, unsigned pid, unsigned parent) {
    for (unsigned n = 64; n <= 88; n++) {
        struct info p;
        memset(&p, 0xa5, sizeof(p));
        p.mask = PID | CREDS;
        CHECK(ioctl(fd, INFO(n), &p) == 0);
        CHECK(valid(&p, n, pid, parent));
        /* Corrupt each field and the first excluded byte in turn. */
        for (unsigned i = 16; i <= n; i++) {
            unsigned char *b = (unsigned char *)&p + i;
            *b ^= 1;
            CHECK(!valid(&p, n, pid, parent));
            *b ^= 1;
        }
        p.mask &= ~CREDS;
        CHECK(!valid(&p, n, pid, parent));
    }
    return 0;
}
static int stale(int fd) {
    struct info p = {.mask = PID}, before = p;
    ERR(ioctl(fd, INFO(88), &p), ESRCH);
    CHECK(!memcmp(&before, &p, sizeof(p)));
    return 0;
}
int main(int argc, char **argv) {
    guest = argc == 2 && !strcmp(argv[1], "guest");
    uid = getuid();
    gid = getgid();
    int self = syscall(SYS_pidfd_open, getpid(), 0), pipefd[2];
    CHECK(self >= 0 && !live(self, getpid(), getppid()));
    CHECK(!pipe(pipefd));
    struct info p = {.mask = PID | CREDS}, before = p;
    ERR(ioctl(-1, INFO(64), &p), EBADF);
    ERR(ioctl(pipefd[0], INFO(64), &p), ENOTTY);
    ERR(ioctl(self, INFO(63), &p), ENOTTY);
    ERR(ioctl(self, INFO(64) ^ 0x40, &p), ENOTTY);
    CHECK(!memcmp(&before, &p, sizeof(p)));
    char *page = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(page != MAP_FAILED);
    memcpy(page, &p, sizeof(p));
    CHECK(!mprotect(page, 4096, PROT_READ));
    ERR(ioctl(self, INFO(88), page), EFAULT);
    CHECK(!memcmp(page, &p, sizeof(p)));
    CHECK(!mprotect(page + 4096, 4096, PROT_NONE));
    ERR(ioctl(self, INFO(64), page + 4096), EFAULT);
    CHECK(!munmap(page, 8192) && !close(self));

    int fd = -1, status;
    struct clone_args args = {.flags = CLONE_PIDFD, .pidfd = (uintptr_t)&fd, .exit_signal = SIGCHLD};
    pid_t child = syscall(SYS_clone3, &args, sizeof(args));
    if (!child) {
        char c;
        close(pipefd[1]);
        _exit(read(pipefd[0], &c, 1) == 0 ? 0 : 1);
    }
    CHECK(child > 0 && fd >= 0 && !close(pipefd[0]));
    int opened = syscall(SYS_pidfd_open, child, 0), alias = dup(fd);
    CHECK(opened >= 0 && alias >= 0);
    CHECK(!live(fd, child, getpid()) && !live(opened, child, getpid()));
    CHECK(!close(fd) && !live(alias, child, getpid()));
    CHECK(!close(pipefd[1]) && waitpid(child, &status, 0) == child && status == 0);
    CHECK(!stale(opened) && !stale(alias));
    CHECK(!close(opened) && !close(alias));
    puts("pidinfo live widths protected reaped ok");
    return 0;
}
'''


class PidInfo(unittest.TestCase):
    def native(self):
        binary = self.cwd / 'pidinfo'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, text=True, timeout=15)
        self.assertEqual(native, 'pidinfo live widths protected reaped ok\n')
        return binary, native

    def test_native(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            self.native()

    def test_linux_abi(self):
        from test_machine import FormApplications
        FormApplications.setUp(self)
        binary, native = self.native()
        FormApplications.elf(self, '/pidinfo', binary)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args[1] = backend
                self.assertEqual(FormApplications.launch(self, '/pidinfo', 'guest'), 'Form Kernel: x86_64\n' + native)


if __name__ == '__main__':
    unittest.main()
