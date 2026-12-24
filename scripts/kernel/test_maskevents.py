"""Compare epoll temporary masks with native Linux, including sigreturn."""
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
#include <signal.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/syscall.h>
#include <unistd.h>
#define BIT(s) (1UL << ((s)-1))
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
#define MASK(p,q) syscall(SYS_rt_sigprocmask, SIG_SETMASK, p, q, 8UL)
#define WAIT(fd,n,t,p,z) syscall(nr, fd, &out, n, t, p, z)
#define ERR(c,e) CHECK((c) == -1 && errno == (e))
static volatile sig_atomic_t seen, during;
static void caught(int sig) {
    unsigned long mask = 0;
    if (MASK(NULL, &mask) == 0 && mask == (BIT(SIGUSR2) | BIT(sig))) during++;
    seen++;
}
static int run(long nr) {
    struct epoll_event in = {.events=EPOLLIN, .data.u64=77}, out = {0};
    long limit[2] = {2,0}, brief[2] = {0,1000000};
    long wait = nr == 281 ? 2000 : (long)limit;
    long shortwait = nr == 281 ? 1 : (long)brief;
    unsigned long original = BIT(SIGUSR1) | BIT(SIGALRM), pending = 0, after = 0;
    unsigned long temp = BIT(SIGUSR2) | BIT(SIGSTOP) | BIT(SIGKILL);
    unsigned long keep = temp | BIT(SIGUSR1);
    int ep = epoll_create1(0), fd = eventfd(1, EFD_NONBLOCK);
    CHECK(ep >= 0 && fd >= 0 && MASK(&original, NULL) == 0);
    seen = during = 0;
    ERR(WAIT(ep,1,wait,&temp,7), EINVAL);
    ERR(WAIT(ep,1,wait,(void*)1,8), EFAULT);
    ERR(WAIT(-1,1,wait,&temp,8), EBADF);
    CHECK(!MASK(NULL,&after) && after == original);
    ERR(WAIT(ep,0,wait,&temp,8), EINVAL);
    CHECK(!MASK(NULL,&after) && after == original);
    CHECK(kill(getpid(),SIGUSR1) == 0);
    CHECK(WAIT(ep,1,shortwait,&keep,8) == 0 && !seen);
    CHECK(!MASK(NULL,&after) && after == original);
    CHECK(!syscall(SYS_rt_sigpending,&pending,8UL) && (pending & BIT(SIGUSR1)));
    CHECK(!epoll_ctl(ep,EPOLL_CTL_ADD,fd,&in));
    CHECK(WAIT(ep,1,wait,&temp,8) == 1 && out.events == EPOLLIN && out.data.u64 == 77);
    CHECK(!seen && !MASK(NULL,&after) && after == original);
    CHECK(!epoll_ctl(ep,EPOLL_CTL_DEL,fd,NULL));
    ERR(WAIT(ep,1,wait,&temp,8), EINTR);
    CHECK(seen == 1 && during == 1 && !MASK(NULL,&after) && after == original);
    CHECK(!syscall(SYS_rt_sigpending,&pending,8UL) && !(pending & BIT(SIGUSR1)));
    ualarm(50000,0);
    ERR(WAIT(ep,1,wait,&temp,8), EINTR);
    CHECK(seen == 2 && during == 2 && !MASK(NULL,&after) && after == original);
    CHECK(!close(fd) && !close(ep));
    printf("%ld ok\n",nr);
    return 0;
}
int main(void) {
    struct sigaction action = {.sa_handler = caught, .sa_flags = SA_RESTART};
    CHECK(!sigaction(SIGUSR1,&action,NULL) && !sigaction(SIGALRM,&action,NULL));
    return run(281) || run(441);
}
'''


class MaskEvents(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'maskevents'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'281 ok\n441 ok\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/maskevents', binary, '--', '/maskevents'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
