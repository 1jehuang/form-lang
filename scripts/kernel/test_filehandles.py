"""Shared signal and process descriptor ABI comparisons with coordinated proof mutations."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mutation_plan import check_dispatch

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <unistd.h>

#define BIT(s) (1UL << ((s)-1))
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(c,e) CHECK((c) == -1 && errno == (e))
#include <fcntl.h>
#include <poll.h>
#include <string.h>
#include <sys/signalfd.h>
#define SD(fd,p,n,f) syscall(SYS_signalfd4,fd,p,n,f)
#include <sys/uio.h>
int main(void) {
    unsigned long mask = BIT(SIGUSR1);
    CHECK(!syscall(SYS_rt_sigprocmask, SIG_BLOCK, &mask, NULL, 8UL));
    int s = SD(-1,&mask,8UL,SFD_NONBLOCK);
    int p = syscall(SYS_pidfd_open,getpid(),0);
    CHECK(s >= 0 && p >= 0 && s != p);
    int a = dup(s), b = dup(p);
    CHECK(a >= 0 && b >= 0 && !close(s) && !close(p));
    struct signalfd_siginfo info = {0};
    struct iovec v = {&info,sizeof(info)};
    struct pollfd f[] = {{a,POLLIN|POLLOUT,0}, {b,POLLIN|POLLOUT,0}};
    CHECK(!poll(f,2,0));
    CHECK(lseek(a,42,SEEK_SET)==0);
    ERR(lseek(b,0,SEEK_SET),ESPIPE);
    ERR(read(b,&info,sizeof(info)),EINVAL);
    ERR(write(b,&info,sizeof(info)),EINVAL);
    ERR(pread(b,&info,sizeof(info),0),EINVAL);
    ERR(pwrite(b,&info,sizeof(info),0),EINVAL);
    ERR(readv(b,&v,1),EINVAL);
    ERR(writev(b,&v,1),EINVAL);
    ERR(writev(a,&v,1),EINVAL);
    ERR(pwrite(a,&info,sizeof(info),0),ESPIPE);
    CHECK(!kill(getpid(),SIGUSR1));
    ERR(pread(a,&info,sizeof(info),0),ESPIPE);
    CHECK(poll(f,2,0)==1 && f[0].revents==POLLIN && !f[1].revents);
    CHECK(readv(a,&v,1)==sizeof(info) && info.ssi_signo==SIGUSR1);
    CHECK(!poll(f,2,0));
    ERR(read(a,&info,sizeof(info)),EAGAIN);
    CHECK(dup2(b,a)==a && !close(b));
    ERR(read(a,&info,sizeof(info)),EINVAL);
    CHECK(!close(a));
    CHECK(poll(f,2,0)==2 && f[0].revents==POLLNVAL && f[1].revents==POLLNVAL);
    puts("handles");
    return 0;
}
'''

class FileHandles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'filehandles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'handles\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/filehandles', binary, '--', '/filehandles'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_dispatch(self):
        cases = (
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             'refs != 0 goto done', 'refs != 2 goto done', 'eq left z last', 'eq left (lit 0x2) last'),
            ('Fd', 'Slot', 'fdDrop', 'HandleCloseChecked',
             '13 goto processClose', '14 goto processClose', '0xd) (pdClose', '0xe) (pdClose'),
            ('Fd', 'Fd', 'fdCall_lookup', 'HandleSeekChecked',
             '12 goto zero', '14 goto zero', 'eq kind (lit 0xc)', 'eq kind (lit 0xe)'),
            ('Fd', 'FileIO', 'fdTransfer', 'HandleTransferChecked',
             'kind == 13 goto invalid', 'kind == 14 goto invalid', 'eq kind (lit 0xd)', 'eq kind (lit 0xe)'),
            ('Fd', 'FileIO', 'fdTransfer_start', 'HandleTransferChecked',
             '12 goto signalIO', '14 goto signalIO', '0xc) (route signal)', '0xe) (route signal)'),
            ('Device', 'FileIO', 'fdTransfer_start', 'ConsoleChannelsChecked',
             'off = 1', 'off = off', 'eq kind one (output one)', 'eq kind one (output off)'),
            ('Poll', 'Poll', 'fdReady', 'ConsolePollChecked',
             'access == 1 goto output', 'access == 2 goto output',
             'eq access (lit 0x1) (ret out)', 'eq access (lit 0x2) (ret out)'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '12 goto signalReady', '14 goto signalReady', '0xc) (signal desc', '0xe) (signal desc'),
            ('Poll', 'Poll', 'fdReady', 'HandleReadinessChecked',
             '13 goto processReady', '14 goto processReady', '0xd) (process desc', '0xe) (process desc'),
        )
        check_dispatch(self, HERE, FORM, cases)


if __name__ == '__main__':
    unittest.main()
