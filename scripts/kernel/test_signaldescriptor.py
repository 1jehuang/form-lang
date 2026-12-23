"""Signal descriptor ABI comparisons with coordinated proof mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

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
int main(void) {
    unsigned long one = BIT(SIGUSR1), both = one | BIT(SIGUSR2);
    CHECK(!syscall(SYS_rt_sigprocmask, SIG_BLOCK, &both, NULL, 8UL));
    ERR(SD(-1,&one,4,0),EINVAL);
    ERR(SD(-1,&one,8,1),EINVAL);
    ERR(SD(-1,NULL,8,0),EFAULT);
    ERR(SD(-2,&one,8,0),EBADF);
    ERR(SD(1,&one,8,0),EINVAL);
    int fd = SD(-1,&one,8,SFD_CLOEXEC|SFD_NONBLOCK);
    CHECK(fd >= 0 && fcntl(fd,F_GETFD) == FD_CLOEXEC);
    int alias = dup(fd);
    CHECK(alias >= 0 && !fcntl(alias,F_GETFD));
    struct signalfd_siginfo out[2], expect[2] = {0};
    memset(out,0xaa,sizeof(out));
    ERR(read(fd,out,127),EINVAL);
    ERR(write(fd,out,128),EINVAL);
    ERR(read(alias,out,128),EAGAIN);
    puts("guards");
    pid_t pid = getpid();
    siginfo_t q = {0};
    q.si_signo = SIGUSR2;
    q.si_code = SI_QUEUE;
    q.si_pid = pid;
    q.si_uid = getuid();
    q.si_value.sival_ptr = (void*)0x12345678abcdef01UL;
    CHECK(!syscall(SYS_rt_sigqueueinfo,pid,SIGUSR2,&q));
    struct pollfd p = {fd,POLLIN|POLLOUT,0};
    CHECK(poll(&p,1,0) == 0);
    CHECK(syscall(SYS_signalfd,alias,&both,8UL) == alias);
    CHECK(fcntl(fd,F_GETFL) == (O_RDWR|O_NONBLOCK));
    CHECK(poll(&p,1,0) == 1 && p.revents == POLLIN);
    CHECK(!kill(pid,SIGUSR1) && !kill(pid,SIGUSR1));
    CHECK(read(fd,out,sizeof(out)) == 256);
    expect[0].ssi_signo = SIGUSR1;
    expect[0].ssi_pid = pid;
    expect[0].ssi_uid = getuid();
    expect[1] = expect[0];
    expect[1].ssi_signo = SIGUSR2;
    expect[1].ssi_code = SI_QUEUE;
    expect[1].ssi_ptr = (uintptr_t)q.si_value.sival_ptr;
    expect[1].ssi_int = q.si_value.sival_int;
    CHECK(!memcmp(out,expect,sizeof(out)) && !poll(&p,1,0));
    puts("records");
    CHECK(SD(fd,&one,8,0) == fd && !close(fd));
    CHECK(!kill(pid,SIGUSR1));
    ERR(syscall(SYS_read,alias,NULL,128),EFAULT);
    ERR(read(alias,out,128),EAGAIN);
    CHECK(!close(alias));
    fd = syscall(SYS_signalfd,-1,&one,8UL);
    CHECK(fd >= 0 && fcntl(fd,F_GETFL) == O_RDWR);
    CHECK(!kill(pid,SIGUSR1) && read(fd,out,sizeof(out)) == 128);
    CHECK(!close(fd));
    puts("consumed");
    return 0;
}
'''

class SignalDescriptor(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'signaldescriptor'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'guards\nrecords\nconsumed\n'), result.stderr)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/signaldescriptor', binary, '--', '/signaldescriptor'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_descriptor(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'SignalFD', 'SignalFDFlow', 'SignalFDLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'SignalFD.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for segment, before, after in (
                ('sdCall_check','size != 8','size != 4'),
                ('sdCall_check','0xfff7f7ff','0xfff7f7fe'),
                ('sdCall_check','0xfffffffffffbfeff','0xffffffffffffffff'),
                ('sdReady','active & mask','active | mask'),
                ('sdIO_scan','active & pending','active | pending'),
                ('sdIO_scan','signalConsume s pending active','signalConsume s pending pending'),
                ('sdCopy','userOk buf 128 1','userOk buf 127 1'),
                ('sdCopy','store64 buf value 48','store64 buf value 40'),
                ('both','rc != 12','rc != 11'),
            ):
                with self.subTest(segment=segment, mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'SignalFD.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'SignalFD.form').write_text(source.replace(before, after))
                    plan = (HERE / 'SignalFDFlow.form').read_text()
                    declaration = 'ArchFlow_' + segment
                    if segment == 'both':
                        plan = plan.replace('eq kind (lit 0xc)', 'eq kind (lit 0xb)')
                        declaration = 'SDAdmission'
                    (root / 'SignalFDFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module SignalFD [0-9a-f]{64}$',
                                             b'module SignalFD ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
