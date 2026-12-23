"""Raw SIGEV_NONE lifecycle and repinned Form evidence."""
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
EXPECTED = b'mq_notify: exclusive owner close one-shot\n'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
#define ERROR(e,v) CHECK((e) == -1 && errno == (v))
#define NOTICE(q,p) syscall(SYS_mq_notify,q,p)
#define ARM(q) NOTICE(q,&none)
#define SEND(q) syscall(SYS_mq_timedsend,q,"x",1,0,NULL)
#define TAKE(q) syscall(SYS_mq_timedreceive,q,&buf,1,NULL,NULL)
int main(void) {
    struct sigevent none = {.sigev_notify = SIGEV_NONE};
    struct sigevent invalid = {.sigev_notify = 123};
    char name[64], buf;
    long attrs[8] = {0, 2, 1};
    int status;
    snprintf(name, sizeof name, "form-notice-%d", getpid());
    int q = syscall(SYS_mq_open,name,O_CREAT|O_EXCL|O_RDWR|O_NONBLOCK,0600,attrs);
    CHECK(q >= 0);
    int second = syscall(SYS_mq_open,name,O_RDONLY,0,NULL);
    CHECK(syscall(SYS_mq_unlink,name) == 0);
    CHECK(second >= 0);
    ERROR(ARM(-1), EBADF);
    ERROR(NOTICE(-1, (void *)1), EFAULT);
    ERROR(NOTICE(q, &invalid), EINVAL);
    CHECK(NOTICE(q,NULL) == 0);
    CHECK(ARM(second) == 0);
    ERROR(ARM(second), EBUSY);
    ERROR(ARM(q), EBUSY);
    int child = fork();
    CHECK(child >= 0);
    if (!child) {
        if (NOTICE(q,NULL) || ARM(q) != -1 || errno != EBUSY || close(second)) _exit(1);
        _exit(0);
    }
    CHECK(waitpid(child,&status,0) == child && status == 0);
    ERROR(ARM(q), EBUSY);
    CHECK(NOTICE(q,NULL) == 0);
    CHECK(ARM(q) == 0);
    CHECK(close(second) == 0);
    CHECK(ARM(q) == 0);
    int alias = dup(q);
    CHECK(alias >= 0 && close(alias) == 0);
    CHECK(ARM(q) == 0);
    ERROR(syscall(SYS_mq_timedsend,q,"xx",2,0,NULL), EMSGSIZE);
    ERROR(ARM(q), EBUSY);
    CHECK(SEND(q) == 0 && ARM(q) == 0);
    CHECK(SEND(q) == 0);
    ERROR(ARM(q), EBUSY);
    CHECK(TAKE(q) == 1 && TAKE(q) == 1);
    ERROR(ARM(q), EBUSY);
    CHECK(SEND(q) == 0 && ARM(q) == 0);
    ERROR(ARM(q), EBUSY);
    CHECK(close(q) == 0);
    puts("mq_notify: exclusive owner close one-shot");
    return 0;
}
'''


def native_probe(tmp):
    binary = Path(tmp) / 'queuenotice'
    subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                   input=PROBE.encode(), check=True, timeout=30)
    return binary, subprocess.check_output([binary], cwd=tmp, timeout=30)


class QueueNotice(unittest.TestCase):
    def test_linux_abi(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary, native = native_probe(tmp)
            self.assertEqual(native, EXPECTED)
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend):
                    result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                             '--elf', '/queuenotice', binary, '--', '/queuenotice'],
                                            cwd=tmp, stdin=subprocess.DEVNULL,
                                            capture_output=True, timeout=45)
                    self.assertEqual((result.returncode, result.stdout),
                                     (0, b'Form Kernel: x86_64\n' + native +
                                      b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for module in ('Architecture', 'PosixQueue', 'PosixQueueFlow', 'PosixQueueLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (module + '.form'), root / (module + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'
            body = root / 'PosixQueue.form'
            flow = root / 'PosixQueueFlow.form'
            source, plan = body.read_text(), flow.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PosixQueue.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('ArchFlow_mqNotice_lookup', 'if v != 15 goto bad\nif ev', 'if v != 14 goto bad\nif ev', None, None),
                ('MqAdmission', 'userOk ev 64 0', 'userOk ev 8 0',
                 'cuserOk ev (lit 0x40)', 'cuserOk ev (lit 0x8)'),
                ('MqAdmission', 'if v == 1 goto lookup', 'if v == 0 goto lookup',
                 'eq mode (lit 0x1) (jlookup', 'eq mode (lit 0x0) (jlookup'),
                ('MqExclusive', 'if owner != 0 goto busy', 'if owner != 1 goto busy',
                 'eq owner (lit 0x0)', 'eq owner (lit 0x1)'),
                ('MqOwner', 'if owner != pid goto done', 'if owner != 0 goto done',
                 'eq owner pid', 'eq owner (lit 0x0)'),
                ('MqPublish', 'if n != 0 goto done', 'if n != 1 goto done',
                 'eq count0 (lit 0x0)', 'eq count0 (lit 0x1)'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    self.assertEqual(source.count(before), 1)
                    body.write_text(source.replace(before, after))
                    if old:
                        self.assertEqual(plan.count(old), 1)
                    flow.write_text(plan.replace(old, new) if old else plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module PosixQueue [0-9a-f]{64}$',
                                             b'module PosixQueue ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
