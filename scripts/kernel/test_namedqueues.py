"""Raw x86-64 POSIX queue ABI, using only names created exclusively here."""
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
EXPECTED = b'posix queue: flags order capacity faults timeout lifetime fork\n'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define OPEN(n,f,a) syscall(SYS_mq_open,n,f,0600,a)
#define UNLINK(n) syscall(SYS_mq_unlink,n)
#define SEND(q,p,n,v,t) syscall(SYS_mq_timedsend,q,p,n,v,t)
#define RECV(q,p,n,v,t) syscall(SYS_mq_timedreceive,q,p,n,v,t)
#define ATTR(q,i,o) syscall(SYS_mq_getsetattr,q,i,o)
#define CHECK(e) do { if (!(e)) { rc = __LINE__; goto done; } } while (0)
#define ERROR(e,v) CHECK((e) == -1 && errno == (v))
#define CREATE (O_CREAT | O_EXCL | O_RDWR)
static int ready(int q) {
    struct pollfd item = {q, POLLIN | POLLRDNORM | POLLOUT | POLLWRNORM, 0};
    return poll(&item, 1, 0) == 1 ? item.revents : -1;
}
int main(void) {
    char name[64], data[8192] = {0};
    long create[8] = {0, 3, 8}, old[8] = {0}, flags[8] = {O_NONBLOCK};
    long bad[2] = {0, 1000000000}, past[2] = {0, 0};
    unsigned prio[2] = {0, 0x12345678};
    int rc = 0, linked = 0, status;
    snprintf(name, sizeof name, "form-mq-%d", getpid());
    char longname[257];
    for (int i = 0; i < 256; ++i) longname[i] = 'x';
    longname[256] = 0;
    ERROR(OPEN(longname, O_RDONLY, 0), ENAMETOOLONG);
    ERROR(OPEN(name, CREATE, old), EINVAL);
    int q = OPEN(name, CREATE, create);
    CHECK(q >= 0);
    linked = 1;
    ERROR(OPEN(name, CREATE, create), EEXIST);
    ERROR(OPEN("/bad", O_RDONLY, 0), EACCES);
    ERROR(OPEN("", O_RDONLY, 0), ENOENT);
    ERROR(OPEN((void *)1, O_RDONLY, 0), EFAULT);
    ERROR(OPEN(name, O_RDONLY, (void *)1), EFAULT);
    CHECK(fcntl(q, F_GETFD) == FD_CLOEXEC && fcntl(q, F_GETFL) == O_RDWR);
    int d = dup(q), r = OPEN(name, O_RDONLY | O_NONBLOCK, 0);
    int w = OPEN(name, O_WRONLY | O_NONBLOCK, 0);
    CHECK(d >= 0 && r >= 0 && w >= 0 && !fcntl(d, F_GETFD));
    ERROR(ATTR(1, 0, old), EBADF);
    ERROR(SEND(1, "a", 1, 0, 0), EBADF);
    ERROR(RECV(w, data, 8, 0, 0), EBADF);
    ERROR(SEND(r, "a", 1, 1, 0), EBADF);
    ERROR(RECV(q, data, 8, 0, bad), EINVAL);
    ERROR(RECV(q, data, 8, 0, (void *)1), EFAULT);
    ERROR(RECV(q, data, 8, 0, past), ETIMEDOUT);
    ERROR(ATTR(q, (void *)1, 0), EFAULT);
    ERROR(ATTR(q, flags, (void *)1), EFAULT);
    CHECK(fcntl(d, F_GETFL) == (O_RDWR | O_NONBLOCK));
    CHECK(!fcntl(q, F_SETFL, 0));
    CHECK(!ATTR(d, flags, old));
    CHECK(old[0] == 0 && old[1] == 3 && old[2] == 8 && !old[3]);
    CHECK(fcntl(q, F_GETFL) == (O_RDWR | O_NONBLOCK));
    flags[0] = O_APPEND;
    ERROR(ATTR(q, flags, 0), EINVAL);
    ERROR(RECV(q, data, 8, 0, 0), EAGAIN);
    ERROR(RECV(q, data, 7, 0, 0), EMSGSIZE);
    ERROR(SEND(q, data, 9, 1, 0), EMSGSIZE);
    ERROR(SEND(q, data, 1, 32768, 0), EINVAL);
    ERROR(SEND(q, (void *)1, 1, 0, 0), EFAULT);
    CHECK(ready(q) == 0x104);
    CHECK(!SEND(q, "a", 1, 0, 0));
    CHECK(ready(q) == 0x145);
    CHECK(!SEND(w, "bc", 2, 32767, 0));
    CHECK(!SEND(d, "d", 1, 32767, 0));
    CHECK(!ATTR(q, 0, old) && old[0] == O_NONBLOCK && old[3] == 3);
    CHECK(ready(q) == 0x41);
    ERROR(SEND(q, "e", 1, 1, 0), EAGAIN);
    CHECK(!fcntl(q, F_SETFL, 0));
    ERROR(SEND(d, "e", 1, 1, past), ETIMEDOUT);
    CHECK(RECV(r, data, 8, prio, 0) == 2 && prio[0] == 32767 && prio[1] == 0x12345678);
    CHECK(data[0] == 'b' && data[1] == 'c');
    CHECK(RECV(r, data, 8, 0, 0) == 1 && data[0] == 'd');
    CHECK(RECV(r, data, 8, prio, 0) == 1 && data[0] == 'a' && !prio[0]);
    CHECK(!SEND(w, "f", 1, 4, 0));
    ERROR(RECV(r, data, 8, (void *)1, 0), EFAULT);
    CHECK(!SEND(w, "g", 1, 4, 0));
    ERROR(RECV(r, (void *)1, 8, 0, 0), EFAULT);
    ERROR(RECV(r, data, 8, 0, 0), EAGAIN);
    CHECK(!SEND(w, "", 0, 4, 0));
    CHECK(!RECV(r, data, 8, prio, 0) && prio[0] == 4);
    CHECK(!UNLINK(name));
    linked = 0;
    ERROR(OPEN(name, O_RDONLY, 0), ENOENT);
    CHECK(!close(q) && !close(r) && !close(w));
    CHECK(!SEND(d, "h", 1, 2, 0));
    q = OPEN(name, CREATE | O_NONBLOCK, 0);
    CHECK(q >= 0);
    linked = 1;
    CHECK(!ATTR(q, 0, old) && old[1] == 10 && old[2] == 8192 && !old[3]);
    ERROR(RECV(q, data, sizeof data, 0, 0), EAGAIN);
    CHECK(RECV(d, data, 8, 0, 0) == 1 && data[0] == 'h');
    data[8191] = 'j';
    CHECK(!SEND(q, data, sizeof data, 1, 0));
    CHECK(!close(q));
    q = OPEN(name, O_RDWR, 0);
    CHECK(q >= 0);
    CHECK(!UNLINK(name));
    linked = 0;
    data[8191] = 0;
    CHECK(RECV(q, data, sizeof data, 0, 0) == sizeof data && data[8191] == 'j');
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) _exit(SEND(q, "i", 1, 3, 0) != 0);
    CHECK(RECV(q, data, sizeof data, 0, 0) == 1 && data[0] == 'i');
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    CHECK(!close(d) && !close(q));
    for (int i = 0; i < 20; ++i) {
        q = OPEN(name, CREATE, create);
        CHECK(q >= 0);
        linked = 1;
        CHECK(!UNLINK(name));
        linked = 0;
        CHECK(!close(q));
    }
done:
    if (linked && UNLINK(name)) return 2;
    if (!rc) puts("posix queue: flags order capacity faults timeout lifetime fork");
    return rc;
}
'''


def native_probe(tmp):
    binary = Path(tmp) / 'namedqueues'
    subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                   input=PROBE.encode(), check=True, timeout=30)
    return binary, subprocess.check_output([binary], cwd=tmp, timeout=30)


class NamedQueues(unittest.TestCase):
    def test_linux_abi(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary, native = native_probe(tmp)
            self.assertEqual(native, EXPECTED)
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend):
                    result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                             '--elf', '/namedqueues', binary, '--', '/namedqueues'],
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

            # The v2 closure pins space declarations, but the CPS term only carries the base.
            self.assertIn(f'space mqPending {256 * 32}', (root / 'PosixQueue.form').read_text().splitlines())
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('ArchFlow_mqIO', 'slot >= 2097152', 'slot >= 2097151', None, None),
                ('MqSlot', 'slot = slot << 5', 'slot = slot << 6',
                 'shl (shr (sat slot1 v2) (lit 0xd)) (lit 0x5)',
                 'shl (shr (sat slot1 v2) (lit 0xd)) (lit 0x6)'),
                ('MqSlot', 'slot >= 2097152', 'slot >= 2097153',
                 'lt (sat slot1 v2) (lit 0x200000)', 'lt (sat slot1 v2) (lit 0x200001)'),
                ('ArchFlow_mqClose', 'refs = refs - 1', 'refs = refs - 0', None, None),
                ('ArchFlow_mqAttach', 'flags | 524288', 'flags | 0', None, None),
                ('ArchFlow_mqFind_scan', 'v = load64 q\nif v != 0 goto next',
                 'v = load64 q\nif v == 0 goto next', None, None),
                ('ArchFlow_mqImport_scan', 'userOk p 1 0', 'userOk p 0 0', None, None),
                ('ArchFlow_mqExport', 'userOk ptr 4 1', 'userOk ptr 4 0', None, None),
                ('ArchFlow_mqAttr_export', 'userOk out 64 1', 'userOk out 8 1', None, None),
                ('ArchFlow_mqWait_sleep', 'call kSleep ticks', 'call kSleep 0', None, None),
                ('ArchFlow_mqPrepare', 't = load64 q 56', 't = load64 q 48', None, None),
                ('MqWritable', 'userOk buf n 1', 'userOk buf n 0',
                 'cuserOk buf n (lit 0x1)', 'cuserOk buf n (lit 0x0)'),
                ('MqReadable', 'userOk src n 0', 'userOk src 0 0',
                 'cuserOk src n (lit 0x0)', 'cuserOk src (lit 0x0) (lit 0x0)'),
                ('MqReadable', 'if n > 8192', 'if n > 8193',
                 'lt (lit 0x2000) n', 'lt (lit 0x2001) n'),
                ('MqReadable', 'priority >= 32768 goto invalid\nif n == 0',
                 'priority >= 32769 goto invalid\nif n == 0',
                 'lt priority (lit 0x8000)', 'lt priority (lit 0x8001)'),
                ('MqStable', 'priority <= high', 'priority >= high',
                 'lt high priority6', 'lt priority6 high'),
                ('MqPublish', 'count >= limit goto full', 'limit >= count goto full',
                 'lt count0 limit1', 'lt limit1 count0'),
                ('MqPublish', 'count = count + 1', 'count = count + 2',
                 'plus count0 (lit 0x1)', 'plus count0 (lit 0x2)'),
                ('MqPublish', 'n = load64 src', 'n = load64 src 8',
                 'read64 src (lit 0x0)', 'read64 src (lit 0x8)'),
                ('MqPublish', 'limit = count * 8208', 'limit = count * 8192',
                 'mul count0 (lit 0x2010)', 'mul count0 (lit 0x2000)'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    self.assertEqual(source.count(before), 1)
                    body.write_text(source.replace(before, after))
                    if old:
                        self.assertEqual(plan.count(old), 4 if before == 'slot = slot << 5' else 1)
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
