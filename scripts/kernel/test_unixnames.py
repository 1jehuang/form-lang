"""AF_UNIX abstract stream names: differential probe and repinned proof controls."""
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
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define SA(x) ((struct sockaddr *)(x))
#define CHECK(x) do { if (!(x)) { printf("line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERROR(x,e) CHECK((x) == -1 && errno == (e))
static int endpoint(void) { return socket(AF_UNIX, SOCK_STREAM|SOCK_NONBLOCK|SOCK_CLOEXEC, 0); }
static int name_is(int fd, int remote, void *expected, unsigned n, unsigned cap) {
    unsigned char buf[112];
    memset(buf, 0xaa, sizeof buf);
    socklen_t len = cap;
    int rc = remote ? getpeername(fd, SA(buf), &len) : getsockname(fd, SA(buf), &len);
    unsigned copied = cap < n ? cap : n;
    return rc == 0 && len == n && !memcmp(buf, expected, copied) && buf[copied] == 0xaa;
}
int main(void) {
    struct sockaddr_un server = {.sun_family = AF_UNIX}, out;
    memcpy(server.sun_path + 1, "form-name", 9);
    int pid = getpid();
    memcpy(server.sun_path + 10, &pid, sizeof pid);
    server.sun_path[25] = 's';  /* after several NULs, last supplied byte */
    struct sockaddr_un client = server;
    client.sun_path[25] = 'c';
    int l = endpoint(), c = endpoint(), d = endpoint();
    int alias = socket(AF_UNIX, SOCK_STREAM, AF_UNIX);
    CHECK(alias >= 0 && close(alias) == 0);
    ERROR(socket(AF_UNIX, SOCK_STREAM, 6), EPROTONOSUPPORT);
    CHECK(l >= 0 && c >= 0 && d >= 0);
    socklen_t len = sizeof out;
    CHECK(name_is(l, 0, &server, 2, 100));
    ERROR(getpeername(c, SA(&out), &len), ENOTCONN);
    ERROR(listen(l, 1), EINVAL);
    ERROR(bind(l, SA(&server), 1), EINVAL);
    ERROR(bind(l, SA(1), 28), EFAULT);
    ERROR(connect(c, SA(&server), 28), ECONNREFUSED);
    CHECK(bind(l, SA(&server), 28) == 0);
    ERROR(bind(d, SA(&server), 28), EADDRINUSE);
    ERROR(connect(c, SA(&server), 28), ECONNREFUSED);
    CHECK(listen(l, 0) == 0);
    ERROR(accept4(l, NULL, NULL, 0), EAGAIN);
    ERROR(connect(c, SA(&server), 27), ECONNREFUSED);
    ERROR(connect(c, SA(&client), 28), ECONNREFUSED);
    CHECK(bind(c, SA(&client), 28) == 0);
    CHECK(connect(c, SA(&server), 28) == 0);
    ERROR(connect(d, SA(&server), 28), EAGAIN);
    CHECK(write(c, "abc", 3) == 3);
    len = 28;
    ERROR(getsockname(l, SA(1), &len), EFAULT);
    ERROR(getsockname(l, SA(&out), (socklen_t *)1), EFAULT);
    len = (socklen_t)-1;
    ERROR(getsockname(l, SA(&out), &len), EINVAL);
    CHECK(name_is(l, 0, &server, 28, 0));
    CHECK(name_is(c, 1, &server, 28, 9));
    CHECK(name_is(c, 0, &client, 28, 100));
    len = 7;
    memset(&out, 0xaa, sizeof out);
    int p = accept4(l, SA(&out), &len, SOCK_NONBLOCK|SOCK_CLOEXEC);
    CHECK(p >= 0 && len == 28 && !memcmp(&out, &client, 7) && ((unsigned char *)&out)[7] == 0xaa);
    CHECK((fcntl(p, F_GETFD) & FD_CLOEXEC) && (fcntl(p, F_GETFL) & O_NONBLOCK));
    CHECK(name_is(p, 0, &server, 28, 100));
    CHECK(name_is(p, 1, &client, 28, 100));
    char data[4];
    CHECK(read(p, data, 3) == 3 && !memcmp(data, "abc", 3));
    CHECK(write(p, "r", 1) == 1 && read(c, data, 1) == 1 && *data == 'r');
    CHECK(connect(d, SA(&server), 28) == 0);
    len = sizeof out;
    int q = accept(l, SA(&out), &len);
    CHECK(q >= 0 && len == 2 && out.sun_family == AF_UNIX);
    CHECK(name_is(q, 1, &client, 2, 28));
    int extra = endpoint();
    CHECK(extra >= 0 && connect(extra, SA(&server), 28) == 0);
    CHECK(accept4(l, NULL, NULL, 0) >= 0);
    CHECK(close(l) == 0 && close(c) == 0);
    CHECK(name_is(p, 1, &client, 28, 100));
    int fresh = endpoint();
    CHECK(fresh >= 0 && bind(fresh, SA(&server), 28) == 0);
    CHECK(name_is(p, 0, &server, 28, 100));
    CHECK(read(p, data, 1) == 0);
    puts("unix names ok");
    return 0;
}
'''


class UnixNames(unittest.TestCase):
    def scratch(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_linux_abi(self):
        root = self.scratch()
        binary = root / 'names'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=root, timeout=30)
        self.assertEqual(native, b'unix names ok\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/names', binary, '--', '/names'],
                                        cwd=root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_guards(self):
        self.check_mutations((
            ('loopOutput_validate', 'if n <= sizeOut goto bounded', 'if n <= 16 goto bounded',
             'lt sizeOut capacity', 'lt (lit 0x10) capacity', 'UnixCapacityChecked'),
            ('loopOutput_bounded', 'ok = call userOk buf n 1', 'ok = call userOk buf n 0',
             'userOk buf n (lit LoopWord1) (fun (permitted', 'userOk buf n (lit LoopWord0) (fun (permitted', 'UnixDestinationChecked'),
            ('unixSame_again', 'if x != y goto different', 'if x != x goto different',
             'eq leftByte rightByte', 'eq leftByte leftByte', 'UnixByteChecked'),
            ('unixFind_scan', 'if v != n goto skip', 'if v != v goto skip',
             'eq storedLength n', 'eq storedLength storedLength', 'UnixOwnerChecked'),
            ('unixFind_scan', 'v = load64 p 248', 'v = load64 p 152',
             'read64 p (lit 0xf8) (fun (childFlag', 'read64 p (lit 0x98) (fun (childFlag', 'UnixOwnerChecked'),
            ('loopFind_scan', 'compare:\nv = load64 p 176', 'compare:\nv = load64 p 168',
             'read64 p (lit 0xb0) (fun (unixLen : V)', 'read64 p (lit 0xa8) (fun (unixLen : V)', 'UnixInetChecked'),
            ('unixInput', 'if n > 110 goto invalid', 'if n > 111 goto invalid',
             '(lt (lit 0x6e) n\n            (ret', '(lt (lit 0x6f) n\n            (ret', 'UnixInputChecked'),
            ('unixInput', 'v = call userOk buf n 0', 'v = call userOk buf 2 0',
             'userOk buf n (lit LoopWord0)', 'userOk buf (lit LoopWord2) (lit LoopWord0)', 'UnixInputChecked'),
            ('unixInput_dial', 'if v != 2 goto refused', 'if v != 1 goto refused',
             'eq listenerState (lit LoopWord2)', 'eq listenerState (lit LoopWord1)', 'UnixListenChecked'),
        ))

    def check_mutations(self, mutations):
        root = self.scratch()
        for module in ('Loop', 'Architecture', 'Frame', 'Words', 'LoopFlow'):
            shutil.copyfile(HERE / (module + '.form'), root / (module + '.form'))
        profile = root / 'Architecture.form'
        pinned = profile.read_bytes()
        source = (root / 'Loop.form').read_text()
        flow = (root / 'LoopFlow.form').read_text()
        frame = root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Loop.form', frame],
                                  cwd=root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, old, new, law in mutations:
            self.assertEqual(source.count(before), 1)
            self.assertEqual(flow.count(old), 1)
            (root / 'Loop.form').write_text(source.replace(before, after))
            for paired in (False, True):
                with self.subTest(segment=segment, change=after, paired=paired):
                    profile.write_bytes(pinned)
                    (root / 'LoopFlow.form').write_text(flow.replace(old, new) if paired else flow)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(rb'(?m)^module Loop [0-9a-f]{64}$',
                                             b'module Loop ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    declaration = law if paired else 'ArchFlow_' + segment
                    self.assertEqual(rejected.stderr,
                                     f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
