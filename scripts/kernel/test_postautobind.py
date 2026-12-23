"""Unix datagram queue comparison and implementation-linked guard regressions."""
import shutil
import re
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / "form"
KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) {fprintf(stderr,"line %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#include <sys/socket.h>
#include <sys/un.h>
#define N 12
static int endpoint(struct sockaddr_un *addr, char tag) {
    int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
    addr->sun_family = AF_UNIX;
    addr->sun_path[1] = tag;
    memcpy(addr->sun_path + 2, "post", 4);
    int pid = getpid();
    memcpy(addr->sun_path + 6, &pid, 4);
    return fd >= 0 && !bind(fd, (void *)addr, N) ? fd : -1;
}
int main(void) {
    struct sockaddr_un r = {0}, local = {0}, from = {0};
    int rx = endpoint(&r, 'T'), one = 1;
    CHECK(rx >= 0);
    for (int connected = 0; connected <= 1; ++connected) {
        int tx = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
        CHECK(tx >= 0);
        if (connected) CHECK(!connect(tx, (void *)&r, N));
        CHECK(!setsockopt(tx, SOL_SOCKET, SO_PASSCRED, &one, sizeof(one)));
        socklen_t n = sizeof(local);
        CHECK(!getsockname(tx, (void *)&local, &n) && n == 2);
        for (int i = 0; i < 2; ++i) {
            char c;
            CHECK((connected ? send(tx, "a", 1, 0) : sendto(tx, "a", 1, 0, (void *)&r, N)) == 1);
            if (!i) {
                n = sizeof(local);
                CHECK(!getsockname(tx, (void *)&local, &n) && n == 8);
                CHECK(local.sun_family == AF_UNIX && local.sun_path[0] == 0);
                for (int j = 1; j <= 5; ++j) {
                    char h = local.sun_path[j];
                    CHECK(('0' <= h && h <= '9') || ('a' <= h && h <= 'f'));
                }
            }
            n = sizeof(from);
            CHECK(recvfrom(rx, &c, 1, 0, (void *)&from, &n) == 1 && c == 'a');
            CHECK(n == 8 && !memcmp(&from, &local, n));
            CHECK(sendto(rx, "b", 1, 0, (void *)&from, n) == 1);
            CHECK(recv(tx, &c, 1, 0) == 1 && c == 'b');
        }
        CHECK(!close(tx));
    }
    CHECK(!close(rx));
    puts("passcred sendto late-connect stable reply");
    return 0;
}
'''

class PostAutoBind(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'postautobind'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'passcred sendto late-connect stable reply\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/postautobind', binary, '--', '/postautobind'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_packets(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'PostQueue', 'PostQueueFlow', 'PostQueueLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'PostQueue.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('PostAutoChecked', 'load64 s 64', 'load64 s 56',
                 'read64 s (lit 0x40)', 'read64 s (lit 0x38)'),
                ('PostAutoChecked', 'call postAuto s', 'call postAuto dst',
                 'autoBind s', 'autoBind dst'),
                ('PostAutoChecked', 'return x\nreserve:', 'return 0\nreserve:',
                 'ret status', 'ret (lit 0x0)'),
                ('PostAutoChecked', 'if x == 0 goto reserve\nreturn x', 'if x != 0 goto reserve\nreturn x',
                 'next (ret status)', '(ret status) next'),
            ):
                with self.subTest(declaration=declaration, mutation=after):
                    profile.write_bytes(pinned)
                    laws = (HERE / 'PostQueueLaw.form').read_text()
                    (root / 'PostQueueLaw.form').write_text(laws)
                    source = (HERE / 'PostQueue.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'PostQueue.form').write_text(source.replace(before, after))
                    plan = (HERE / 'PostQueueFlow.form').read_text()
                    if old:
                        self.assertEqual(plan.count(old), 1)
                        plan = plan.replace(old, new)
                    (root / 'PostQueueFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module PostQueue [0-9a-f]{64}$',
                                             b'module PostQueue ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)

                    # Positive control: omit just the failing theorem in the
                    # disposable copy. Its mutated procedure and plan must agree.
                    reduced, count = re.subn(r'(?ms)^theorem ' + declaration + r' .*?(?=^#|^def |\Z)', '', laws)
                    self.assertEqual(count, 1)
                    (root / 'PostQueueLaw.form').write_text(reduced)
                    control = re.sub(rb'(?m)^law ' + declaration.encode() + rb' .*\n', b'', pinned)
                    profile.write_bytes(control)
                    stale = check()
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_bytes(re.sub(rb'(?m)^module PostQueue [0-9a-f]{64}$',
                                               b'module PostQueue ' + digest[1], control))
                    accepted = check()
                    self.assertEqual(accepted.returncode, 0, accepted.stderr)
                    frame.write_bytes(good)


if __name__ == '__main__':
    unittest.main()
