"""Named AF_UNIX stream SO_PASSCRED and listener inheritance."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stddef.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define REQUIRE(x) do { if (!(x)) return __LINE__; } while (0)

static int get(int fd) {
    int v = -1;
    socklen_t n = sizeof v;
    if (getsockopt(fd, SOL_SOCKET, SO_PASSCRED, &v, &n) || n != sizeof v) return -1;
    return v;
}

static int set(int fd, int v) {
    return setsockopt(fd, SOL_SOCKET, SO_PASSCRED, &v, sizeof v);
}

int main(void) {
    int listener = socket(AF_UNIX, SOCK_STREAM, 0);
    REQUIRE(get(listener) == 0);
    REQUIRE(!set(listener, -7) && get(listener) == 1);
    int zero = 0;
    REQUIRE(setsockopt(listener, SOL_SOCKET, SO_PASSCRED, &zero, 3) == -1 && errno == EINVAL);
    REQUIRE(setsockopt(listener, SOL_SOCKET, SO_PASSCRED, (void *)1, 4) == -1 && errno == EFAULT);
    REQUIRE(get(listener) == 1 && !set(listener, 0) && get(listener) == 0);
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    int len = offsetof(struct sockaddr_un, sun_path) + 1 +
        snprintf(addr.sun_path + 1, 32, "namedpass-%d", getpid());
    REQUIRE(!bind(listener, (void *)&addr, len) && !listen(listener, 2));
    for (int on = 1; on >= 0; on--) {
        REQUIRE(!set(listener, on));
        int client = socket(AF_UNIX, SOCK_STREAM, 0);
        REQUIRE(get(client) == 0 && !connect(client, (void *)&addr, len));
        int child = accept(listener, NULL, NULL);
        REQUIRE(get(child) == on && get(client) == 0);
        REQUIRE(!set(listener, !on) && get(child) == on);
        REQUIRE(!set(child, 1) && get(child) == 1 && get(client) == 0);
        REQUIRE(!close(child) && !close(client));
    }
    REQUIRE(!close(listener));
    int fresh = socket(AF_UNIX, SOCK_STREAM, 0);
    REQUIRE(get(fresh) == 0 && !close(fresh));
    puts("named passcred ok");
    return 0;
}
'''


class NamedPass(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'namedpass'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'named passcred ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/namedpass', binary, '--', '/namedpass'],
                                     cwd=binary.parent, capture_output=True,
                                     stdin=subprocess.DEVNULL, timeout=45)
                self.assertEqual((run.returncode, run.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), run.stderr)

    def test_repinned(self):
        import test_machine
        harness = test_machine.FormApplications()
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        harness.cwd = Path(tmp.name)

        def mutate(module, old, new):
            path = harness.cwd / (module + '.form')
            src = path.read_text()
            self.assertEqual(src.count(old), 1)
            path.write_text(src.replace(old, new))

        for module, law, old, new, plan, change in (
            ('SockOpts', b'PairPass', 'if kind == 11 goto namedPass', 'if kind == 9 goto namedPass',
             'eq opt (lit 0x10) (eq kind (lit 0xb) named',
             'eq opt (lit 0x10) (eq kind (lit 0x9) named'),
            ('SockOpts', b'PairPass', 'if family == 0 goto unknown', 'if family == 1 goto unknown',
             'eq family (lit 0x0) reject', 'eq family (lit 0x1) reject'),
            ('SockOpts', b'PairPass', 'cell = sock + 200', 'cell = sock + 192',
             'plus sock (lit 0xc8)) (lit 0x1)', 'plus sock (lit 0xc0)) (lit 0x1)'),
            ('Loop', b'UnixPeersChecked', 'z = load64 server 200', 'z = load64 s 200',
             'read64 server (lit 0xc8) (fun (passcred', 'read64 s (lit 0xc8) (fun (passcred'),
            ('Loop', b'UnixPeersChecked', 'store64 p z 200', 'store64 s z 200',
             'write64 p (lit 0xc8) passcred', 'write64 s (lit 0xc8) passcred'),
        ):
            with self.subTest(mutation=new):
                baseline = harness._valid_frame(module)
                mutate(module, old, new)
                mutate(module + 'Flow', plan, change)
                harness._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
