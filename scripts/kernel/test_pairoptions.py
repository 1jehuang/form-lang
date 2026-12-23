"""Linux comparison and proof regressions for packet socketpair SO_PASSCRED."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/socket.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define GET(fd, p, n) getsockopt(fd, SOL_SOCKET, SO_PASSCRED, p, n)
#define SET(fd, p, n) setsockopt(fd, SOL_SOCKET, SO_PASSCRED, p, n)

static int option(int fd, int expected) {
    int pair[] = {-1, 42};
    socklen_t n = sizeof pair;
    CHECK(!GET(fd, pair, &n));
    CHECK(n == 4 && pair[0] == expected && pair[1] == 42);
    return 0;
}

static int packet(int style) {
    int f[2], off = 0, on[] = {-7, 0};
    CHECK(!socketpair(AF_UNIX, style, 0, f));
    int a = f[0], b = f[1], alias = dup(a);
    CHECK(alias >= 0 && !option(a, 0) && !option(b, 0));
    CHECK(!SET(alias, on, sizeof on));
    CHECK(!option(a, 1) && !option(b, 0));
    unsigned char out[2] = {42, 43};
    socklen_t n = 1;
    CHECK(!GET(a, out, &n) && n == 1 && out[0] == 1 && out[1] == 43);
    n = 0;
    CHECK(!GET(a, NULL, &n) && !n);
    n = 4;
    CHECK(GET(a, (void *)1, &n) == -1 && errno == EFAULT);
    CHECK(GET(a, &off, (void *)1) == -1 && errno == EFAULT);
    CHECK(SET(a, &off, 3) == -1 && errno == EINVAL);
    CHECK(SET(a, (void *)1, 4) == -1 && errno == EFAULT);
    CHECK(!option(alias, 1));
    struct ucred u;
    n = sizeof u;
    CHECK(!getsockopt(alias, SOL_SOCKET, SO_PEERCRED, &u, &n));
    CHECK(n == sizeof u && u.pid == getpid() && u.uid == getuid() && u.gid == getgid());
    CHECK(!close(a) && !option(alias, 1));
    CHECK(!SET(alias, &off, 4) && !option(alias, 0));
    CHECK(!SET(b, on, 4) && !option(b, 1) && !option(alias, 0));
    CHECK(!close(b) && !close(alias));
    CHECK(!socketpair(AF_UNIX, style, 0, f));
    CHECK(!option(f[0], 0) && !option(f[1], 0));
    CHECK(!close(f[0]) && !close(f[1]));
    return 0;
}

int main(void) {
    int rc = packet(SOCK_DGRAM);
    if (!rc) rc = packet(SOCK_SEQPACKET);
    if (rc) return rc;
    puts("packet pair options ok");
    return 0;
}
'''


class PairOptions(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'pairoptions'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'packet pair options ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/pairoptions', binary, '--', '/pairoptions'],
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
            self.assertEqual(src.count(old), 1, old)
            path.write_text(src.replace(old, new))

        # Redirect just the packet-pair setter, leaving the shared TCP and
        # named datagram proofs intact. Both branches now incorrectly enable.
        broken = '''if nr == 54 goto pairChange
value = load64 cell
goto output
pairChange:
if n < 4 goto invalid
ok = call userOk buf 4 0
if ok == 0 goto fault
value = load32 buf
if value == 0 goto forceOn
value = 1
forceOn:
value = 1
goto save
reuse:'''
        for old, new, plan, change in (
            ('if opt == 16 goto pairPass', 'if opt == 15 goto pairPass',
             'eq opt (lit 0x10) (eq kind', 'eq opt (lit 0xf) (eq kind'),
            ('if kind != 9 goto unknown', 'if kind != 11 goto unknown',
             'eq kind (lit 0x9) pair reject', 'eq kind (lit 0xb) pair reject'),
            ('if state == 2 goto packetPass', 'if state == 1 goto packetPass',
             'eq style (lit 0x2) packet', 'eq style (lit 0x1) packet'),
            ('if state != 5 goto unknown', 'if state != 1 goto unknown',
             'eq style (lit 0x5) packet', 'eq style (lit 0x1) packet'),
            ('cell = load64 sock 56', 'cell = load64 sock 48',
             'read64 sock (lit 0x38) (fun (base', 'read64 sock (lit 0x30) (fun (base'),
            ('cell = cell + 65536', 'cell = cell + 65544',
             'plus base (lit 0x10000)', 'plus base (lit 0x10008)'),
            ('if nr == 54 goto change\nvalue = load64 cell\ngoto output\nreuse:',
             'if nr == 54 goto wrongInput\nvalue = load64 cell\ngoto output\n'
             'wrongInput:\nbuf = n\ngoto change\nreuse:',
             'userOk send nr buf n\n      (plus base', 'userOk send nr n n\n      (plus base'),
            ('if nr == 54 goto change\nvalue = load64 cell\ngoto output\nreuse:', broken,
             'read32 read64 write64 userOk send nr buf n\n      (plus base',
             'read32 read64 (fun (p off v : V) (k : R) => write64 p off (lit 0x1) k) '
             'userOk send nr buf n\n      (plus base'),
        ):
            with self.subTest(mutation=new):
                baseline = harness._valid_frame('SockOpts')
                mutate('SockOpts', old, new)
                mutate('SockOptsFlow', plan, change)
                harness._assert_repinned_rejected(baseline, b'PairPass')


if __name__ == '__main__':
    unittest.main()
