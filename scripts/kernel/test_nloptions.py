"""Route-socket option metadata, without binding or sending a message."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/netlink.h>
#include <stdio.h>
#include <sys/socket.h>
#include <unistd.h>

#define CHECK(c) do { if (!(c)) return __LINE__; } while (0)
#define FAIL(c,e) CHECK((c) == -1 && errno == (e))
static int get(int fd, int option) {
    int v = -1;
    socklen_t n = sizeof v;
    return getsockopt(fd, SOL_SOCKET, option, &v, &n) || n != sizeof v ? -1 : v;
}
int main(int argc, char **argv) {
    int guest = argc == 2;
    for (int type = 2; type <= 3; type++) {
        int s = socket(AF_NETLINK, type, NETLINK_ROUTE);
        CHECK(s >= 0);
        int alias = dup(s);
        CHECK(alias >= 0);
        CHECK(get(s, SO_TYPE) == type && get(s, SO_DOMAIN) == AF_NETLINK);
        CHECK(get(s, SO_PROTOCOL) == 0 && get(s, SO_ERROR) == 0);
        int v = 1;
        socklen_t n = 4;
        if (guest) {
            for (int o = 11; o <= 12; o++) {
                FAIL(setsockopt(s, SOL_NETLINK, o, &v, 4), ENOPROTOOPT);
                FAIL(getsockopt(s, SOL_NETLINK, o, &v, &n), ENOPROTOOPT);
            }
        }
        for (int o = SO_SNDBUF; o <= SO_RCVBUF; o++) {
            int initial = get(s, o);
            CHECK(guest ? initial == 212992 : initial > 0);
            FAIL(setsockopt(s, SOL_SOCKET, o, &v, 3), EINVAL);
            FAIL(setsockopt(s, SOL_SOCKET, o, NULL, 4), EFAULT);
            CHECK(get(s, o) == initial);
            int floor = o == SO_SNDBUF ? 4608 : 2304;
            v = 0;
            CHECK(!setsockopt(s, SOL_SOCKET, o, &v, 4) && get(alias, o) == floor);
            v = 12345;
            CHECK(!setsockopt(alias, SOL_SOCKET, o, &v, 4) && get(s, o) == 24690);
            n = 2;
            v = 0x12340000;
            CHECK(!getsockopt(s, SOL_SOCKET, o, &v, &n) && n == 2 && v == 0x12346072);
            FAIL(getsockopt(s, SOL_SOCKET, o, NULL, &n), EFAULT);
            FAIL(getsockopt(s, SOL_SOCKET, o, &v, NULL), EFAULT);
            v = -1;
            CHECK(!setsockopt(alias, SOL_SOCKET, o, &v, 4));
            int max = get(s, o);
            CHECK(guest ? max == 8388608 : max >= 24690);
            v = 0x7fffffff;
            CHECK(!setsockopt(s, SOL_SOCKET, o, &v, 4) && get(alias, o) == max);
        }
        CHECK(!close(s) && get(alias, SO_TYPE) == type && !close(alias));
    }
    puts("netlink options ok");
    return 0;
}
'''

class NlOptions(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'nloptions'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=tmp.name, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(result, b'netlink options ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/nloptions', binary, '--', '/nloptions', 'guest'],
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

        for law, old, new, match, replacement in (
            (b'ArchFlow_optionCall', 'if kind == 25 goto socket',
             'if kind == 26 goto socket', None, None),
            (b'ArchFlow_optionCall_select', 'state = 2304', 'state = 2305', None, None),
            (b'ArchFlow_optionCall_select', 'cell = sock + 40', 'cell = sock + 48', None, None),
            (b'ArchFlow_optionCall_select', 'netlink:\nvalue = 0\nif level != 0x1 goto unknown',
             'netlink:\nvalue = 0\nif level != 270 goto unknown', None, None),
            (b'NlBufferSafe', 'nlChange:\nif n < 0x4 goto invalid', 'nlChange:\nif n < 3 goto invalid',
             'let four := lit 0x4;\n  let cap', 'let four := lit 0x3;\n  let cap'),
            (b'NlBufferSafe', 'nlChange:\nif n < 0x4 goto invalid\nok = call userOk buf 0x4 0',
             'nlChange:\nif n < 0x4 goto invalid\nok = call userOk buf 3 0',
             '(userOk buf (lit 0x4) z (fun (ok : V) =>\n    eq ok z (fail',
             '(userOk buf (lit 0x3) z (fun (ok : V) =>\n    eq ok z (fail'),
            (b'NlBufferSafe', 'value = value + value', 'value = value + 1',
             'write64 cell z (plus v v)', 'write64 cell z (plus v (lit 0x1))'),
            (b'NlBufferSafe', 'if value < state goto nlMin', 'if value < 1 goto nlMin',
             'lt v floor (save floor)', 'lt v (lit 0x1) (save floor)'),
        ):
            with self.subTest(mutation=new):
                baseline = harness._valid_frame('SockOpts')
                mutate('SockOpts', old, new)
                if match is not None:
                    mutate('SockOptsFlow', match, replacement)
                harness._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
