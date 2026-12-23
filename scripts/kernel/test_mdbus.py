"""Private D-Bus peers via stock sd-bus, no daemon or bus address."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'D-Bus Add(suu) -> (st) form 4294967301\n'
PROBE = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <systemd/sd-bus.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); _exit(1); } } while (0)
#define OK(x) do { int rc = (x); if (rc < 0) { fprintf(stderr, "%s: %d\n", #x, rc); _exit(1); } } while (0)
#define IFACE "org.example.Math"
#define PATH "/org/example/Math"
static const sd_id128_t id = SD_ID128_MAKE(10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25);

static sd_bus *peer(int fd, int server) {
    sd_bus *bus = NULL;
    OK(sd_bus_new(&bus));
    OK(sd_bus_set_fd(bus, fd, fd));
    if (server) OK(sd_bus_set_server(bus, 1, id)); // EXTERNAL, no anonymous access
    OK(sd_bus_start(bus));
    return bus;
}

static void client(int fd) {
    sd_bus *bus = peer(fd, 0);
    sd_bus_message *reply = NULL;
    OK(sd_bus_call_method(bus, NULL, PATH, IFACE, "Add", NULL, &reply,
                          "suu", "form", UINT32_MAX, 6u));
    sd_id128_t remote;
    OK(sd_bus_get_bus_id(bus, &remote));
    CHECK(sd_id128_equal(remote, id));
    const char *label;
    uint64_t sum;
    CHECK(sd_bus_message_has_signature(reply, "st") > 0);
    CHECK(sd_bus_message_read(reply, "st", &label, &sum) > 0);
    CHECK(!strcmp(label, "form"));
    CHECK(sum == UINT64_C(4294967301));
    printf("D-Bus Add(suu) -> (st) %s %llu\n", label, (unsigned long long)sum);
    CHECK(!fflush(stdout));
    sd_bus_message_unref(reply);
    sd_bus_close_unref(bus);
}

static void serve(sd_bus *bus) {
    for (;;) {
        sd_bus_message *m = NULL;
        int r = sd_bus_process(bus, &m);
        OK(r);
        if (!r) OK(sd_bus_wait(bus, 5000000));
        if (!m) continue;
        if (sd_bus_message_is_signal(m, "org.freedesktop.DBus.Local", "Connected") > 0) {
            sd_bus_message_unref(m);
            continue;
        }
        CHECK(sd_bus_message_is_method_call(m, IFACE, "Add") > 0);
        CHECK(!strcmp(sd_bus_message_get_path(m), PATH));
        CHECK(sd_bus_message_has_signature(m, "suu") > 0);
        const char *label;
        uint32_t a, b;
        CHECK(sd_bus_message_read(m, "suu", &label, &a, &b) > 0);
        CHECK(!strcmp(label, "form") && a == UINT32_MAX && b == 6);
        OK(sd_bus_reply_method_return(m, "st", label, (uint64_t)a + b));
        sd_bus_message_unref(m);
        OK(sd_bus_flush(bus));
        return;
    }
}

int main(void) {
    int pair[2], status;
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        CHECK(!close(pair[0]));
        client(pair[1]);
        _exit(0);
    }
    CHECK(!close(pair[1]));
    sd_bus *bus = peer(pair[0], 1);
    serve(bus);
    CHECK(waitpid(pid, &status, 0) == pid && WIFEXITED(status));
    sd_bus_close_unref(bus);
    return WEXITSTATUS(status);
}
'''


class MDBus(unittest.TestCase):
    def build(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'mdbus'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary,
                        '-lsystemd'], cwd=self.cwd,
                       input=source.encode(), check=True, timeout=30)

    def native(self):
        return subprocess.run([self.binary], cwd=self.cwd, env={},
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=10)

    def test_native(self):
        self.build()
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)

    def test_wrong_reply(self):
        self.build(PROBE.replace('(uint64_t)a + b', '(uint64_t)a + b - 1'))
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)
        self.assertIn(b'failed: sum == UINT64_C(4294967301)', result.stderr)

    def test_linux_abi(self):
        import test_machine
        self.build()
        native = self.native()
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/mdbus', self.binary)
                result = subprocess.run([*self.args, '--', '/mdbus'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
