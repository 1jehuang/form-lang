"""Stock curl against a private HTTP/1.1 fixture, without an IP transport."""
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest

EXPECTED = ('GET /bytes HTTP/1.1 200 exit=0 body=4100ff0d0a42\n'
            'GET /missing HTTP/1.1 404 exit=22 body=\n')
PROBE = r'''
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

static int exchange(int listener, const char *path, int missing) {
    int output[2];
    if (pipe(output)) return 1;
    pid_t client = fork();
    if (client < 0) return 2;
    if (!client) {
        close(listener);
        close(output[0]);
        if (dup2(output[1], 1) != 1) _exit(126);
        close(output[1]);
        char *args[] = {"/usr/bin/curl", "-q", "--silent", "--fail", "--http1.1",
            "--noproxy", "*", "--unix-socket", (char *)path, "-A", "form-test",
            missing ? "http://127.0.0.1/missing" : "http://127.0.0.1/bytes", NULL};
        char *env[] = {NULL};
        execve(args[0], args, env);
        _exit(127);
    }
    close(output[1]);
    int peer = accept(listener, NULL, NULL);
    if (peer < 0) return 3;
    char request[512] = {0};
    size_t used = 0;
    while (!strstr(request, "\r\n\r\n")) {
        ssize_t n = read(peer, request + used, sizeof request - used - 1);
        if (n <= 0) return 4;
        used += n;
    }
    const char *line = missing ? "GET /missing HTTP/1.1" : "GET /bytes HTTP/1.1";
    const char *headers = "\r\nHost: 127.0.0.1\r\nUser-Agent: form-test\r\nAccept: */*\r\n\r\n";
    if (used != strlen(line) + strlen(headers) || memcmp(request, line, strlen(line)) ||
        memcmp(request + strlen(line), headers, strlen(headers))) return 5;
    request[strlen(line)] = 0;
    static const char ok[] = "HTTP/1.1 200 OK\r\nContent-Length: 6\r\nConnection: close\r\n\r\nA\0\xff\r\nB";
    static const char bad[] = "HTTP/1.1 404 Not Found\r\nContent-Length: 4\r\nConnection: close\r\n\r\ngone";
    const char *reply = missing ? bad : ok;
    size_t left = missing ? sizeof bad - 1 : sizeof ok - 1;
    while (left) {
        ssize_t n = write(peer, reply, left);
        if (n <= 0) return 6;
        reply += n;
        left -= n;
    }
    close(peer);
    unsigned char body[64];
    used = 0;
    for (;;) {
        if (used == sizeof body) return 7;
        ssize_t n = read(output[0], body + used, sizeof body - used);
        if (n < 0) return 8;
        if (!n) break;
        used += n;
    }
    close(output[0]);
    int status;
    if (waitpid(client, &status, 0) != client || !WIFEXITED(status)) return 9;
    printf("%s %.3s exit=%d body=", request, (missing ? bad : ok) + 9, WEXITSTATUS(status));
    for (size_t i = 0; i < used; ++i) printf("%02x", (unsigned)body[i]);
    puts("");
    return 0;
}

int main(int argc, char **argv) {
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    if (argc != 2 || strlen(argv[1]) >= sizeof addr.sun_path) return 10;
    strcpy(addr.sun_path, argv[1]);
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0 || bind(fd, (struct sockaddr *)&addr, sizeof addr) || listen(fd, 1)) return 11;
    int rc = exchange(fd, argv[1], 0);
    if (!rc) rc = exchange(fd, argv[1], 1);
    close(fd);
    unlink(argv[1]);
    return rc;
}
'''


class CurlApp(unittest.TestCase):
    def native(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name) / 'probe'
        subprocess.run(['cc', '-static', '-Wall', '-O2', '-x', 'c', '-', '-o', self.binary],
                       input=source.encode(), env=dict(os.environ, TMPDIR=tmp.name),
                       check=True, timeout=30)
        with subprocess.Popen([self.binary, 'http.sock'], cwd=tmp.name, env={},
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True, text=True) as p:
            try:
                out, err = p.communicate(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                raise
            self.assertEqual(p.returncode, 0, (out, err))
            return out

    def test_native(self):
        self.assertEqual(self.native(), EXPECTED)

    def test_corrupt_body(self):
        # Same length, status, and bytes before NUL. Only the payload check distinguishes it.
        out = self.native(PROBE.replace(r'\xff', r'\xfe'))
        self.assertEqual(out, EXPECTED.replace('00ff', '00fe'))
        self.assertNotEqual(out, EXPECTED)

    def test_guest(self):
        import test_machine
        native = self.native()
        self.assertEqual(native, EXPECTED)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/probe', self.binary)
                app.elf('/usr/bin/curl')
                self.assertEqual(app.launch('/probe', '/tmp/http.sock'),
                                 test_machine.FormKernel.banner.decode() + native)


if __name__ == '__main__':
    unittest.main()
