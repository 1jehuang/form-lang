"""One private session daemon and two sequential stock clients in one guest."""
from pathlib import Path
import os
import signal
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
DAEMON = '/usr/bin/dbus-daemon'
SEND = '/usr/bin/dbus-send'
CONFIG = '''<busconfig>
  <type>session</type>
  <listen>unix:path={directory}/bus</listen>
  <auth>EXTERNAL</auth>
  <policy context="default">
    <allow user="*"/>
    <allow send_destination="org.freedesktop.DBus"/>
    <allow receive_sender="*"/>
  </policy>
</busconfig>
'''
EXPECTED = b'   array [\n      org.freedesktop.DBus      :1.0   ]\nPing OK\n'
PROBE = r'''
#include <stdio.h>
#include <unistd.h>
#include <signal.h>
#include <sys/wait.h>
#include <string.h>

static int call(const char *bus, const char *method) {
    int status;
    pid_t child = fork();
    if (child == 0) {
        execl("/usr/bin/dbus-send", "dbus-send", bus, "--print-reply=literal",
              "--reply-timeout=5000", "--dest=org.freedesktop.DBus",
              "/org/freedesktop/DBus", method, (char *)0);
        _exit(127);
    }
    return child > 0 && waitpid(child, &status, 0) == child && status == 0;
}

int main(int argc, char **argv) {
    int ready[2], status;
    char bus[160], config[160], path[108], line[256];
    if (argc != 2 || strlen(argv[1]) > 102 || pipe(ready)) return 1;
    snprintf(path, sizeof path, "%s/bus", argv[1]);
    snprintf(bus, sizeof bus, "--bus=unix:path=%s", path);
    snprintf(config, sizeof config, "--config-file=%s/session.conf", argv[1]);
    pid_t daemon_pid = fork();
    if (daemon_pid < 0) return 2;
    if (!daemon_pid) {
        close(ready[0]);
        if (dup2(ready[1], 1) < 0) _exit(126);
        close(ready[1]);
        execl("/usr/bin/dbus-daemon", "dbus-daemon", config, "--nofork",
              "--nopidfile", "--nosyslog", "--print-address=1", (char *)0);
        _exit(127);
    }
    close(ready[1]);
    FILE *stream = fdopen(ready[0], "r");
    size_t n = strlen(bus + 6);
    int ok = stream && fgets(line, sizeof line, stream) &&
             !strncmp(line, bus + 6, n) && !strncmp(line+n, ",guid=", 6);
    if (stream) fclose(stream);
    ok = ok && call(bus, "org.freedesktop.DBus.ListNames") &&
               call(bus, "org.freedesktop.DBus.Peer.Ping");
    if (kill(daemon_pid, SIGTERM) || waitpid(daemon_pid, &status, 0) != daemon_pid)
        return 3;
    unlink(path);
    if (!ok || status != 0) return 4;
    puts("Ping OK");
    return 0;
}
'''


class SessionBusApp(unittest.TestCase):
    def native(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=Path.cwd())
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.assertRegex(str(root), r'\A[/a-zA-Z0-9_.-]+\Z')
        (root / 'session.conf').write_text(CONFIG.format(directory=root))
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-x', 'c', '-', '-o', root/'probe'],
                       input=source.encode(), env=dict(os.environ, TMPDIR=str(root)),
                       check=True, timeout=30)
        with subprocess.Popen([root/'probe', root], cwd=root, env={'HOME': str(root)},
                              start_new_session=True, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
            try:
                out, err = p.communicate(timeout=20)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                raise
            return p.returncode, out, err

    def test_native(self):
        code, out, err = self.native()
        self.assertEqual((code, out), (0, EXPECTED), err)

    def test_wrong_method(self):
        code, out, err = self.native(PROBE.replace('Peer.Ping', 'Peer.NotPing'))
        self.assertEqual(code, 4, err)
        self.assertIn(b'UnknownMethod', err)
        self.assertNotIn(b'Ping OK', out)

    def test_linux_abi(self):
        code, out, err = self.native()
        self.assertEqual((code, out), (0, EXPECTED), err)
        args = ['--elf', '/probe', self.root/'probe', '--elf', DAEMON, DAEMON,
                '--elf', SEND, SEND]
        for target, data in {
            '/tmp/session.conf': CONFIG.format(directory='/tmp'),
            '/etc/machine-id': '3d90fd1d70a449ef8f2253923ffe5672\n',
            '/etc/passwd': 'root:x:0:0:root:/tmp:/bin/sh\nuser:x:1000:1000:user:/tmp:/bin/sh\n',
            '/etc/group': 'root:x:0:\nuser:x:1000:\n',
            '/etc/nsswitch.conf': 'passwd: files\ngroup: files\n',
        }.items():
            fixture = self.root / Path(target).name
            fixture.write_text(data)
            args.extend(['--file', target, fixture])
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--wall-ms', '45000', *args, '--', '/probe', '/tmp'],
                                   cwd=self.root, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=55)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + out +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)


if __name__ == '__main__':
    unittest.main()
