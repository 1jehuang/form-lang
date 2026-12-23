"""Detached tmux pane round trip in a private Linux namespace and Form."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ENV = dict(PATH='/usr/bin:/bin', HOME='/tmp/home', SHELL='/bin/sh',
           TERM='xterm', LC_ALL='C', TMPDIR='/tmp')
FILES = {
    '/etc/passwd': 'root:x:0:0:probe:/tmp/home:/bin/sh\nuser:x:1000:1000:probe:/tmp/home:/bin/sh\n',
    '/etc/group': 'root:x:0:\nuser:x:1000:\n',
    '/tmp/pane': r'''set -e
[ -t 0 ] && [ -t 1 ] && [ -t 2 ] || exit 1
printf 'ready\n'
read -r number
printf 'answer=%d\n' "$((number * 7))"
read -r end
[ "$end" = done ]
''',
}
JOB = r'''set -eu
umask 077
cd /tmp
mkdir home private
sock=/tmp/private/server
client() { tmux -N -S "$sock" -f /dev/null "$@"; }
tmux -D -S "$sock" -f /dev/null </dev/null &
server=$!
trap 'kill "$server" 2>/dev/null || :; wait "$server" || :' EXIT
retry() {
    kill -0 "$server"
    attempts=$((attempts + 1))
    [ "$attempts" -lt 100 ] || exit 1
    sleep 0.02
}
attempts=0
while [ ! -S "$sock" ]; do retry; done
client set-option -s set-clipboard off
client new-session -d -s probe -x 80 -y 10 /bin/sh /tmp/pane
client list-sessions -F '#{session_name}:#{session_windows}:#{session_attached}'
capture() { client capture-pane -p -t probe:; }
attempts=0
while :; do
    screen=$(capture)
    [ "$screen" = ready ] && break
    retry
done
client send-keys -t probe: 6 Enter
attempts=0
while :; do
    screen=$(capture)
    case "$screen" in *answer=*) break;; esac
    retry
done
printf '%s\n' "$screen"
client send-keys -t probe: done Enter
attempts=0
while :; do
    sessions=$(client list-sessions -F '#{session_name}')
    [ -z "$sessions" ] && break
    retry
done
client kill-server
wait "$server"
trap - EXIT
# A foreground server may leave a stale socket in the disposable directory.
if client list-sessions >/dev/null 2>&1; then exit 1; fi
printf 'closed\n'
'''
EXPECTED = 'probe:1:0\nready\n6\nanswer=42\nclosed\n'


def fixtures(root):
    for guest, content in FILES.items():
        path = root / Path(guest).name
        path.write_text(content)
        yield guest, path


class TmuxApp(unittest.TestCase):
    def native(self, job=JOB):
        # Namespace init reaps descendants and kills even detached PTY users
        # on timeout. No host /run, accounting helper, home or host terminal.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            cmd = ['/usr/bin/taskset', '-c', str(min(os.sched_getaffinity(0))),
                   '/usr/bin/bwrap', '--unshare-all', '--die-with-parent',
                   '--new-session', '--uid', '0', '--gid', '0',
                   '--ro-bind', '/usr', '/usr', '--tmpfs', '/usr/lib/utempter',
                   '--symlink', 'usr/bin', '/bin', '--symlink', 'usr/lib', '/lib',
                   '--symlink', 'usr/lib', '/lib64', '--dev', '/dev',
                   '--proc', '/proc', '--tmpfs', '/tmp', '--chdir', '/tmp']
            for guest, path in fixtures(Path(work)):
                cmd.extend(['--ro-bind', path, guest])
            result = subprocess.run([*cmd, '/bin/sh', '-c', job], cwd=work,
                                    stdin=subprocess.DEVNULL, env=ENV, timeout=15,
                                    capture_output=True, text=True, check=True)
        self.assertEqual(result.stderr, '')
        self.assertEqual(result.stdout, EXPECTED)
        return result.stdout

    def test_native(self):
        self.native()

    def test_bad_output(self):
        with self.assertRaisesRegex(AssertionError, 'answer=49'):
            self.native(JOB.replace('probe: 6 Enter', 'probe: 7 Enter'))

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                for exe in ('/bin/sh', '/usr/bin/tmux', '/usr/bin/mkdir', '/usr/bin/sleep'):
                    app.elf(exe)
                app.data('/usr/lib/locale/C.utf8/LC_CTYPE')
                for guest, path in fixtures(app.cwd):
                    app.data(guest, path)
                self.assertEqual(app.launch('/bin/sh', '-c', JOB, **ENV), expected)


if __name__ == '__main__':
    unittest.main()
