"""Stock tmux with a detached interactive Bash pane and two PTY inputs."""
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, archive, base_tree

INIT = r'''#!/bin/sh
set -eu
umask 077
export HOME=${CONTROL_HOME:-/tmp} SHELL=/usr/bin/bash TERM=xterm LC_ALL=C PATH=/usr/bin
cd "$HOME"
sock=$HOME/s
# Own the foreground server. Clients cannot silently start another server.
/usr/bin/tmux -D -f /dev/null -S "$sock" &
server=$!
# The batch clients pass stdio with SCM_RIGHTS. Only regular file grants
# cross that boundary. The actual shell still uses tmux's own PTY pair.
: > client.in
client() {
    local status=0
    /usr/bin/tmux -N -f /dev/null -S "$sock" "$@" <client.in >client.out 2>client.err || status=$?
    /usr/bin/cat client.out
    /usr/bin/cat client.err >&2
    return "$status"
}
cleanup() {
    kill -KILL "$server" 2>/dev/null || :
    wait "$server" 2>/dev/null || :
}
trap cleanup EXIT
n=0
until client list-sessions 2>/dev/null; do
    kill -0 "$server"
    n=$((n+1))
    [ "$n" -lt 100 ] || exit 81
done
client new-session -d -s probe -x 120 -y 24 /usr/bin/bash --noprofile --norc -i
client list-sessions -F '#{session_name}:#{session_attached}'
client send-keys -t probe: -l "[[ -t 0 && -t 1 && \$- == *i* ]] && printf '\\nproduct:%d\\n' \$((7*$1))"
client send-keys -t probe: Enter
n=0
while :; do
    pane=$(client capture-pane -p -t probe:)
    case "
$pane
" in
        *"
product:"*) break ;;
    esac
    n=$((n+1))
    [ "$n" -lt 100 ] || exit 82
done
while IFS= read -r line; do
    case "$line" in product:*) printf '%s\n' "$line" ;; esac
done <<EOF
$pane
EOF
client kill-session -t probe
client list-sessions -F '#{session_name}'
client kill-server
wait "$server"
trap - EXIT
printf 'closed\n'
'''

CASES = [('6', b'probe:0\nproduct:42\nclosed\n'), ('9', b'probe:0\nproduct:63\nclosed\n')]


class TmuxSession(unittest.TestCase):
    def test_native(self):
        for value, expected in CASES:
            with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as home:
                with subprocess.Popen(['/usr/bin/bash', '-c', INIT, 'init', value],
                                      cwd=home, env=dict(ENV, CONTROL_HOME=home),
                                      stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, start_new_session=True) as proc:
                    try:
                        out, err = proc.communicate(timeout=15)
                    except BaseException:
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        raise
                    self.assertEqual((proc.returncode, out, err), (0, expected, b''))
            self.assertFalse(Path(home).exists())

    def test_guest(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp) / 'root'
            root.mkdir()
            base_tree(root, ('bash', 'tmux', 'cat'))
            # tmux selects a UTF-8 LC_CTYPE even with a C-locale caller.
            locale = Path('/usr/lib/locale/C.utf8/LC_CTYPE')
            target = root / locale.relative_to('/')
            target.parent.mkdir(parents=True)
            target.write_bytes(locale.read_bytes())
            (root / 'init').write_text(INIT)
            (root / 'init').chmod(0o755)
            image = Path(tmp) / 'session.cpio'
            archive(root, image)
            for value, expected in CASES:
                result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '512',
                                         '--initramfs', image, '--', '/init', value],
                                        cwd=tmp, env=ENV, input=b'', capture_output=True, timeout=600)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (0, BANNER + expected + b'\nForm Kernel: exit 0x0 \n', b''))


if __name__ == '__main__':
    unittest.main()
