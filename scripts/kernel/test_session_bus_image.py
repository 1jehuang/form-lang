"""Compare stock D-Bus driver replies on Linux and the published guest."""
import os
from pathlib import Path
import selectors
import subprocess
import tempfile
import unittest

from test_distro_boot import ENV, KERNEL, archive, base_tree

CONFIG = '''<busconfig>
  <listen>unix:path=bus.sock</listen>
  <auth>EXTERNAL</auth>
  <policy context="default">
    <allow user="*"/>
    <allow receive_sender="*"/>
    <allow send_destination="org.freedesktop.DBus"/>
    <deny send_destination="org.freedesktop.DBus" send_interface="org.freedesktop.DBus" send_member="ListNames"/>
  </policy>
</busconfig>
'''
DAEMON = '/usr/bin/dbus-daemon --nofork --nosyslog --config-file=bus.conf --print-address=1'
SEND = ('/usr/bin/dbus-send --bus=unix:path=bus.sock --print-reply=literal '
        '--reply-timeout=5000 --dest=org.freedesktop.DBus /org/freedesktop/DBus')
QUERY = 'org.freedesktop.DBus.NameHasOwner string:org.freedesktop.DBus'
DENIED = 'org.freedesktop.DBus.ListNames'
SCRIPT = f'''cd /tmp
coproc {{ exec {DAEMON}; }}
pid=$COPROC_PID
trap 'kill "$pid"; wait "$pid"' EXIT
read -r address <&"${{COPROC[0]}}"
[[ $address == unix:path=bus.sock,* ]]
{SEND} {QUERY}
status=0
error=$({SEND} {DENIED} 2>&1) || status=$?
printf '%s:%s\\n' "$status" "${{error%%:*}}"
'''


def native(work):
    (work / 'bus.conf').write_text(CONFIG)
    opts = dict(cwd=work, env=ENV, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    with subprocess.Popen(DAEMON.split(), **opts) as daemon:
        try:
            with selectors.DefaultSelector() as ready:
                ready.register(daemon.stdout, selectors.EVENT_READ)
                if not ready.select(5) or not os.read(daemon.stdout.fileno(), 512).startswith(
                        b'unix:path=bus.sock,'):
                    raise RuntimeError('private bus failed to start')
            good = subprocess.run((SEND + ' ' + QUERY).split(), **opts, check=True, timeout=10)
            bad = subprocess.run((SEND + ' ' + DENIED).split(), **opts,
                                 stderr=subprocess.STDOUT, timeout=10)
            return good.stdout + b'%d:%s\n' % (bad.returncode, bad.stdout.partition(b':')[0])
        finally:
            daemon.terminate()
            try:
                daemon.wait(timeout=3)
            except subprocess.TimeoutExpired:
                daemon.kill()


class SessionBusImage(unittest.TestCase):
    def test_private_driver(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            expected = native(work)
            self.assertEqual(expected.split(), [b'boolean', b'true', b'1:Error',
                                                b'org.freedesktop.DBus.Error.AccessDenied'])
            root = work / 'root'
            root.mkdir()
            base_tree(root, ('bash', 'dbus-daemon', 'dbus-send'))
            (root / 'tmp/bus.conf').write_text(CONFIG)
            etc = root / 'etc'
            etc.mkdir()
            (etc / 'passwd').write_text('root:x:0:0::/tmp:/bin/sh\nform:x:1000:1000::/tmp:/bin/sh\n')
            (etc / 'group').write_text('root:x:0:\nform:x:1000:\n')
            (etc / 'machine-id').write_text('0123456789abcdef0123456789abcdef\n')
            image = work / 'bus.cpio'
            archive(root, image)
            p = subprocess.run([KERNEL, '--kvm', '--wall-ms', '20000', '--initramfs', image,
                                '--env', 'LC_ALL=C', '--', '/usr/bin/bash', '-ec', SCRIPT],
                               cwd=work, env=ENV, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=40)
            self.assertEqual(p.returncode, 0, p.stderr[-500:])
            self.assertEqual(p.stdout, expected, p.stderr[-500:])


if __name__ == '__main__':
    unittest.main()
