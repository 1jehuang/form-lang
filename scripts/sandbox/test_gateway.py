"""Run Jcode's pinned Form gateway test with a single-worker Form SSH peer.

Run as a normal user. Only the new network namespace has the test listener.
The Rust fixture requires a private address on port 22, not 127.0.0.1.
"""
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import volume
from test_host import Fixture, require, verify_release

ADDRESS = '10.254.254.1'
TEST = 'serverless_runtime::sandbox::tests::pinned_form_guest_end_to_end'


def isolate():
    uid, gid = os.getuid(), os.getgid()
    require(uid != 0 and uid == os.geteuid(), 'run as a regular KVM user')
    os.unshare(os.CLONE_NEWUSER | os.CLONE_NEWNET)
    Path('/proc/self/uid_map').write_text(f'0 {uid} 1\n')
    Path('/proc/self/setgroups').write_text('deny\n')
    Path('/proc/self/gid_map').write_text(f'0 {gid} 1\n')
    require(socket.if_nameindex() == [(1, 'lo')], 'expected only isolated loopback')
    subprocess.run(['/usr/bin/ip', 'link', 'set', 'lo', 'up'], check=True)
    subprocess.run(['/usr/bin/ip', 'addr', 'add', ADDRESS + '/32', 'dev', 'lo'], check=True)


def exercise(directory, release, binary):
    isolate()
    fixture = Fixture(directory, release)
    pin = (fixture.etc / 'ssh/ssh_host_ed25519_key.pub').read_text().strip()
    env = dict(PATH='/usr/bin:/bin', HOME=str(directory), TMPDIR=str(directory),
               JCODE_HOME=str(directory / '.jcode'), JCODE_TEST_SESSION='1', JCODE_NO_TELEMETRY='1',
               JCODE_TEST_GUEST_KEY=str(directory / 'device'), JCODE_TEST_GUEST_PIN=pin,
               JCODE_TEST_GUEST_IP=ADDRESS)
    sessions = []
    log = directory / 'gateway.log'
    with socket.socket() as listener, log.open('wb') as output:
        listener.bind((ADDRESS, 22))
        listener.listen(4)
        listener.settimeout(.2)
        with subprocess.Popen([binary, '--ignored', '--exact', TEST], cwd=directory,
                              env=env, stdout=output, stderr=subprocess.STDOUT) as client:
            end = time.monotonic() + 90
            try:
                while client.poll() is None:
                    require(time.monotonic() < end, 'gateway timeout')
                    try:
                        stream, _ = listener.accept()
                    except TimeoutError:
                        continue
                    with stream:
                        require(len(sessions) < 8, 'unexpected SSH retry')
                        args = fixture.server(directory / f'ssh-{len(sessions)}')
                        sessions.append(subprocess.Popen(args, stdin=stream, stdout=stream,
                                                         stderr=output, env={'PATH': env['PATH']}))
                for server in sessions:
                    server.wait(timeout=15)
            finally:
                for peer in [client, *sessions]:
                    if peer.poll() is None:
                        peer.kill()
                        peer.wait()
    result = log.read_text(errors='replace')
    require(client.returncode == 0 and '1 passed' in result, result[-4096:])
    # Each of the four connections first checks a wrong host pin. Only the
    # correct key can cause a probe or tool dispatch, one of each per channel.
    require(len(sessions) == 8 and volume.restore(fixture.state, fixture.account) == 8,
            'expected four real probes and four committed gateway calls')
    print('PASS: Jcode mobile and mixed-device turns, pinned SSH, KVM, idle cleanup and durable reconnect')


if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit('usage: test_gateway.py RELEASE SHA256 JCODE_APP_CORE_TEST_BINARY')
    os.umask(0o077)
    root = Path(sys.argv[1]).resolve(strict=True)
    verify_release(root, sys.argv[2])
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp).resolve(), root, Path(sys.argv[3]).resolve(strict=True))
