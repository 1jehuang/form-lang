"""Offline unit checks and real, unprivileged Linux listener activation."""
import configparser
import fcntl
import json
import os
from pathlib import Path
import select
import shlex
import signal
import socket
import subprocess
import tempfile
import time
import unittest

from snapshot import snapshot
from verify_tree import fingerprint, verify

HERE = Path(__file__).resolve().parent


def section(suffix):
    config = configparser.ConfigParser(interpolation=None)
    config.read(HERE / ('form-kernel.' + suffix))
    return config[suffix.title()]


def children(pid):
    return Path(f'/proc/{pid}/task/{pid}/children').read_text().split()


class Activation(unittest.TestCase):
    def test_units(self):
        subprocess.run(['systemd-analyze', 'verify', '--generators=no', '--recursive-errors=yes',
                        HERE / 'form-kernel.socket', HERE / 'form-kernel.service'], check=True, timeout=15)
        for unit, expected in [
            ('socket', dict(ListenSequentialPacket='/run/form-kernel/request.sock', Accept='no',
                            SocketMode='0660', SocketGroup='form-clients', Backlog='16')),
            ('service', dict(StandardInput='socket', CPUQuota='200%', TasksMax='128',
                             MemoryMax='2G', MemorySwapMax='0', KillMode='mixed',
                             SendSIGKILL='no', ExitType='cgroup', User='form-kernel',
                             ReadWritePaths='/var/lib/form-accounts /srv/form-anchors')),
        ]:
            settings = section(unit)
            for key, value in expected.items():
                self.assertEqual(settings[key], value, key)

    def setUp(self):
        self.runtime = self.enterContext(snapshot())
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.pin = base / 'approved.sha256'
        self.pin.write_text(fingerprint(self.runtime, os.geteuid()) + '\n')
        self.pin.chmod(0o444)
        self.address = str(base / 'request.sock')
        self.accounts = base / 'accounts'
        self.anchors = base / 'anchors'
        for path in (self.accounts, self.anchors):
            path.mkdir(mode=0o700)
        settings = dict(item.split('=', 1) for item in shlex.split(section('service')['Environment']))
        self.assertEqual(settings.pop('FORM_ANCHOR_ROOT'), '/srv/form-anchors')
        self.assertEqual(settings['PATH'], '/usr/bin')  # No Lake/Lean at request time.
        self.env = dict(os.environ, FORM_ANCHOR_ROOT=str(self.anchors), **settings)
        for key in ('LISTEN_PID', 'LISTEN_FDS', 'LISTEN_FDNAMES', 'PYTHONPATH', 'PYTHONHOME'):
            self.env.pop(key, None)

    def command(self, key):
        return [arg.replace('/opt/form-lang', str(self.runtime)).replace('/var/lib/form-accounts', str(self.accounts))
                for arg in shlex.split(section('service')[key])]

    def test_runtime_change(self):
        owner = os.geteuid()
        verify(self.runtime, self.pin, owner)
        self.assertEqual(self.command('ExecCondition'), ['/usr/bin/python3','-IB',
            '/usr/libexec/form-verify-tree.py', str(self.runtime), '/etc/form-kernel/runtime.sha256'])
        self.pin.chmod(0o644)
        with self.assertRaisesRegex(ValueError, 'unsafe'):
            verify(self.runtime, self.pin, owner)
        self.pin.chmod(0o444)
        for name in ['scripts/serverless/paired.py', '.lake/build/bin/formcheck', '.lake/serverless/paired.elf']:
            path = self.runtime / name
            original, mode = path.read_bytes(), path.stat().st_mode & 0o777
            try:
                path.chmod(0o644)
                path.write_bytes(bytes([original[0]^1])+original[1:])
                path.chmod(mode)
                with self.assertRaisesRegex(ValueError, 'digest mismatch'):
                    verify(self.runtime, self.pin, owner)
            finally:
                path.chmod(0o644)
                path.write_bytes(original)
                path.chmod(mode)
        directory = self.runtime / 'scripts/serverless'
        shadow = directory / 'json.py'
        try:
            directory.chmod(0o755)
            shadow.touch()
            directory.chmod(0o555)
            with self.assertRaisesRegex(ValueError, 'shadowing'):
                verify(self.runtime, self.pin, owner)
        finally:
            directory.chmod(0o755)
            shadow.unlink(missing_ok=True)
            directory.chmod(0o555)

    def test_storage(self):
        for bad in (self.accounts, self.anchors, None):
            if bad:
                bad.chmod(0o755)
            env = self.env if bad else dict(self.env, FORM_ANCHOR_ROOT=str(self.accounts))
            result = subprocess.run(self.command('ExecStartPre'), env=env, capture_output=True, timeout=5)
            self.assertNotEqual(result.returncode, 0)
            if bad:
                bad.chmod(0o700)

    def connect(self, epoch):
        client = socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        self.addCleanup(client.close)
        client.settimeout(48)
        client.connect(self.address)
        client.sendall(json.dumps({'epoch': epoch, 'bitset': '101001'}).encode())
        return client

    def test_activation(self):
        verify(self.runtime, self.pin, os.geteuid())
        subprocess.run(self.command('ExecStartPre'), env=self.env, check=True, timeout=5)
        subprocess.run(['/usr/bin/python3', self.runtime / 'scripts/serverless/ingress.py',
                        self.accounts / f'{os.getuid()}.db', '--init-fuel', '16'],
                       env=self.env, check=True, timeout=5)
        cmd = ['systemd-socket-activate', '--seqpacket', '--inetd', '-l', self.address,
               '-E', 'FORM_ANCHOR_ROOT', '-E', 'PYTHONDONTWRITEBYTECODE', '-E', 'PYTHONNOUSERSITE',
               '-E', 'PATH', *self.command('ExecStart')]
        with subprocess.Popen(cmd, cwd=self.runtime, env=self.env) as pool:
            try:
                deadline = time.monotonic() + 5
                while not Path(self.address).is_socket():
                    self.assertIsNone(pool.poll())
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(.01)
                self.assertEqual(json.loads(self.connect(0).recv(1024)), {'status': 'result', 'value': 3})
                self.assertEqual(json.loads(self.connect(0).recv(1024)), {'status': 'rejected'})
                self.connect(1)
                self.stop_during_check(pool)
            finally:
                if pool.poll() is None:
                    pool.terminate()
                    try:
                        pool.wait(5)
                    except subprocess.TimeoutExpired:
                        pool.kill()
                        raise

    def checker_pair(self, pool):
        # Pin both PIDs and recheck ancestry before signaling any process.
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            try:
                for worker in children(pool.pid):
                    for guard in children(worker):
                        for child in children(guard):
                            guard_fd = os.pidfd_open(int(guard))
                            self.addCleanup(os.close, guard_fd)
                            child_fd = os.pidfd_open(int(child))
                            self.addCleanup(os.close, child_fd)
                            args = Path(f'/proc/{child}/cmdline').read_bytes().split(b'\0')
                            if (b'scripts/kpages/check.py' in args and child in children(guard)
                                    and guard in children(worker) and worker in children(pool.pid)):
                                return guard_fd, child_fd
            except (ProcessLookupError, FileNotFoundError):
                pass
            time.sleep(.002)
        self.fail('no active checker guardian')

    def stop_during_check(self, pool):
        # Keep the guardian from finishing cleanup until after the lock probe.
        fd, checker = self.checker_pair(pool)
        signal.pidfd_send_signal(fd, signal.SIGSTOP)
        try:
            pool.terminate()
            self.assertEqual(pool.wait(5), 0)
            lock, = self.anchors.glob('*.lock')
            with lock.open('rb') as lane, self.assertRaises(BlockingIOError):
                fcntl.flock(lane, fcntl.LOCK_EX | fcntl.LOCK_NB)
        finally:
            signal.pidfd_send_signal(fd, signal.SIGCONT)
        self.assertTrue(select.select([fd], [], [], 5)[0], 'guardian did not drain')
        self.assertTrue(select.select([checker], [], [], 0)[0], 'checker survived guardian')
        with lock.open('rb') as lane:
            fcntl.flock(lane, fcntl.LOCK_EX | fcntl.LOCK_NB)


if __name__ == '__main__':
    if os.geteuid() == 0:
        raise SystemExit('run as an unprivileged user')
    unittest.main(verbosity=2)
