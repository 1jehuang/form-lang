"""Unprivileged Linux rehearsal using only existing resident build outputs."""
from contextlib import closing
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import stat
import subprocess
import tempfile
import unittest


PACKAGE = Path(__file__).resolve().with_name('package.py')
SOURCE = PACKAGE.parents[2]
CHECKER = '.lake/build/bin/residentCheck'
IMAGE = '.lake/serverless/resident.elf'
PYTHON = '/usr/bin/python3'


def replace(path, data):
    mode = path.stat().st_mode & 0o777
    path.chmod(0o600)
    path.write_bytes(data)
    path.chmod(mode)


class ResidentPackage(unittest.TestCase):
    def cli(self, command, *args, error=None):
        script = PACKAGE if command == 'export' else self.verifier
        result = subprocess.run([PYTHON, '-IBS', script, command, *args], cwd=self.cwd,
                                env={'PATH': '/usr/bin'}, capture_output=True, timeout=15)
        self.assertEqual(result.returncode, 0 if error is None else 1, result.stderr)
        if error is not None:
            self.assertIn(error, result.stderr.decode())
            self.assertEqual(result.stdout, b'')
        return result.stdout

    def setUp(self):
        work = tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR'))
        self.addCleanup(work.cleanup)
        self.base = Path(work.name).resolve()
        self.assertFalse(self.base.is_relative_to(SOURCE))
        self.cwd = self.base / 'empty'
        self.cwd.mkdir(mode=0o700)
        self.verifier = shutil.copyfile(PACKAGE, self.base / 'verifier.py')
        # A separate export stands in for an independently trusted reference.
        self.expected = self.cli('export', self.base / 'baseline')
        self.reference = self.base / 'reference.json'
        self.reference.write_bytes(self.expected)
        self.reference.chmod(0o400)
        self.root = self.base / 'runtime'
        self.assertEqual(self.cli('export', self.root), self.expected)

    def verify(self, error=None):
        actual = self.cli('verify', self.root, self.reference, error=error)
        if error is None:
            self.assertEqual(actual, self.expected)

    def test_inventory_and_no_overwrite(self):
        self.cli('export', self.root, error='File exists')
        self.verify()
        report = json.loads(self.expected)
        self.assertEqual(report['format'], 'form-resident-runtime-v1')
        self.assertEqual(set(report['versions']),
                         {'linux_x86_64', 'libc', 'python', 'sqlite', 'prlimit', 'qemu'})
        self.assertEqual(len(report['files']), 13)
        for path in [self.root, *self.root.rglob('*')]:
            expected = 0o555 if path.is_dir() or path == self.root / CHECKER else 0o444
            self.assertEqual(stat.S_IMODE(path.lstat().st_mode), expected, path)
        digest = sha256(b'form-resident-runtime-v1\0')
        for name, value in sorted(report['files'].items()):
            data = (self.root / name).read_bytes()
            self.assertEqual(data, (SOURCE / name).read_bytes())
            self.assertEqual(sha256(data).hexdigest(), value)
            digest.update(name.encode('ascii') + b'\0' + sha256(data).digest())
        self.assertEqual(digest.hexdigest(), report['content_sha256'])

    def test_modes_links_and_inventory(self):
        kernel = self.root / 'scripts/kernel'
        entry = kernel / 'serve.py'
        for path in [self.root, kernel, entry, self.root / CHECKER]:
            old = path.stat().st_mode & 0o777
            path.chmod(old | 0o200)
            self.verify('unsafe')
            path.chmod(old)
        link = self.base / 'second-name'
        link.hardlink_to(entry)
        self.verify('unsafe file')
        link.unlink()

        # Changing a directory's parent also requires write access to '..'.
        def move(source, dest):
            old = source.stat().st_mode & 0o777
            source.chmod(0o700)
            source.rename(dest)
            dest.chmod(old)

        for path in [entry, kernel, self.root]:
            parent_mode = path.parent.stat().st_mode & 0o777
            path.parent.chmod(0o700)
            move(path, link)
            path.symlink_to(link)
            path.parent.chmod(parent_mode)
            self.verify('noncanonical' if path == self.root else 'unsafe')
            path.parent.chmod(0o700)
            path.unlink()
            move(link, path)
            path.parent.chmod(parent_mode)
        kernel.chmod(0o700)
        (kernel / 'json.py').write_text('raise RuntimeError("imported shadow")\n')
        kernel.chmod(0o555)
        self.verify('unexpected')
        kernel.chmod(0o700)
        (kernel / 'json.py').unlink()
        entry.unlink()
        kernel.chmod(0o555)
        self.verify('missing')

    def test_bytes_without_entry(self):
        for name in [CHECKER, IMAGE, 'scripts/kernel/serve.py', 'scripts/serverless/guard.py']:
            path = self.root / name
            data = path.read_bytes()
            replace(path, bytes([data[0] ^ 1]) + data[1:])
            self.verify('checked witness' if name == IMAGE else 'differ from reference')
            replace(path, data)
        marker = self.base / 'entered'
        replace(self.root / 'scripts/kernel/machine.py', f'open({str(marker)!r}, "w")\n'.encode())
        self.verify('differ from reference')
        self.assertFalse(marker.exists())

    def test_external_reference(self):
        self.reference.chmod(0o600)
        self.verify('unsafe file')
        self.reference.chmod(0o444)
        alias = self.base / 'alias'
        alias.symlink_to(self.reference)
        self.cli('verify', self.root, alias, error='separate canonical reference')
        self.cli('verify', self.root, self.root / IMAGE, error='separate canonical reference')
        for field in ['format', 'content_sha256', 'versions']:
            report = json.loads(self.expected)
            if field == 'versions':
                report[field]['qemu'] += ' changed'
            else:
                report[field] += ' changed'
            replace(self.reference, (json.dumps(report, sort_keys=True, indent=2) + '\n').encode())
            self.verify('differ from reference')

    def test_guarded_activation(self):
        self.verify()  # No code from the tree before this succeeds.
        accounts, anchors = self.base / 'accounts', self.base / 'anchors'
        for path in [accounts, anchors]:
            path.mkdir(mode=0o700)
        uid = str(os.getuid())
        db = accounts / f'{uid}.db'
        env = {'PATH': '/usr/bin', 'FORM_ANCHOR_ROOT': str(anchors)}
        subprocess.run([PYTHON, '-BES', self.root / 'scripts/serverless/ingress.py',
                        db, '--init-fuel', '16'], cwd=self.cwd, env=env, check=True, timeout=5)
        address = str(self.base / 's')

        def request(record, expected):
            with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as peer:
                peer.settimeout(25)
                peer.connect(address)
                peer.sendall(json.dumps(record).encode('ascii'))
                self.assertEqual(json.loads(peer.recv(1024)), expected)
                self.assertEqual(peer.recv(1), b'')

        with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as listener:
            listener.bind(address)
            listener.listen(4)
            cmd = [PYTHON, '-BES', self.root / 'scripts/kernel/serve.py', accounts, uid]
            with subprocess.Popen(cmd, stdin=listener, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  cwd=self.cwd, env=env) as host:
                listener.close()
                try:
                    call = {'epoch': 0, 'input': 41, 'program': '01'}
                    answer = {'status': 'result', 'value': 42}
                    request(call, answer)
                    children = Path(f'/proc/{host.pid}/task/{host.pid}/children')
                    live = children.read_text().split()
                    self.assertEqual(len(live), 2)
                    self.assertTrue(any(Path(f'/proc/{pid}/exe').samefile(self.root / CHECKER)
                                        for pid in live))
                    guard = os.fsencode(self.root / 'scripts/serverless/guard.py')
                    self.assertTrue(any(guard in Path(f'/proc/{pid}/cmdline').read_bytes().split(b'\0')
                                        for pid in live))
                    request(call | {'epoch': 1}, answer)
                    request(call, {'status': 'rejected'})
                    with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as idle:
                        idle.settimeout(5)
                        idle.connect(address)
                        request({'epoch': 2, 'bitset': '101001'}, {'status': 'result', 'value': 3})
                        self.assertEqual(children.read_text().split(), live)
                        host.terminate()  # SIGTERM only to this test's service, never its guardian.
                        self.assertEqual(host.communicate(timeout=35), (b'', b''))
                        self.assertEqual(host.returncode, 0)
                        self.assertEqual(idle.recv(1), b'')
                finally:
                    if host.poll() is None:
                        host.kill()
        lock, = anchors.glob('*.lock')
        with lock.open('rb') as lane:
            fcntl.flock(lane, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with closing(sqlite3.connect(db)) as conn:
            self.assertEqual(conn.execute('SELECT epoch, fuel FROM lane').fetchone(), ('3', '8'))
        self.verify()


if __name__ == '__main__':
    if os.geteuid() == 0:
        raise SystemExit('run as an unprivileged user')
    unittest.main(verbosity=2)
