"""Linux x86-64. Test the published monitor and negative Form controls."""
import concurrent.futures
import fcntl
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


class Monitor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(scratch.cleanup)
        cls.out = Path(scratch.name)
        cls.binary = cls.out / 'form-tenant'
        subprocess.run([HERE / 'build.sh', cls.out], check=True, timeout=90)

    def start(self, *args):
        # Separate pipes, distinct open file descriptions. Only the child's
        # end is nonblocking. Reserve sources above every dup2 destination.
        actions, handles, clients = [], [], {}
        for target in (0, 1, 3, 4, 5, 6, 7, 8):
            r, w = os.pipe()
            src, peer = (r, w) if target in (0, 3, 5, 7) else (w, r)
            os.set_blocking(src, False)
            high = fcntl.fcntl(src, fcntl.F_DUPFD_CLOEXEC, 10)
            os.close(src)
            handles.append(high)
            actions.append((os.POSIX_SPAWN_DUP2, high, target))
            clients[target] = os.fdopen(peer, 'wb' if peer == w else 'rb', buffering=0)
            self.addCleanup(clients[target].close)
        try:
            self.pid = os.posix_spawn(self.binary, [str(self.binary), *args], {}, file_actions=actions)
        finally:
            for fd in handles:
                os.close(fd)
        self.addCleanup(self.abort)
        return clients

    def abort(self):
        if self.pid:
            os.kill(self.pid, signal.SIGKILL)
            os.waitpid(self.pid, 0)
            self.pid = None

    def transfers(self, ends, routes, expected):
        def send(src, data):
            with ends[src] as f:
                return f.write(data)

        with concurrent.futures.ThreadPoolExecutor(max_workers=9) as pool:
            try:
                writes = [pool.submit(send, src, data) for src, _, data in routes]
                reads = [pool.submit(ends[dst].read) for _, dst, _ in routes]
                for (_, _, data), read, write in zip(routes, reads, writes):
                    self.assertEqual(write.result(timeout=10), len(data))
                    self.assertTrue(read.result(timeout=10) == data)
                _, raw = pool.submit(os.waitpid, self.pid, 0).result(timeout=5)
                self.pid = None
                self.assertEqual(os.waitstatus_to_exitcode(raw), expected)
            finally:
                self.abort()

    def test_duplex(self):
        ends = self.start('2')
        # First fill the A worker output pipe. Its reader starts only after
        # B has already made progress in both directions.
        fcntl.fcntl(ends[1], fcntl.F_SETPIPE_SZ, 4096)
        ends[3].write(b'x' * 4096)
        self.assertTrue(select.select([ends[1]], [], [], 3)[0])
        ends[3].write(b'y' * 4096)
        for src, dst in ((5, 8), (7, 6)):
            ends[src].write(b'\0B\n')
            self.assertTrue(select.select([ends[dst]], [], [], 3)[0])
            self.assertEqual(ends[dst].read(3), b'\0B\n')
        self.assertEqual(ends[1].read(4096), b'x' * 4096)
        self.assertTrue(select.select([ends[1]], [], [], 3)[0])
        self.assertEqual(ends[1].read(4096), b'y' * 4096)
        self.transfers(ends, [(src, dst, bytes([src]) + os.urandom(131073 + src))
                              for src, dst in ((0, 4), (3, 1), (5, 8), (7, 6))], 0)

    def test_peer_fault(self):
        ends = self.start('2')
        ends[8].close()
        ends[5].write(b'this write must fail in the monitor')
        ends[5].close()
        self.transfers(ends, [(7, 6, b'half close'), (0, 4, b'A\0' * 30000), (3, 1, b'bye')], 2)

    def test_single(self):
        ends = self.start()
        ends[5].write(b'unused endpoint')
        self.transfers(ends, [(0, 4, b'one'), (3, 1, b'two')], 0)
        self.assertEqual(ends[8].read(), b'')
        self.assertEqual(ends[6].read(), b'')
        self.assertEqual(subprocess.run([self.binary, '20'], timeout=3).returncode, 64)

    def test_laws_reject_unsafe_plans(self):
        for src in [*HERE.glob('Tenant*.form'), HERE.parent / 'Words.form']:
            shutil.copyfile(src, self.out / src.name)
        cases = [('TenantRunFlow', 'turn (lit 0x5) (lit 0x8)', 'turn (lit 0x5) (lit 0x4)'),
                 ('TenantRunFlow', 'outB d (fun', 'outA d (fun'),
                 ('TenantRunFlow', 'sweep u v w x', 'sweep w v u x'),
                 ('TenantTransferFlow', 'input src page max', 'input src page (lit 0x1001)'),
                 ('TenantTransferFlow', 'lt max count bad', 'lt (lit 0x1001) count bad'),
                 ('TenantTransferFlow', 'close dst (fun', 'close src (fun')]
        for stem, old, new in cases:
            with self.subTest(old=old):
                path = self.out / (stem + '.form')
                saved = path.read_text()
                self.assertEqual(saved.count(old), 1)
                try:
                    path.write_text(saved.replace(old, new))
                    bad = subprocess.run([ROOT / 'form', '--check', self.out / 'TenantTrace.form'],
                                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20)
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertRegex(bad.stdout, r'declaration tenant\w+ failed type checking')
                finally:
                    path.write_text(saved)

    def test_publication(self):
        src = self.out / 'tree/scripts/kernel/tenant'
        src.mkdir(parents=True)
        for path in [*HERE.glob('Tenant*.form'), HERE / 'quote.awk', HERE / 'build.sh']:
            shutil.copy(path, src)
        # The real model gate seals FormLang and its adapters before checking
        # the tenant profile. Stage the unchanged closure, not a dummy gate.
        for path in [*HERE.parent.glob('*.awk'), *HERE.parent.glob('check-*.sh'),
                     HERE.parent / 'Words.form', HERE.parent / 'BuildABI.form',
                     HERE.parent / 'BuildEncoding.form']:
            (src.parent / path.name).symlink_to(path)
        for dest, real in [(src.parent / 'machine', HERE.parent / 'machine'),
                           (src.parent / 'recipes', HERE.parent / 'recipes'),
                           (src.parents[2] / 'FormLang', ROOT / 'FormLang'),
                           (src.parents[2] / 'form', ROOT / 'form'),
                           (src.parents[2] / 'bootstrap', ROOT / 'bootstrap')]:
            dest.symlink_to(real)
        artifacts = (self.binary, self.binary.with_suffix('.model'), self.binary.with_suffix('.work'))
        previous = {path: path.read_bytes() for path in artifacts}
        source = src / 'TenantRun.form'
        text = source.read_text()
        self.assertEqual(text.count('tenantTurn 0 4'), 1)
        source.write_text(text.replace('tenantTurn 0 4', 'tenantTurn 0 8'))
        result = subprocess.run([src / 'build.sh', self.out], text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=120)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('architecture source closure differs', result.stdout)
        for path, data in previous.items():
            self.assertEqual(path.read_bytes(), data, path.name)


if __name__ == '__main__':
    unittest.main()
