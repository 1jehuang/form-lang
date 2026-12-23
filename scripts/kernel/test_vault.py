"""Host-only Linux AMD64 regression. No VM or supervisor is executed.
Tests exercise unlinked launcher behavior, not release admission.
"""
import ctypes
import fcntl
import multiprocessing
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SRC = Path(__file__).resolve().parent
FORM = os.environ.get('FORM', SRC.parents[1] / 'form')


class Vault(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        for name in ('Frame.form', 'VaultLayout.form', 'Words.form', 'VaultFlow.form', 'VaultLaw.form', 'VaultStage.form'):
            shutil.copyfile(SRC / name, cls.root / name)
        run = (SRC / 'HostSys.form').read_text()
        start = run.index('machine .globl fk_5_runSys')
        stub = run[start:run.index('machine ret', start) + len('machine ret')]
        subprocess.run(['as', '-o', 'sys.o'], input=stub.replace('machine ', '') + '\n',
                       cwd=cls.root, text=True, check=True)
        source = (SRC / 'Vault.form').read_text()
        source = source.replace('system implements HostProfile', 'system')
        # Inject ENOSYS at precisely one publication barrier, leaving recovery intact.
        before, publish = source.split('proc volPublish ')
        for tag, fd in [('store', None), ('file', 'fd'), ('directory', 'dir')]:
            text = source
            if fd:
                sync = f'call runSys {fd} 0 0 0 74'
                if publish.count(sync) != 1:
                    raise AssertionError(sync)
                text = before + 'proc volPublish ' + publish.replace(sync, sync[:-2] + '9999')
            (cls.root / 'Vault.form').write_text(text)
            for cmd in ([FORM, '--assembly', 'Vault.form', 'test.s', '--unverified'],
                        ['as', '-o', 'test.o', 'test.s'],
                        ['ld', '-shared', '-Bsymbolic', '-z', 'noexecstack', '-o',
                         tag + '.so', 'test.o', 'sys.o']):
                subprocess.run(cmd, cwd=cls.root, check=True, stdout=subprocess.DEVNULL)

    def setUp(self):
        self.path = Path(tempfile.mkdtemp(dir=self.root))
        self.image = self.path / 'form.volume'
        self.pending = self.path / 'form.pending'

    def boot(self, action=None, *, path=None, tag='store', reject=False):
        def child():
            lib = ctypes.CDLL(str(self.root / (tag + '.so')))
            lib.volIO.argtypes = [ctypes.c_uint64] * 4 + [ctypes.c_void_p]
            lib.volIO.restype = ctypes.c_int64
            buf = ctypes.create_string_buffer(16384)

            def io(op, a=0, n=0, b=0):
                return lib.volIO(op, a, b, n, buf)

            self.assertEqual(io(1), -19)
            self.assertEqual(lib.volOpen(os.fsencode(path or self.path)), int(not reject))
            if reject:
                self.assertEqual(io(1), -5)
            if action:
                action(io, buf)

        worker = multiprocessing.get_context('fork').Process(target=child)
        worker.start()
        worker.join(10)
        if worker.is_alive():
            worker.kill()
            worker.join()
        self.assertEqual(worker.exitcode, 0)

    def seed(self, io, buf):
        self.assertEqual(io(1), 0)
        self.assertEqual(io(3), 0)
        buf[:3] = b'old'
        self.assertEqual(io(4, 0, 3), 3)
        self.assertEqual(io(5, 3), 0)

    def old(self, io, buf):
        self.assertEqual(io(1), 3)
        self.assertEqual(io(2, 0, 3), 3)
        self.assertEqual(buf[:3], b'old')

    def test_interruption(self):
        def interrupt(io, buf):
            self.assertEqual(io(3), 0)
            self.assertEqual(io(4, 0, 1), 1)
            self.old(io, buf)

        self.boot(self.seed)
        self.boot(interrupt)
        self.assertTrue(self.pending.exists())
        self.boot(self.old)
        self.assertFalse(self.pending.exists())

    def test_sync_errors(self):
        def fail(io, buf):
            self.assertEqual(io(3), 0)
            buf[:3] = b'new'
            self.assertEqual(io(4, 0, 3), 3)
            self.assertEqual(io(5, 3), -5)
            for op in range(1, 6):
                self.assertEqual(io(op), -5)

        self.boot(self.seed)
        self.boot(fail, tag='file')
        self.boot(self.old)
        self.boot(fail, tag='directory')
        self.boot()
        self.assertEqual(self.image.read_bytes()[24:], b'new')

    def test_bounds(self):
        def write(io, buf):
            for args in [(0,), (6,), (1, 1), (3, 0, 1), (3, 0, 0, 1),
                         (4, 0, 1), (5, 1), (2, 0, 1)]:
                self.assertEqual(io(*args), -22)
            self.assertEqual(io(3), 0)
            for args in [(4,), (4, 1, 1), (4, -1, 1), (4, 0, 16385), (5,)]:
                self.assertEqual(io(*args), -22)
            self.assertEqual(io(4, 0, 1), 1)
            self.assertEqual(io(5, 2), -22)
            self.assertEqual(io(3), 0)
            buf[:] = bytes(range(256)) * 64
            for i in range(4096):
                self.assertEqual(io(4, i * 16384, 16384), 16384)
            self.assertEqual(io(4, 1 << 26, 1), -22)
            self.assertEqual(io(5, 1 << 26), 0)
            self.assertEqual(io(5, 1 << 26), -22)

        def read(io, buf):
            self.assertEqual(io(1), 1 << 26)
            for args in [(2,), (2, -1, 1), (2, (1 << 26) - 1, 2), (2, 0, 16385)]:
                self.assertEqual(io(*args), -22)
            self.assertEqual(io(2, (1 << 26) - 2, 2), 2)
            self.assertEqual(buf[:2], b'\xfe\xff')

        self.boot(write)
        self.boot(read)

    def test_damage(self):
        self.boot(self.seed)
        data = self.image.read_bytes()
        for broken in (b'', data[:-1], data + b'X', *(data[:i] + bytes([data[i] ^ 1]) +
                        data[i + 1:] for i in (0, 8, 16, 24))):
            self.image.write_bytes(broken)
            self.boot(reject=True)
            self.assertEqual(self.image.read_bytes(), broken)

    def test_grant(self):
        self.boot(path='relative', reject=True)
        link = self.root / 'alias'
        link.symlink_to(self.path)
        self.boot(path=link, reject=True)
        self.path.chmod(0o750)
        self.boot(reject=True)
        self.path.chmod(0o700)
        fd = os.open(self.path, os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            self.boot(reject=True)
        finally:
            os.close(fd)
        target = self.path / 'other'
        target.write_bytes(b'keep')
        target.chmod(0o600)
        for name in (self.pending, self.image):
            name.symlink_to(target)
            self.boot(reject=True)
            name.unlink()
            os.link(target, name)
            self.boot(reject=True)
            name.unlink()
        self.boot(self.seed)
        self.assertEqual(target.read_bytes(), b'keep')


if __name__ == '__main__':
    unittest.main()
