"""Differential anonymous-pipe epoll smoke, using the system Python only."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


PROBE = r'''
import os, select
I, O, ET = select.EPOLLIN, select.EPOLLOUT, select.EPOLLET
flags = os.O_CLOEXEC | os.O_NONBLOCK
block = b'x' * 4096

def edge(ep, fd, mask):
    got = ep.poll(0)
    assert got == ([(fd, mask)] if mask else []), (got, mask)
    assert not ep.poll(0), 'duplicate edge'

with select.epoll() as ep:
    for _ in range(2):  # reuse the ring and descriptor numbers
        r, w = os.pipe2(flags)
        ep.register(r, I | ET | select.EPOLLRDHUP)
        for i in range(17):  # wrap a 64 KiB ring with non-aligned transfers
            data = bytes([i]) * 4095
            assert os.write(w, data) == len(data)
            edge(ep, r, I)
            assert os.read(r, len(data)) == data
        os.write(w, b'a')
        edge(ep, r, I)
        os.write(w, b'')
        edge(ep, r, 0)
        os.write(w, b'b')  # a new write even though a byte is still pending
        edge(ep, r, I)
        os.close(os.dup(w))
        edge(ep, r, 0)
        os.close(w)
        edge(ep, r, I | select.EPOLLHUP)
        assert os.read(r, 2) == b'ab' and not os.read(r, 1)
        os.close(r)

    for first in (1, 4095):
        r, w = os.pipe2(flags)
        ep.register(w, O | ET)
        edge(ep, w, O)
        os.write(w, b'a')
        assert os.read(r, 1) == b'a'
        edge(ep, w, 0)  # no write was blocked by lack of space
        for _ in range(512):
            try:
                assert os.write(w, block) == len(block)
            except BlockingIOError:
                break
        else:
            raise AssertionError('unexpected pipe capacity')
        edge(ep, w, 0)
        assert len(os.read(r, first)) == first
        # The byte ring can signal OUT before Linux frees a page. Consume
        # any early edge, then exercise a blocked atomic writer's retry.
        assert ep.poll(0) in ([], [(w, O)])
        try:
            os.write(w, block)
        except BlockingIOError:
            pass
        else:
            raise AssertionError('partial atomic write')
        edge(ep, w, 0)  # failed writes do not create readiness
        assert len(os.read(r, 4096 - first)) == 4096 - first
        edge(ep, w, O)
        assert os.write(w, block) == len(block)
        os.close(os.dup(r))
        edge(ep, w, 0)
        os.close(r)
        edge(ep, w, select.EPOLLERR)  # full, no OUT
        os.close(w)
print('pipe edges ok')
'''


class PipeEdge(unittest.TestCase):
    launcher = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'

    def test_epoll_pipe(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as cwd:
            def run(*argv):
                result = subprocess.run(argv, cwd=cwd, env={'PATH': '/usr/bin:/bin'},
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
                self.assertEqual((result.returncode, result.stderr), (0, b''), result.stdout)
                return result.stdout

            py = '/usr/bin/python3'
            paths = run(py, '-IBS', '-c', 'import select, sysconfig; '
                        'print(sysconfig.get_path("stdlib")); print(select.__file__)')
            lib, ext = map(Path, paths.decode().splitlines())
            self.assertEqual(lib.parent, Path('/usr/lib'))
            self.assertEqual(ext.parent, lib / 'lib-dynload')
            args = [self.launcher, '--kvm', '--memory', '192', '--wall-ms', '8000',
                    '--elf', py, py, '--elf', ext, ext]
            for module in ('os', 'linecache', 'encodings/__init__', 'encodings/aliases',
                           'encodings/ascii', 'encodings/utf_8'):
                path = lib / (module + '.py')
                args += ['--file', path, path]
            command = [py, '-IBS', '-c', PROBE]
            self.assertEqual(run(*command), b'pipe edges ok\n')
            self.assertEqual(run(*args, '--', *command), b'pipe edges ok\n')


if __name__ == '__main__':
    unittest.main()
