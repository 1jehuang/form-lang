"""Linux test transport for form-kernel --pair. Never uses an account or network.

The caller supplies only a public base image and a public startup command.
Each session owns three unidirectional byte pipes. No tenant name, path or
wire field is used to choose an endpoint. There is no reconnect or replay.
"""

from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import select
import signal
import time
from types import SimpleNamespace


def _channel(stack, child, target, read):
    rd, wr = os.pipe2(os.O_CLOEXEC)
    host_fd, remote_fd = (wr, rd) if read else (rd, wr)
    with os.fdopen(remote_fd, 'rb' if read else 'wb', buffering=0) as end:
        host = stack.enter_context(os.fdopen(host_fd, 'wb' if read else 'rb', buffering=0))
        # Move every source beyond all destinations before *any* dup2.
        src = fcntl.fcntl(end, fcntl.F_DUPFD_CLOEXEC, 7)
        child.callback(os.close, src)
        if target != 2:
            os.set_blocking(src, False)
        child.actions.append((os.POSIX_SPAWN_DUP2, src, target))
    return host


class Pair(ExitStack):
    """A fresh, finite pair. close() also kills the watchdog on test failure."""

    def __init__(self, launcher, args, *, adjust=None):
        super().__init__()
        self.pid = None
        self.status = None
        launcher = str(Path(launcher).resolve(strict=True))
        with ExitStack() as init, ExitStack() as child:
            init.callback(self.close)
            child.actions = []

            def channel(fd, read=False):
                return _channel(self, child, fd, read)

            self.a = SimpleNamespace(stdin=channel(0, True), stdout=channel(1), stderr=channel(5))
            self.b = SimpleNamespace(stdin=channel(3, True), stdout=channel(4), stderr=channel(6))
            self.log = channel(2)
            if adjust is not None:
                adjust(child.actions)
            self.pid = os.posix_spawn(launcher, [launcher, '--pair', *map(str, args)],
                                      {'PATH': '/usr/bin:/bin', 'LANG': 'C'},
                                      file_actions=child.actions, setsigmask=())
            self.callback(self._stop)
            self.watchdog = os.pidfd_open(self.pid)
            self.callback(os.close, self.watchdog)
            init.pop_all()

    def _stop(self):
        if self.status is None:
            try:
                os.kill(self.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self._reap()

    def _reap(self):
        pid, status = os.waitpid(self.pid, 0)
        assert pid == self.pid
        self.status = os.waitstatus_to_exitcode(status)
        return self.status

    def wait(self, timeout=10):
        if self.status is not None:
            return self.status
        if not select.select([self.watchdog], [], [], timeout)[0]:
            raise TimeoutError('launcher did not terminate')
        return self._reap()


def receive(fd, size, timeout=10):
    """Read exactly size bytes or fewer at EOF. Never retry a worker call."""
    data = bytearray()
    end = time.monotonic() + timeout
    while len(data) < size:
        if not select.select([fd], [], [], max(0, end - time.monotonic()))[0]:
            raise TimeoutError(f'only received {len(data)} / {size} bytes')
        part = os.read(fd.fileno(), size - len(data))
        if not part:
            break
        data.extend(part)
    return bytes(data)
