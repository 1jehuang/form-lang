"""Resident transport. The caller must independently validate service and freshness."""
import math
import os
import re
import selectors
import subprocess
import tempfile
import time
from struct import unpack_from

_LIMIT = 4 << 20
_DONE = b'FORM CONTROL DONE'
_BANNER = b'Form Kernel: x86_64\n'


class _Frames:
    def __init__(self):
        self.pending = bytearray()
        self.channels = [bytearray() for _ in range(3)]
        self.total = 0
        self.done = False

    def feed(self, chunk):
        self.total += len(chunk)
        if self.total > _LIMIT or self.done:
            raise ValueError('oversized or trailing resident output')
        buf = self.pending
        buf.extend(chunk)
        pos = 0
        while pos < len(buf):
            tag = buf[pos]
            if tag not in (1, 2, 3):
                raise ValueError('terminal or unknown resident frame')
            if len(buf) - pos < 3:
                break
            _, size = unpack_from('<BH', buf, pos)
            if not 0 < size <= 16384:
                raise ValueError('bad resident frame size')
            end = pos + 3 + size
            if end > len(buf):
                break
            stream = self.channels[tag - 1]
            start = len(stream)
            stream.extend(buf[pos + 3:end])
            pos = end
            if tag != 3 and b'\n' in stream[start:]:
                tail = stream[max(0, start - len(_DONE) - 1):]
                if _DONE + b'\n' in tail or _DONE + b'\r\n' in tail:
                    if (pos != len(buf) or self.channels[2] != _BANNER
                            or sum(s.count(_DONE) for s in self.channels[:2]) != 1
                            or not stream.endswith((b'\n' + _DONE + b'\n', b'\n' + _DONE + b'\r\n'))):
                        raise ValueError('invalid resident completion')
                    self.done = True
        del buf[:pos]


def collect(d, cmd, seconds):
    """Collect a live prefix from trusted efi_guest._qemu arguments, never an exit."""
    args = list(cmd)
    for flag, value in (('-debugcon', 'file:wire'), ('-serial', 'file:serial'), ('-nic', 'none')):
        if args.count(flag) != 1 or args[args.index(flag)+1:][:1] != [value]:
            raise ValueError('unexpected resident command')
    if '-net' in args or '-netdev' in args or not math.isfinite(seconds) or seconds <= 0:
        raise ValueError('invalid resident configuration')
    args[args.index('-debugcon') + 1] = 'stdio'
    frames = _Frames()
    deadline = time.monotonic() + seconds
    with (tempfile.TemporaryFile(dir=d) as diagnostics,
          subprocess.Popen(args, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)},
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=diagnostics) as child):
        try:
            with selectors.DefaultSelector() as events:
                events.register(child.stdout, selectors.EVENT_READ)
                while True:
                    left = deadline - time.monotonic()
                    if left <= 0:
                        raise TimeoutError('resident deadline')
                    if not events.select(0 if frames.done else left):
                        if not frames.done or time.monotonic() >= deadline:
                            raise TimeoutError('resident deadline')
                        if child.poll() is not None:
                            raise ValueError('resident already exited')
                        break
                    chunk = os.read(child.stdout.fileno(), 65536)
                    if not chunk:
                        raise ValueError('resident EOF')
                    frames.feed(chunk)
        finally:
            if child.poll() is None:
                child.terminate()
            try:
                status = child.wait(timeout=2)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise RuntimeError('resident QEMU did not stop cleanly')
        # A guest exit, crash or unexpected QEMU warning is not a live run.
        diagnostics.seek(0)
        message = diagnostics.read(1024)
        expected = rb'qemu-system-x86_64: terminating on signal 15 from pid %d \([^)\n]+\)\n' % os.getpid()
        if status or not re.fullmatch(expected, message):
            raise RuntimeError(f'unexpected QEMU termination {status}: {message!r}')
        return tuple(map(bytes, frames.channels))
