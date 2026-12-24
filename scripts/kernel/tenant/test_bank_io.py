"""Real KVM regression for two synthetic users on the Linux --pair transport.

Run: /usr/bin/python3 -IBS test_bank_io.py PATH/TO/form-kernel
The launcher needs its sibling form-kernel.elf. Each case uses one fresh Pair,
one public initial image and two independent sets of private pipes. No accounts.
A nonzero guest exit sets only its owner bit (A=1, B=2), even for guest codes
124/126. Global watchdog exit is 124, and a global launch error is a failure.
"""
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import random
import select
import sys
import sysconfig
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive


WALL_MS = 12000
TIMEOUT = WALL_MS / 1000 + 1


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def python_image():
    # Same minimal public system Python as test_pipe_edge.py, plus fcntl.
    py = Path('/usr/bin/python3')
    lib = Path(sysconfig.get_path('stdlib'))
    check(lib.parent == Path('/usr/lib') and py.samefile(sys.executable),
          'run with /usr/bin/python3 -IBS')
    args = ['--elf', py, py]
    for module in (select, fcntl):
        if hasattr(module, '__file__'):
            ext = Path(module.__file__)
            check(ext.parent == lib / 'lib-dynload', f'not a system extension: {ext}')
            args += ['--elf', ext, ext]
    for name in ('os', 'linecache', 'encodings/__init__', 'encodings/aliases',
                 'encodings/ascii', 'encodings/utf_8'):
        path = lib / (name + '.py')
        args += ['--file', path, path]
    return [*args, '--', py, '-IBS', '-c']


def expect(fd, data):
    got = receive(fd, max(1, len(data)), TIMEOUT)
    check(got == data, f'{fd}: wanted {len(data)} bytes {data[:60]!r}, '
                       f'got {len(got)} bytes {got[:60]!r}')


def send(stream, data):
    # Control messages to empty input pipes must fit in a single atomic write.
    check(len(data) <= select.PIPE_BUF and stream.stdin.write(data) == len(data),
          f'short control write: {len(data)} bytes')


@contextmanager
def boot(launcher, script, *, status=0, wall=WALL_MS, flags=(), shell=False):
    image = ['--', '/bin/sh', '-ec'] if shell else python_image()
    args = ['--memory', 256, '--wall-ms', wall, *flags, *image, script]
    with Pair(launcher, args) as pair:
        streams = pair.a, pair.b
        for s in streams:
            os.set_blocking(s.stdin.fileno(), False)
        try:
            yield streams
            for s in streams:
                s.stdin.close()
            result = pair.wait(TIMEOUT)
            check(result == status, f'expected pair exit {status}, got {result}')
            for fd in (pair.a.stdout, pair.a.stderr, pair.b.stdout, pair.b.stderr, pair.log):
                if not fd.closed:
                    expect(fd, b'')
        except Exception:
            if select.select([pair.watchdog], [], [], 0.05)[0]:
                print(f'pair exit {pair.wait(0)} (expected {status})', file=sys.stderr)
            for name, fd in (('A', pair.a.stderr), ('B', pair.b.stderr), ('log', pair.log)):
                if not fd.closed and select.select([fd], [], [], 0)[0]:
                    message = os.read(fd.fileno(), 1024)
                    if message:
                        print(f'{name}: {message!r}', file=sys.stderr)
            raise


READINESS = r'''
import fcntl, os, select
alias = os.dup(0)
p = select.poll()
for fd in (0, alias):
    p.register(fd, select.POLLIN)

def queued(fd):
    # FIONREAD writes exactly a 32-bit int, not the whole 8-byte buffer.
    raw = fcntl.ioctl(fd, 0x541b, b'\xff' * 8)
    assert raw[4:] == b'\xff' * 4
    return int.from_bytes(raw[:4], 'little')

def state(n, mask):
    assert queued(0) == queued(alias) == queued(0) == n
    assert sorted(p.poll(0)) == ([(0, mask), (alias, mask)] if mask else [])

# A finite snapshot is always readable. An open empty live pipe isn't EOF.
state(0, 0)
os.set_blocking(alias, False)
assert not os.get_blocking(0)
try:
    os.read(0, 1)
except BlockingIOError:
    pass
else:
    raise AssertionError('expected EAGAIN')
os.set_blocking(0, True)
assert os.get_blocking(alias)
os.write(1, b'ready')
tag = os.read(alias, 1)
count = {b'A': 1025, b'B': 3097}[tag]
assert os.read(alias, 0) == b''
state(count, select.POLLIN)
assert os.read(0, 257) == tag * 257
state(count - 257, select.POLLIN)
assert os.read(alias, count) == tag * (count - 257)
state(0, 0)
os.write(2, b'drained:' + tag)

# Wait only for HUP, even if data arrives before the writer closes.
hup = select.poll()
hup.register(alias, 0)
assert hup.poll() == [(alias, select.POLLHUP)]
mask = select.POLLIN | select.POLLHUP
left = queued(alias)
state(left, mask)
assert left == int.from_bytes(os.read(alias, 4), 'little')
left -= 4
state(left, mask)
p.unregister(0)
os.close(0)
assert queued(alias) == left
while left:
    part = os.read(alias, left)
    assert part and part == tag * len(part)
    left -= len(part)
    assert queued(alias) == left
assert p.poll(0) == [(alias, mask)]
assert not os.read(alias, 1) and not os.read(alias, 1) and queued(alias) == 0
os.write(1, b'eof:' + tag)
'''


def readiness(launcher):
    with boot(launcher, READINESS) as (a, b):
        for s in (a, b):
            expect(s.stdout, b'ready')
        send(a, b'A' * 1026)
        send(b, b'B' * 3098)
        for s, tag in ((a, b'A'), (b, b'B')):
            expect(s.stderr, b'drained:' + tag)
        for s, tag in ((b, b'B'), (a, b'A')):
            # No reader until HUP. Count past a 16-bit field on ordinary 64 KiB pipes.
            size = min(fcntl.fcntl(s.stdin, fcntl.F_GETPIPE_SZ), 65536)
            tail = size.to_bytes(4, 'little') + tag * (size - 4)
            for offset in range(0, size, select.PIPE_BUF):
                send(s, tail[offset:offset + select.PIPE_BUF])
            s.stdin.close()
            expect(s.stdout, b'eof:' + tag)
            expect(s.stdout, b'')
            expect(s.stderr, b'')


# Odd-sized records cross the 4 KiB input and 16 KiB output chunk limits.
# Each of the four output streams also wraps its 4 MiB ring.
RECORDS = 131
SIZE = 32771
BULK = f'''
import os
for i in range({RECORDS}):
    record = bytearray()
    while len(record) < {SIZE}:
        chunk = os.read(0, {SIZE} - len(record))
        assert chunk
        record.extend(chunk)
    for fd, data in ((1, record), (2, record[::-1])):
        rest = memoryview(data)
        while rest:
            n = os.write(fd, rest)
            assert n > 0
            rest = rest[n:]
    os.sched_yield()
assert not os.read(0, 1)
'''


def interleave(launcher):
    pending, wanted = {}, {}
    with boot(launcher, BULK) as streams:
        for s, tag in zip(streams, b'AB'):
            # Distinct reproducible binary payloads catch swaps of interior chunks.
            rng = random.Random(tag)
            messages = [bytes((tag, i)) + rng.randbytes(SIZE - 2) for i in range(RECORDS)]
            pending[s.stdin] = wanted[s.stdout] = memoryview(b''.join(messages))
            wanted[s.stderr] = memoryview(b''.join(m[::-1] for m in messages))
        # Service all six endpoints concurrently, allowing arbitrary short transfers.
        end = time.monotonic() + TIMEOUT
        while pending or wanted:
            ready, writable, _ = select.select(list(wanted), list(pending), [],
                                               max(0, end - time.monotonic()))
            check(ready or writable, 'bulk transfer stalled')
            for fd in writable:
                n = fd.write(pending[fd][:65535])
                check(n, 'bulk write made no progress')
                pending[fd] = pending[fd][n:]
                if not pending[fd]:
                    del pending[fd]
                    fd.close()
            for fd in ready:
                data = fd.read(65536)
                rest = wanted[fd]
                check(data and rest[:len(data)] == data,
                      f'{fd}: short or corrupt stream at offset {RECORDS * SIZE - len(rest)}')
                wanted[fd] = rest[len(data):]
                if not wanted[fd]:
                    del wanted[fd]


SHELL = r'''
while IFS= read -r message; do
    printf 'out:%s\n' "$message"
    printf 'err:%s\n' "$message" >&2
    case "$message" in
        0|23|124|126) exit "$message";;
    esac
done
printf 'closed\n'
'''


def retired(s):
    for fd in (s.stdout, s.stderr):
        if not fd.closed:
            expect(fd, b'')
    if s.stdin.closed:
        return
    try:
        send(s, b'late')
    except BrokenPipeError:
        return
    raise AssertionError('input remained open after owner retirement')


def early_exit(launcher, first, code):
    def exchange(s, line):
        send(s, line + b'\n')
        expect(s.stdout, b'out:' + line + b'\n')
        expect(s.stderr, b'err:' + line + b'\n')

    with boot(launcher, SHELL, status=(1 << first) if code else 0, shell=True) as streams:
        owner, peer = streams[first], streams[1 - first]
        exchange(peer, b'still here')
        if code is None:
            owner.stdin.close()
            expect(owner.stdout, b'closed\n')
        else:
            exchange(owner, str(code).encode())
        retired(owner)
        exchange(peer, b'after retirement')
        peer.stdin.close()
        expect(peer.stdout, b'closed\n')


CAP = r'''
import os
tag = os.read(0, 1)
os.write(1, tag * 9)
os.write(2, tag * 6)
# Either spend exactly the remaining byte, or exceed it in one write.
amount = os.read(0, 1)
assert amount in (b'1', b'2')
os.write(1 if tag == b'A' else 2, tag * int(amount))
'''


def output_cap(launcher, mask):
    with boot(launcher, CAP, status=mask, flags=('--output-bytes', 16)) as streams:
        for s, tag in zip(streams, (b'A', b'B')):
            send(s, tag)
            expect(s.stdout, tag * 9)
            expect(s.stderr, tag * 6)
        # Expect no partial admission, nor any charge against the survivor.
        for i, s in enumerate(streams):
            if mask & (1 << i):
                send(s, b'2')
                retired(s)
        for i, s in enumerate(streams):
            if not mask & (1 << i):
                send(s, b'1')
                expect(s.stdout if i == 0 else s.stderr, (b'A', b'B')[i])


ISOLATION = r'''
import os
role = os.read(0, 128)
if role == b'peer':
    # An idle blocking read would also consume the peer's tick budget.
    os.set_blocking(0, False)
    os.write(1, b'ready')
    while True:
        try:
            data = os.read(0, 128)
            break
        except BlockingIOError:
            os.sched_yield()
    os.write(1, data)
    os.write(2, data[::-1])
elif role == b'ticks':
    os.write(1, b'spin')
    while True:
        pass
elif role in (b'closed-out', b'closed-err'):
    os.write(1 if role == b'closed-out' else 2, b'no reader')
else:
    # A finite backlog, or more than the 4 MiB ring plus the host pipe.
    blocks = {b'paused': 64, b'late-close': 64, b'overflow': 384}[role]
    for i in range(blocks):
        assert os.write(1, bytes([i % 256]) * 16384) == 16384
    os.write(2, b'queued')
'''


def isolation(launcher, first, role):
    status = 0 if role == b'paused' else 1 << first
    flags = ('--ticks', 80) if role == b'ticks' else ()
    blocked = role in (b'paused', b'overflow', b'late-close')
    with boot(launcher, ISOLATION, status=status, flags=flags) as streams:
        owner, peer = streams[first], streams[1 - first]
        send(peer, b'peer')
        expect(peer.stdout, b'ready')
        if role in (b'closed-out', b'closed-err'):
            (owner.stdout if role == b'closed-out' else owner.stderr).close()
        send(owner, role)
        if role == b'ticks':
            expect(owner.stdout, b'spin')
        if blocked:
            if role != b'overflow':
                expect(owner.stderr, b'queued')
            # Don't drain stdout until the peer has answered a new request.
            # Even the blocked owner's stderr must independently reach EOF.
            expect(owner.stderr, b'')
            capacity = fcntl.fcntl(owner.stdout, fcntl.F_GETPIPE_SZ)
            count = int.from_bytes(fcntl.ioctl(owner.stdout, 0x541b, bytes(4)), 'little')
            check(0 < count == capacity < 1048576, f'not backpressured: {count}/{capacity}')
            if role == b'late-close':
                owner.stdout.close()  # EPIPE while draining a retired owner
        else:
            retired(owner)

        send(peer, b'after')
        expect(peer.stdout, b'after')
        expect(peer.stderr, b'retfa')
        retired(peer)
        if blocked and not owner.stdout.closed:
            # Temporary stalls drain in order. Overflow drops only the failed
            # owner's unsent suffix and must not publish anything after EOF.
            data = b''.join(bytes([i]) * 16384 for i in range(64))
            expect(owner.stdout, data if role == b'paused' else data[:count])
            retired(owner)


def watchdog(launcher):
    with boot(launcher, 'printf ready; while :; do :; done', status=124,
              wall=1000, shell=True) as streams:
        for s in streams:
            expect(s.stdout, b'ready')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: /usr/bin/python3 -IBS test_bank_io.py PATH/TO/form-kernel')
    launcher = Path(sys.argv[1]).resolve(strict=True)

    def run(test, *args):
        start = time.monotonic()
        test(launcher, *args)
        elapsed = time.monotonic() - start
        print(f'PASS {test.__name__}{args} ({elapsed:.3f}s)', flush=True)

    run(readiness)
    run(interleave)
    for i in (0, 1):
        for code in (None, 0, 23, 124, 126):
            run(early_exit, i, code)
        run(output_cap, 1 << i)
        for role in (b'ticks', b'closed-out', b'closed-err', b'paused', b'late-close', b'overflow'):
            run(isolation, i, role)
    run(output_cap, 3)
    run(watchdog)
