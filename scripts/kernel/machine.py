"""One private resident guest and one independent streaming Lean predictor.

The guardian owns all lane locks until the entire VM process tree has exited.
Only a local socketpair is attached to COM1. The same paused VM that passes
inventory gets the sealed ELF. No account filenames or locks enter the guest.
"""
from contextlib import contextmanager, ExitStack
import fcntl
import hashlib
import os
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SERVER = ROOT / 'scripts/serverless'
sys.path.insert(0, str(SERVER))
from isolation import command

IMAGE = ROOT / '.lake/serverless/resident.elf'
CHECKER = ROOT / '.lake/build/bin/residentCheck'
# ServiceResidentWitnessElf.resident, not a build-time recalculation.
SHA256 = '17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657'
LEASE = 3600
TIMEOUT = 15
RECORD = struct.Struct('<QQBBBQQ')
MAX = 2**64 - 1


class GuestExit(RuntimeError):
    def __init__(self, status):
        self.status = status
        super().__init__('no verified clean guest exit')


def sealed(image):
    with image.open('rb') as source:
        data = source.read(105929)
    if len(data) != 105928 or hashlib.sha256(data).hexdigest() != SHA256:
        raise RuntimeError('resident image differs from the checked witness')
    fd = os.memfd_create('resident', os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC)
    try:
        if os.write(fd, data) != len(data):
            raise OSError('short image write')
        fcntl.fcntl(fd, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW |
                    fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL)
        return fd
    except BaseException:
        os.close(fd)
        raise


def _left(end):
    left = end - time.monotonic()
    if left <= 0:
        raise TimeoutError('resident transaction deadline exceeded')
    return left


def _receive(stream, n, end):
    data = bytearray()
    while len(data) < n:
        stream.settimeout(_left(end))
        block = stream.recv(n - len(data))
        if not block:
            raise RuntimeError('incomplete resident exchange')
        data.extend(block)
    return bytes(data)


def _send(stream, data, end):
    stream.settimeout(_left(end))
    stream.sendall(data)


def _end(stream, end):
    stream.settimeout(_left(end))
    if stream.recv(1):
        raise RuntimeError('trailing output after drain')


@contextmanager
def guest(locks):
    # Pass the private UART as the child stdout descriptor already handled
    # by the paired guardian, without changing that pinned implementation.
    # The VM uses fd 1 as a duplex socket, not as a stdout text stream.
    with ExitStack() as lifetime:
        with ExitStack() as launch:
            uart, peer = socket.socketpair()
            lifetime.enter_context(uart)
            launch.enter_context(peer)
            cancelled, cancel = os.pipe2(os.O_CLOEXEC)
            lifetime.callback(os.close, cancel)
            launch.callback(os.close, cancelled)
            host = os.pidfd_open(os.getpid())
            launch.callback(os.close, host)
            fd = sealed(IMAGE)
            launch.callback(os.close, fd)
            argv = command(f'/proc/self/fd/{fd}')
            i = argv.index('-serial')
            if argv[i+1] != 'stdio':
                raise RuntimeError('unexpected serial profile')
            argv[i:i+2] = ['-chardev', 'socket,id=serial,fd=1', '-serial', 'chardev:serial']
            args = [sys.executable, '-I', '-B', SERVER/'guard.py', str(host), str(peer.fileno()),
                    str(LEASE), str(fd), str(cancelled), '1', 'prlimit', '--core=0', '--nofile=128',
                    '--as=2147483648', '--fsize=0', f'--cpu={LEASE}', '--', *argv]
            proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                    stderr=subprocess.DEVNULL, start_new_session=True,
                                    pass_fds=(host, fd, peer.fileno(), cancelled, *locks))
        try:
            yield uart
            out, _ = proc.communicate(timeout=TIMEOUT)
            if proc.returncode or out != b'33\n':
                raise GuestExit(out if not proc.returncode else None)
        finally:
            # Wake the guardian, not the VM process group. It holds duplicate
            # flock handles even if the process calling us dies right here.
            if proc.poll() is None:
                try:
                    os.write(cancel, b'x')
                except BrokenPipeError:
                    pass
                proc.wait(timeout=TIMEOUT)
            proc.stdout.close()


@contextmanager
def predictor():
    stream, peer = socket.socketpair()
    with stream:
        with peer:
            # Lean reserves large virtual stacks even on tiny inputs. Bound
            # its address space separately from the 32 MiB guest process.
            proc = subprocess.Popen(['prlimit', '--core=0', '--nofile=128', '--as=4294967296',
                                     '--fsize=0', f'--cpu={LEASE}', '--', CHECKER],
                                    stdin=peer, stdout=peer, stderr=subprocess.DEVNULL,
                                    env=os.environ | {'LEAN_NUM_THREADS': '1'})
        try:
            yield stream
            if proc.wait(timeout=TIMEOUT):
                raise RuntimeError('resident predictor failed')
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=TIMEOUT)


def _mask(slots):
    if not slots or not all(type(i) is int and 0 <= i < 16 for i in slots):
        raise ValueError('expected 1 to 16 distinct account slots')
    return sum(1 << i for i in slots)


def _framed(data):
    return struct.pack('<H', len(data)) + data


def _book(accounts):
    """Private checker rows only, in the order specified by the mask."""
    data = bytearray()
    for i in sorted(accounts):
        epoch, fuel, bucket = accounts[i]
        data += struct.pack('<QQ', epoch, fuel)
        if bucket is None:
            data.append(0)
        else:
            stamp, credit = bucket
            data += struct.pack('<BQQ', 1, stamp + 2**63, credit)
    return bytes(data)


class Machine:
    """Trusted, synchronous driver, never exposed as a tenant API."""
    def __init__(self, uart, model, accounts, review):
        self.uart = uart
        self.model = model
        self._review = review
        self.slots = frozenset(accounts)
        self.count = 0
        self.nonce = secrets.randbelow(MAX) + 1
        header = struct.pack('<QH', self.nonce, _mask(accounts))
        header += b''.join(struct.pack('<QQ', *accounts[i][:2]) for i in sorted(accounts))
        end = time.monotonic() + TIMEOUT
        _send(self.model, _framed(header), end)
        expected = self._predict(_book(accounts), 20, end)
        self._match(expected[:7], end)
        self._send(header, end)
        self._match(expected[7:], end)
        self.ready = True

    def _predict(self, data, n, end):
        _send(self.model, _framed(data), end)
        return _receive(self.model, n, end)

    def _send(self, data, end):
        _send(self.uart, data, end)

    def _match(self, expected, end):
        raw = _receive(self.uart, len(expected), end)
        if raw != expected:
            raise RuntimeError('resident bytes disagree with the Lean prediction')
        return raw

    def batch(self, packets):
        if not self.ready:
            raise RuntimeError('resident session stopped')
        self.ready = False
        end = time.monotonic() + TIMEOUT
        data = struct.pack('<H', _mask(packets))
        if not self.slots.issuperset(packets) or self.count + len(packets) > MAX:
            raise ValueError('unavailable lane or exhausted sequence')
        for owner in sorted(packets):
            packet = packets[owner]
            if type(packet) is not bytes or len(packet) > 268:
                raise ValueError('invalid outer packet')
            data += struct.pack('<H', len(packet)) + packet
        # Validate the entire prediction before releasing even the mask.
        # The service also checks this exact immutable body against grants
        # and the prediction against newly read, settled account snapshots.
        n = len(packets)
        expected = bytes(self._predict(data, n*RECORD.size + 12, end))
        if (len(expected) != n*RECORD.size + 12 or
                expected[-12:] != b'NEXT' + struct.pack('<Q', self.count + n)):
            raise RuntimeError('incomplete resident prediction')
        replies = {}
        for j in range(n):
            nonce, number, owner, tag, value, epoch, fuel = RECORD.unpack_from(expected, RECORD.size*j)
            if (nonce != self.nonce or number != self.count + j + 1 or owner not in packets
                    or owner in replies or tag > 3 or tag != 3 and value):
                raise RuntimeError('uncorrelated or noncanonical reply')
            replies[owner] = (tag, value, epoch, fuel)
        # The independent copy comes from the granted requests. Neither it
        # nor the settled book goes to the guest. A raw diagnostic can
        # contain unchanged refusals. Session._review forbids those.
        approved, settled = self._review(data, replies.copy())
        if type(approved) is not bytes or settled.keys() != replies.keys():
            raise RuntimeError('missing resident readback')
        _send(self.model, _framed(approved) + _framed(_book(settled)), end)
        paid = all(tag != 0 for tag, *_ in replies.values())
        if _receive(self.model, 1, end) != bytes([paid]):
            raise RuntimeError('resident settlement verdict disagrees')
        self._send(data, end)
        for j in range(n):
            off = RECORD.size * j
            raw = self._match(expected[off:off+RECORD.size], end)
            self.count += 1
            self._send(raw[:17], end)
        self._match(expected[-12:], end)
        self.ready = True
        return replies

    def finish(self):
        if not self.ready:
            raise RuntimeError('incomplete resident transaction')
        self.ready = False
        end = time.monotonic() + TIMEOUT
        stop = b'\0\0'
        expected = self._predict(stop, 12, end)
        self._send(stop, end)
        self._match(expected, end)
        _end(self.model, end)
        _end(self.uart, end)


@contextmanager
def boot(accounts, locks, review):
    with guest(locks) as uart, predictor() as model:
        machine = Machine(uart, model, accounts, review)
        yield machine
        machine.finish()
