"""One account per local Linux block volume. Never pass the committed directory to KVM.

The trusted operator owns the ancestors and mount. Only this service writes here.
An explicit genesis record distinguishes a new account from loss of its data.
"""
import asyncio
from contextlib import asynccontextmanager, contextmanager
import fcntl
import hashlib
import os
from pathlib import Path
import re
import stat
import struct
import sys
import tempfile


MAGIC = b'FORMWS01'
HEADER = struct.Struct('>8s32sQ32s')
MAX_VOLUME = (64 << 20) + 24
BLOCK = 1 << 20


def require(ok):
    if not ok:
        raise ValueError('invalid Form workspace')


def digest(value):
    require(re.fullmatch('[0-9a-f]{64}', value))
    return bytes.fromhex(value)


def private(path):
    require(path.is_absolute() and path.resolve(strict=True) == path)
    info = path.stat()
    require(info.st_uid == os.geteuid() and info.st_mode == stat.S_IFDIR | 0o700)


@contextmanager
def regular(path, mode, limit):
    def opener(name, flags):
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
    with open(path, mode, opener=opener) as file:
        info = os.fstat(file.fileno())
        require(info.st_mode == stat.S_IFREG | 0o600 and info.st_uid == os.geteuid()
                and info.st_nlink == 1 and info.st_size <= limit)
        yield file


def directory(path):
    return os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)


def sync_dir(path):
    fd = directory(path)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def initialize(root, account):
    """Offline provisioning only. A failed init is never interpreted as a fresh disk."""
    owner = digest(account)
    require(root.is_absolute() and root.parent.resolve(strict=True) == root.parent)
    root.mkdir(mode=0o700)  # no parents, exist_ok, truncation or reset
    private(root)
    for name in ('join', 'device', 'checkpoint'):
        with regular(root / name, 'xb', 0) as f:
            if name == 'checkpoint':
                h = hashlib.sha256(owner + bytes(8)).digest()
                f.write(HEADER.pack(MAGIC, owner, 0, h))
            f.flush()
            os.fsync(f.fileno())
    sync_dir(root)
    sync_dir(root.parent)


@contextmanager
def session(root, device):
    """Admit several SSH channels of one key, never a second key over a live one.

    EIC key expiry governs new logins, not sessions already authenticated. Serialize
    the transition to a shared lock separately from the longer per-call writer.
    """
    private(root)
    identity = digest(device)
    with regular(root / 'device', 'r+b', 32) as lease:
        with regular(root / 'join', 'rb', 0) as join:
            fcntl.flock(join, fcntl.LOCK_EX)
            try:
                fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                fcntl.flock(lease, fcntl.LOCK_SH | fcntl.LOCK_NB)
                require(lease.read(33) == identity)
            else:
                lease.write(identity)
                lease.flush()
                fcntl.flock(lease, fcntl.LOCK_SH)
        yield


def transfer(src, dst, owner, generation):
    """Move bounded opaque bytes, never unpack guest names on the host."""
    h = hashlib.sha256(owner + generation.to_bytes(8, 'big'))
    head = src.read(24)
    if generation == 0:
        require(not head)
        return h.digest()
    require(len(head) == 24 and head[:8] == b'FRMDISK1')
    left = int.from_bytes(head[8:16], 'little')
    require(64 <= left <= MAX_VOLUME - 24)
    h.update(head)
    if dst is not None:
        dst.write(head)
    while left:
        part = src.read(min(left, BLOCK))
        require(part)
        left -= len(part)
        h.update(part)
        if dst is not None:
            dst.write(part)
    require(not src.read(1))
    return h.digest()


def restore(root, account, stage=None):
    private(root)
    with regular(root / 'checkpoint', 'rb', HEADER.size + MAX_VOLUME) as src:
        header = src.read(HEADER.size)
        require(len(header) == HEADER.size)
        tag, owner, generation, expected = HEADER.unpack(header)
        require(tag == MAGIC and owner == digest(account))
        if stage is None or generation == 0:
            actual = transfer(src, None, owner, generation)
        else:
            with regular(stage / 'form.volume', 'xb', 0) as dst:
                actual = transfer(src, dst, owner, generation)
        require(expected == actual)
    return generation


def discard(stage):
    private(stage)
    for name in ('form.pending', 'form.volume'):
        (stage / name).unlink(missing_ok=True)
    stage.rmdir()  # any unexpected member fails closed


def recover(root):
    # Only a writer may remove interrupted, *uncommitted* staging. Never choose
    # a higher generation from a leftover file, or start empty on a bad head.
    for path in root.iterdir():
        if path.name in ('checkpoint', 'device', 'join'):
            continue
        if path.name == 'publishing':
            path.unlink()
        elif re.fullmatch('txn-[a-z0-9_]{8}', path.name):
            discard(path)
        else:
            raise ValueError('unexpected workspace member')


class Transaction:
    def __init__(self, root, account, stage, lock):
        self.root, self.owner = root, digest(account)
        self.stage, self.lock = stage, lock
        self.generation = restore(root, account, stage)
        self.published = False

    def commit(self):
        require(not self.published)
        # A successful guest exit must have created exactly one complete vault.
        require([p.name for p in self.stage.iterdir()] == ['form.volume'])
        pending = self.root / 'publishing'
        n = self.generation + 1
        with regular(self.stage / 'form.volume', 'rb', MAX_VOLUME) as src, \
                regular(pending, 'xb', 0) as dst:
            dst.seek(HEADER.size)
            checksum = transfer(src, dst, self.owner, n)
            dst.seek(0)
            dst.write(HEADER.pack(MAGIC, self.owner, n, checksum))
            dst.flush()
            os.fsync(dst.fileno())
        os.replace(pending, self.root / 'checkpoint')
        self.published = True
        os.fsync(self.lock)  # error here means unknown outcome, never roll back or resend


@asynccontextmanager
async def transaction(root, account):
    private(root)
    fd = directory(root)
    try:
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                await asyncio.sleep(0.05)
        # authenticate the head before any cleanup, including after a power loss
        restore(root, account)
        recover(root)
        stage = Path(tempfile.mkdtemp(prefix='txn-', dir=root))
        try:
            yield Transaction(root, account, stage, fd)
        finally:
            discard(stage)
    finally:
        # Do not explicitly unlock: a surviving form-os shell must retain the
        # inherited lock if its controller was lost during a transaction.
        os.close(fd)


if __name__ == '__main__':
    os.umask(0o077)
    if len(sys.argv) != 4 or sys.argv[1] not in ('init', 'verify'):
        sys.exit('usage: volume.py init|verify ABSOLUTE_STATE ACCOUNT_SHA256')
    base, tenant = Path(sys.argv[2]), sys.argv[3]
    if sys.argv[1] == 'init':
        initialize(base, tenant)
    print('Form checkpoint verified, generation', restore(base, tenant))
