"""Offline, stopped-account backup or restore to a NEW private directory.

Never called by the worker. Restore requires an independently retained receipt,
not an automatically selected file or the largest generation available.
"""
from contextlib import contextmanager
import ctypes
import fcntl
import hashlib
import os
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import volume


@contextmanager
def stopped(root):
    # Exclude both a live channel (including during join) and a surviving
    # launcher with an inherited writer lock. No wait or eviction.
    volume.private(root)
    with volume.regular(root / 'join', 'rb', 0) as join, \
            volume.regular(root / 'device', 'rb', 32) as device:
        fd = volume.directory(root)
        try:
            for lock in (join, device, fd):
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            yield
        finally:
            os.close(fd)


def receipt(root, account):
    generation = volume.restore(root, account)
    volume.require(generation > 0)
    with volume.regular(root / 'checkpoint', 'rb', volume.HEADER.size + volume.MAX_VOLUME) as src:
        return f'{generation}:{hashlib.file_digest(src, "sha256").hexdigest()}'


def inspect(root, account):
    with stopped(root):
        return receipt(root, account)


def copy(root, account, expected, target):
    volume.private(target.parent)
    volume.require(root not in target.parents and not target.exists() and not target.is_symlink())
    with stopped(root):
        volume.require(receipt(root, account) == expected)
        with tempfile.TemporaryDirectory(dir=target.parent, prefix='.restore-') as tmp:
            new = Path(tmp) / 'state'
            volume.initialize(new, account)
            # Do not copy old device identity, locks, scratch or partial transactions.
            with volume.regular(root / 'checkpoint', 'rb', volume.HEADER.size + volume.MAX_VOLUME) as src, \
                    volume.regular(new / 'publishing', 'xb', 0) as dst:
                shutil.copyfileobj(src, dst, volume.BLOCK)
                dst.flush()
                os.fsync(dst.fileno())
            os.replace(new / 'publishing', new / 'checkpoint')
            volume.sync_dir(new)
            volume.require(receipt(new, account) == expected)
            # Linux renameat2(AT_FDCWD, ..., RENAME_NOREPLACE). Never replace
            # an existing state, even an empty directory created during copy.
            libc = ctypes.CDLL(None, use_errno=True)
            if libc.renameat2(-100, os.fsencode(new), -100, os.fsencode(target), 1):
                err = ctypes.get_errno()
                raise OSError(err, os.strerror(err))
            volume.sync_dir(new.parent)
            volume.sync_dir(target.parent)
    return expected


if __name__ == '__main__':
    os.umask(0o077)
    if len(sys.argv) == 4 and sys.argv[1] == 'inspect':
        print(inspect(Path(sys.argv[2]), sys.argv[3]))
    elif len(sys.argv) == 6 and sys.argv[1] == 'copy':
        print(copy(Path(sys.argv[2]), sys.argv[3], sys.argv[4], Path(sys.argv[5])))
    else:
        sys.exit('usage: checkpoint.py inspect STATE ACCOUNT_SHA256 | copy STATE ACCOUNT_SHA256 RECEIPT NEW_STATE')
