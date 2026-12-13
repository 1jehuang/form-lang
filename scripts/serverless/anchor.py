"""Private supervisor storage, NOT a software substitute for a monotonic root.

Pin FORM_ANCHOR_ROOT to an absolute, precreated private directory on durable
non-rollback storage outside account restores. The local default, .form-anchors
under the account parent, needs the same independent protection (e.g. a mount).
Trust the supervisor, its environment, stable path namespace and local POSIX
flock, rename and fsync semantics. Restore SQLite only offline, from valid
snapshots (this does not sandbox hostile SQLite files). Never reset,
clone or restore the root, including lock files. Losing both stores or rolling
both back is undetectable. Permissions alone cannot enforce this assumption.

Each slot commits to the account path, random lane ID, epoch, fuel and entire
bucket. A settled pair (A,A) admits only A. Publish (A,B) before SQLite COMMIT
and (B,B) before execution or cancellation acknowledgement. Only an unfinished
transition can admit either endpoint: no execution was authorized in that gap.
Recovery settles the exact matching endpoint, never guesses from epoch alone.
All other mismatches require offline restoration of the matching DB, not init.
"""
import hashlib
import json
import os
from pathlib import Path
import stat


def sync_dir(path):
    fd = os.open(path, os.O_DIRECTORY | os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def check_private(path, *, directory=False):
    info = path.lstat()
    valid = (stat.S_ISDIR(info.st_mode) if directory else
             stat.S_ISREG(info.st_mode) and info.st_nlink == 1)
    if not valid or info.st_uid != os.geteuid() or info.st_mode & 0o077:
        raise PermissionError('unsafe supervisor storage')


class Anchor:
    def __init__(self, path, *, create=False):
        if path.is_symlink():
            raise PermissionError('account symlink')
        path = path.resolve()
        configured = os.environ.get('FORM_ANCHOR_ROOT')
        root = Path(configured) if configured is not None else path.parent / '.form-anchors'
        if not root.is_absolute():
            raise ValueError('anchor root must be absolute')
        if create and configured is None:
            root.mkdir(mode=0o700, exist_ok=True)
            sync_dir(root.parent)
        check_private(root, directory=True)
        self.key = hashlib.sha256(os.fsencode(path)).digest()
        self.record = root / self.key.hex()
        self.lock = self.record.with_suffix('.lock')
        if create:
            # Permanent exclusive provisioning marker, even after DB loss or
            # interrupted initialization. Never bootstrap from an existing DB.
            if self.record.exists():
                raise FileExistsError(self.record)
            self.lock.touch(mode=0o600, exist_ok=False)
            sync_dir(root)
        check_private(self.lock)

    def digest(self, state):
        return hashlib.sha256(self.key + json.dumps(state, allow_nan=False).encode()).digest()

    def publish(self, current, successor):
        body = current + successor
        temp = self.record.with_suffix('.new')
        # One writer under the stable lock. Discard only unpublished debris.
        temp.unlink(missing_ok=True)
        with os.fdopen(os.open(temp, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600), 'wb') as out:
            out.write(body + hashlib.sha256(body).digest())
            out.flush()
            os.fsync(out.fileno())
        os.replace(temp, self.record)
        sync_dir(self.record.parent)

    def recover(self, current):
        check_private(self.record)
        with self.record.open('rb') as src:
            data = src.read(97)
        if len(data) != 96 or hashlib.sha256(data[:64]).digest() != data[64:]:
            raise ValueError('damaged anchor')
        old, new = data[:32], data[32:64]
        if current not in (old, new):
            raise ValueError('account rollback or substitution')
        if old != new:
            self.publish(current, current)
