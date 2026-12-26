"""Fixed NVMe archive inputs for the synthetic comparison only."""
import os
import re
import stat
from contextlib import ExitStack

_ANCHOR = '/'
_UID = 0
_LIMIT = 8 << 20
_MAGIC = b'\x28\xb5\x2f\xfd'
_KEY, _AUTH, _CORE, _NVME = (
    'kernel/drivers/nvme/' + name + '.ko.zst' for name in
    ('common/nvme-keyring', 'common/nvme-auth', 'host/nvme-core', 'host/nvme')
)
_DEPS = {_KEY: (), _AUTH: (), _CORE: (_KEY, _AUTH), _NVME: (_CORE, _KEY, _AUTH)}
ORDER = tuple('/drivers/' + path.rsplit('/', 1)[1] for path in _DEPS)


def _open(stack, parent, name, directory=True):
    flags = os.O_NOFOLLOW | os.O_NONBLOCK | os.O_RDONLY
    if directory:
        flags |= os.O_DIRECTORY
    elif not stat.S_ISREG(os.stat(name, dir_fd=parent, follow_symlinks=False).st_mode):
        raise ValueError(f'not regular: {name}')
    fd = os.open(name, flags, dir_fd=parent)
    stack.callback(os.close, fd)
    info = os.fstat(fd)
    kind = stat.S_ISDIR if directory else stat.S_ISREG
    if not kind(info.st_mode) or info.st_uid != _UID or info.st_mode & 0o022:
        raise ValueError(f'unsafe installed input: {name}')
    return fd


def _read(root, path):
    *dirs, name = path.split('/')
    with ExitStack() as stack:
        for part in dirs:
            root = _open(stack, root, part)
        fd = _open(stack, root, name, directory=False)
        size = os.fstat(fd).st_size
        if not 0 < size <= _LIMIT:
            raise ValueError(f'invalid size: {path}')
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            data = stream.read(size + 1)
        if len(data) != size:
            raise ValueError(f'changed size: {path}')
        return data


def _check_dependencies(data):
    seen = set()
    for line in data.decode('ascii').split('\n'):
        name, sep, rest = line.partition(':')
        if name.strip() not in _DEPS:
            continue
        if not sep or name != name.strip() or name in seen or sorted(rest.split()) != sorted(_DEPS[name]):
            raise ValueError(f'unexpected modules.dep entry: {name}')
        seen.add(name)
    if seen != _DEPS.keys():
        raise ValueError('missing NVMe modules.dep entries')


def files() -> dict[str, bytes]:
    """Return unchanged compressed bytes. Filesystem failures propagate as OSError."""
    release = os.uname().release
    if not re.fullmatch(r'[0-9][a-zA-Z0-9._+-]{0,63}', release):
        raise ValueError('invalid kernel release')
    with ExitStack() as stack:
        root = _open(stack, None, _ANCHOR)
        for part in ('usr', 'lib', 'modules', release):
            root = _open(stack, root, part)
        _check_dependencies(_read(root, 'modules.dep'))
        result = {}
        for guest, path in zip(ORDER, _DEPS):
            data = _read(root, path)
            if not data.startswith(_MAGIC) or len(data) == len(_MAGIC):
                raise ValueError(f'invalid zstd header: {path}')
            result[guest] = data
        return result
