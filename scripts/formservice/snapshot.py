"""Build a minimal, read-only test tree. Not a release signature or installer."""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import stat
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CHECKER = '.lake/build/bin/formcheck'
FILES = (CHECKER, '.lake/serverless/paired.elf', 'scripts/kpages/check.py',
         'scripts/formservice/storage.py', 'scripts/formservice/form-kernel.socket',
         'scripts/formservice/form-kernel.service',
         *(f'scripts/serverless/{name}.py' for name in
           ('supervisor', 'ingress', 'endpoint', 'paired', 'guard', 'anchor', 'isolation', 'inventory')))


def verify(root, digests):
    """Reject unexpected files (including import shadows) or changed modes."""
    seen = set()
    for path in root.rglob('*'):
        mode = path.lstat().st_mode
        name = path.relative_to(root).as_posix()
        if stat.S_ISDIR(mode) and stat.S_IMODE(mode) == 0o555:
            continue
        if (not stat.S_ISREG(mode) or name not in FILES or
                stat.S_IMODE(mode) != (0o555 if name == CHECKER else 0o444) or
                sha256(path.read_bytes()).digest() != digests[name]):
            raise ValueError(f'unexpected file or mode: {name}')
        seen.add(name)
    if seen != set(FILES) or stat.S_IMODE(root.lstat().st_mode) != 0o555:
        raise ValueError('incomplete or mutable service snapshot')


@contextmanager
def snapshot():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / 'runtime'
        digests = {}
        for name in FILES:
            data = (ROOT / name).read_bytes()
            digests[name] = sha256(data).digest()
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            dest.chmod(0o555 if name == CHECKER else 0o444)
        dirs = [root, *(p for p in root.rglob('*') if p.is_dir())]
        try:
            for path in dirs:
                path.chmod(0o555)
            verify(root, digests)
            yield root
            verify(root, digests)
        finally:
            for path in dirs:
                path.chmod(0o700)
