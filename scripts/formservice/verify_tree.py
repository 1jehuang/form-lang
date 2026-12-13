"""Standalone trusted preflight. Install separately from the candidate tree.

Only the build/review operator may compute an expected digest. The supervisor
always reads that digest from a separate, protected, read-only file.
"""
import argparse
import hashlib
import hmac
import os
from pathlib import Path
import re
import stat

CHECKER = '.lake/build/bin/formcheck'
FILES = (CHECKER, '.lake/serverless/paired.elf', 'scripts/kpages/check.py',
         'scripts/formservice/storage.py', 'scripts/formservice/form-kernel.socket',
         'scripts/formservice/form-kernel.service',
         *(f'scripts/serverless/{name}.py' for name in
           ('supervisor', 'ingress', 'endpoint', 'paired', 'guard', 'anchor', 'isolation', 'inventory')))
DIRS = {parent.as_posix() for name in FILES for parent in Path(name).parents}


def fingerprint(root, owner=0):
    if not root.is_absolute() or root.resolve(strict=True) != root:
        raise ValueError('noncanonical service root')
    inventory = set()
    digest = hashlib.sha256(b'form-kernel-staging-v1\0')
    # Do not descend into unverified directories or follow symlinks.
    for name in sorted(DIRS, key=lambda s: len(Path(s).parts)):
        directory = root / name
        st = directory.lstat()
        if st.st_uid != owner or not stat.S_ISDIR(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o555:
            raise ValueError(f'unsafe directory: {name}')
        inventory.update(p.relative_to(root).as_posix() for p in directory.iterdir())
    if inventory != (set(FILES) | DIRS) - {'.'}:
        raise ValueError('unexpected, missing or shadowing artifact')
    for name in sorted(FILES):
        path = root / name
        mode = 0o555 if name == CHECKER else 0o444
        st = path.lstat()
        if (not stat.S_ISREG(st.st_mode) or st.st_uid != owner or st.st_nlink != 1
                or stat.S_IMODE(st.st_mode) != mode or not 0 < st.st_size <= 64 * 1024**2):
            raise ValueError(f'unsafe runtime file: {name}')
        with path.open('rb') as src:
            if not os.path.samestat(st, os.fstat(src.fileno())):
                raise ValueError('runtime changed while opening')
            content = hashlib.file_digest(src, 'sha256').digest()
        digest.update(name.encode('ascii') + b'\0' + content)
    return digest.hexdigest()


def verify(root, pin, owner=0):
    if not pin.is_absolute() or pin.resolve(strict=True) != pin or pin.is_relative_to(root):
        raise ValueError('pin must be canonical and outside runtime tree')
    st = pin.lstat()
    if (not stat.S_ISREG(st.st_mode) or st.st_uid != owner or st.st_nlink != 1
            or st.st_mode & 0o222 or st.st_size != 65):
        raise ValueError('unsafe or missing independent runtime pin')
    expected = pin.read_bytes()
    if not re.fullmatch(b'[0-9a-f]{64}\n', expected):
        raise ValueError('invalid runtime pin')
    if not hmac.compare_digest(expected[:-1], fingerprint(root, owner).encode('ascii')):
        raise ValueError('runtime digest mismatch')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('runtime', type=Path)
    p.add_argument('pin', type=Path)
    args = p.parse_args()
    verify(args.runtime, args.pin)
